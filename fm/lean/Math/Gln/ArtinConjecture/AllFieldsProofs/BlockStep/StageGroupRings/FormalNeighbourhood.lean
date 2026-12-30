import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorDefs
import Gln.ArtinConjecture.AllFieldsProofs.BlockStep.StageGroupRings.Presentation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.GroupRingStageLimit
open CategoryTheory TensorProduct
open _root_.ArtinAllFields

theorem basis_groupRing {R Q : Type} [CommRing R] [CommGroup Q] (inst : Algebra R (MonoidAlgebra R Q))
    (h : ∀ r, @algebraMap R (MonoidAlgebra R Q) _ _ inst r = MonoidAlgebra.single 1 r) :
    ∃ b : @Module.Basis Q R (MonoidAlgebra R Q) _ _ inst.toModule, ∀ q, b q = MonoidAlgebra.of R Q q := by
  obtain rfl : inst = MonoidAlgebra.algebra := Algebra.algebra_ext _ _ fun r => by
    rw [h, MonoidAlgebra.coe_algebraMap]; simp
  refine ⟨.ofRepr (MonoidAlgebra.coeffLinearEquiv R), fun q => ?_⟩
  change (MonoidAlgebra.coeffLinearEquiv R).symm (Finsupp.single q 1) = _
  simp

variable {I : Type} {R S : I → Type} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] (α : ∀ i, R i →+* S i)
  {Λ Λ' O D : Type} [CommRing Λ] [CommRing Λ'] [CommRing O] [CommRing D]
  (x : (∀ i, R i) →+* Λ) (x' : (∀ i, S i) →+* Λ') (f : Λ →+* O) (g : Λ' →+* D) (c : O →+* D)

theorem formal_gen (comm : ∀ a, g (x' fun i => α i (a i)) = c (f (x a)))
    {Qs : I → Type} [∀ i, CommGroup (Qs i)] [∀ i, Finite (Qs i)] {d : ℕ} (σ : ∀ i, Fin d → Qs i)
    (hσ : ∀ i, Subgroup.closure (Set.range (σ i)) = ⊤) (ω : ∀ i, Qs i →* S i)
    (hω : ∀ i, letI := (α i).toAlgebra; ∃ b : Module.Basis (Qs i) (R i) (S i), ∀ q, b q = ω i q)
    (K : Ideal D) (hK : ∀ t, g (x' fun i => ω i (σ i t) - 1) ∈ K) :
    ∃ η : (ArtinAllFields.OperatorCalculus.piMod ⋙ (ArtinAllFields.OperatorCalculus.tens (f.comp x)).F) ⋙ (ArtinAllFields.OperatorCalculus.tens c).F ⟶
        Functor.pi (fun i => (ArtinAllFields.OperatorCalculus.tens (α i)).F) ⋙ ArtinAllFields.OperatorCalculus.piMod ⋙ (ArtinAllFields.OperatorCalculus.tens (g.comp x')).F,
      ∀ V (k : ℕ), Function.Bijective (LinearMap.lTensor (D ⧸ K ^ k) (η.app V).hom) := by
  letI : ∀ i, Algebra (R i) (S i) := fun i => (α i).toAlgebra
  letI : Algebra (∀ i, R i) (∀ i, S i) := piAlg R S
  letI : Algebra (∀ i, R i) O := (f.comp x).toAlgebra
  letI : Algebra O D := c.toAlgebra
  letI : Algebra (∀ i, S i) D := (g.comp x').toAlgebra
  letI : Algebra (∀ i, R i) D := (c.comp (f.comp x)).toAlgebra
  haveI : IsScalarTower (∀ i, R i) O D := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower (∀ i, R i) (∀ i, S i) D := .of_algebraMap_eq fun a => (by
    have e : algebraMap (∀ i, R i) (∀ i, S i) a = fun i => α i (a i) := funext fun i => piAlg_apply a i
    rw [e]; exact (comm a).symm)
  let ε (V : ∀ i, ModuleCat.{0} (R i)) : (∀ i, V i) →ₗ[∀ i, R i] ∀ i, S i ⊗[R i] V i :=
    { toFun := fun v i => 1 ⊗ₜ v i
      map_add' := fun _ _ => funext fun _ => tmul_add _ _ _
      map_smul' := fun _ _ => funext fun _ => tmul_smul _ _ _ }
  haveI (V : ∀ i, ModuleCat.{0} (R i)) : IsScalarTower (∀ i, R i) (∀ i, S i) (∀ i, S i ⊗[R i] V i) :=
    ⟨fun a b u => funext fun i => smul_assoc (a i) (b i) (u i)⟩
  let Lam (V : ∀ i, ModuleCat.{0} (R i)) : (∀ i, S i) ⊗[∀ i, R i] (∀ i, V i) →ₗ[∀ i, S i] ∀ i, S i ⊗[R i] V i :=
    (ε V).liftBaseChange (∀ i, S i)
  have hLam : ∀ V a v i, Lam V (a ⊗ₜ v) i = a i ⊗ₜ v i := fun V a v i => by
    simp [Lam, ε, smul_tmul']
  refine ⟨{ app := fun V => ModuleCat.ofHom (etaLin O D (Lam V)), naturality := fun V V' φ => ?_ }, fun V k => ?_⟩
  · refine ModuleCat.hom_ext (LinearMap.ext fun z => ?_)
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (map_zero _).symm
    | add a b ha hb => exact ((map_add _ a b).trans (congrArg₂ (· + ·) ha hb)).trans (map_add _ a b).symm
    | tmul a y =>
      induction y using TensorProduct.induction_on with
      | zero =>
        exact ((congrArg _ (tmul_zero _ a)).trans (map_zero _)).trans ((congrArg _ (tmul_zero _ a)).trans (map_zero _)).symm
      | add u v hu hv =>
        exact ((congrArg _ (tmul_add a u v)).trans ((map_add _ _ _).trans (congrArg₂ (· + ·) hu hv))).trans
          ((congrArg _ (tmul_add a u v)).trans (map_add _ _ _)).symm
      | tmul o v =>
        change etaLin O D (Lam V') (a ⊗ₜ (o ⊗ₜ fun i => (φ i).hom (v i))) =
          LinearMap.baseChange D (ArtinAllFields.OperatorCalculus.piMod.map fun i => (ArtinAllFields.OperatorCalculus.tens (α i)).F.map (φ i)).hom (etaLin O D (Lam V) (a ⊗ₜ (o ⊗ₜ v)))
        refine (etaLin_tmul (Lam V') a o _).trans (Eq.trans ?_ (congrArg _ (etaLin_tmul (Lam V) a o v)).symm)
        refine Eq.trans (congrArg ((o • a) ⊗ₜ ·) (funext fun i => ?_)) (LinearMap.baseChange_tmul _ _ _).symm
        change Lam V' (1 ⊗ₜ fun i => (φ i).hom (v i)) i = LinearMap.baseChange (S i) (φ i).hom (Lam V (1 ⊗ₜ v) i)
        refine (hLam V' 1 _ i).trans (Eq.trans ?_ (congrArg _ (hLam V 1 v i)).symm)
        exact (LinearMap.baseChange_tmul _ _ _).symm
  · refine etaLin_bijective (piAugmentationIdeal σ ω ^ k) (Lam V) (fun j hj b => ?_)
      (lam_surj k σ hσ ω hω (Lam V) (hLam V)) (lam_inj k σ hσ ω hω (Lam V) (hLam V))
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hj' : algebraMap (∀ i, S i) D j ∈ K ^ k := by
      have := Ideal.mem_map_of_mem (algebraMap (∀ i, S i) D) hj
      rw [Ideal.map_pow] at this
      refine Ideal.pow_right_mono ?_ k this
      rw [piAugmentationIdeal, Ideal.map_span, Ideal.span_le]
      rintro _ ⟨_, ⟨t, rfl⟩, rfl⟩
      exact hK t
    change Ideal.Quotient.mk (K ^ k) (algebraMap (∀ i, S i) D j * b) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right _ _ hj')

end ArtinAllFieldsProofs.GroupRingStageLimit
