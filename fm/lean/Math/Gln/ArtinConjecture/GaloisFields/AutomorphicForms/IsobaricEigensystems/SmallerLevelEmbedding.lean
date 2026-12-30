import Gln.ArtinConjecture.GaloisFields.Statements.CuspidalCohomology.Basic
import Gln.Reciprocity.RegularWeight.AutomorphicForms.DeRhamCohomology.Defs
import Gln.Reciprocity.RegularWeight.HomologicalAlgebra.GroupCohomology.CochainMaps
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.IsobaricEigensystems.DoubleCosetSum
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open scoped NumberField Matrix Classical
open NumberField CategoryTheory groupCohomology
open AutomorphicCohomology (TS principalLevel₂ matRep coefficientCohomology coefficientModule standardParabolic)
open ArithmeticGroupCohomology (rationalToAdelicGL₅)
open AutomorphicCohomology.CocycleAdditiveEquivalence (cohAdd cohAdd_pi pullbackCocycle_val cocycles_ext_iCocycles iCocycles_smul_apply pi_smul)
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinGaloisProofs.l1a
open ArtinGalois.Fam ArtinGalois.CohomologicalHeckeSystems
variable {B : Base} (D : Datum B)

theorem parabolic_empty_eq_top {R : Type} [CommRing R] (n : ℕ) : standardParabolic R n (∅ : Finset ℕ) = ⊤ := by
  simp [AutomorphicCohomology.standardParabolic]

theorem transl_lin {G V V' : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (u : V →ₗ[ℂ] V')
    (t : MonoidAlgebra ℂ G) (f : G → V) (g : G) : ArithmeticGroupCohomology.transl V' t (fun y => u (f y)) g = u (ArithmeticGroupCohomology.transl V t f g) := by
  induction t using MonoidAlgebra.induction_linear with
  | zero => simp
  | add s t hs ht => simp [hs, ht]
  | single h c => simp [ArithmeticGroupCohomology.transl_single]

theorem emb {V : Type} [AddCommGroup V] [Module ℂ V] (σ : Representation ℂ (GL (Fin D.N) D.K) V)
    {δ : Type} [Fintype δ] [DecidableEq δ] (W : GL (Fin D.N) D.K →* Matrix δ δ ℂ) (e : V ≃ₗ[ℂ] (δ → ℂ))
    (he : ∀ γ v, e (σ γ v) = matRep W γ (e v))
    (U : Subgroup (FiniteAdelicGL₁₁ D)) {T : Type} [CommRing T] [Algebra ℂ T] (L : ArithmeticGroupCohomology.Level ℂ (FiniteAdelicGL₁₁ D)) (a : L.Act T)
    (hχ : L.χ = 1) (hle : L.K ≤ U) (hfin : Finite (U ⧸ L.K.subgroupOf U)) (i : ℕ) :
    ∃ E : HcV D U σ i →+
        coefficientCohomology a (matRep (W.comp (standardParabolic D.K D.N ∅).subtype)) ((iK D).comp (standardParabolic D.K D.N ∅).subtype) i,
      Function.Injective E ∧
      (∀ (c : ℂ) x, E (c • x) = algebraMap ℂ T c • E x) ∧
      ∀ (φ : Rep.of (DiagonalInvariantFunctionsRep D U σ) ⟶ Rep.of (DiagonalInvariantFunctionsRep D U σ)) (t : T),
        (∀ f g, (φ.hom f).1 g = ArithmeticGroupCohomology.transl V (a.op t) f.1 g) → ∀ x, E (CohomologyEndomorphism₂ D U σ φ i x) = t • E x := by
  let Ar : Rep ℂ (GL (Fin D.N) D.K) := Rep.of (DiagonalInvariantFunctionsRep D U σ)
  let Br := coefficientModule a (matRep (W.comp (standardParabolic D.K D.N ∅).subtype)) ((iK D).comp (standardParabolic D.K D.N ∅).subtype)
  let P : Ar.V →+ Br.V := AddMonoidHom.mk' (fun f : LevelInvariantFunctions₂ D U => (⟨fun g => e (f.1 g), fun k g => by
      rw [hχ]
      simpa using congrArg e (f.2 k.1 (hle k.2) g)⟩ : ArithmeticGroupCohomology.Fn a (δ → ℂ)))
    fun (f f' : LevelInvariantFunctions₂ D U) => ArithmeticGroupCohomology.Fn.ext (a := a) fun g => map_add e _ _
  have hP : ∀ γ x, P (Ar.ρ ((standardParabolic D.K D.N ∅).subtype γ) x) = Br.ρ γ (P x) := fun γ x =>
    ArithmeticGroupCohomology.Fn.ext (a := a) fun g => he _ _
  let Q := U ⧸ L.K.subgroupOf U
  letI : Fintype Q := Fintype.ofFinite Q
  have inv : ∀ (f : ArithmeticGroupCohomology.Fn a (δ → ℂ)) (k : FiniteAdelicGL₁₁ D), k ∈ L.K → ∀ g, f.val (g * k) = f.val g := fun f k hk g => by
    have := f.2 ⟨k, hk⟩ g
    rw [hχ] at this
    change Subtype.val f (g * k) = Subtype.val f g
    simpa using this
  let R : Br.V →+ Ar.V := AddMonoidHom.mk' (fun f : ArithmeticGroupCohomology.Fn a (δ → ℂ) => (⟨fun g =>
      (Fintype.card Q : ℂ)⁻¹ • e.symm (∑ c : Q, f.val (g * (c.out : U).1)), fun u hu g => by
      refine congrArg (fun z => (Fintype.card Q : ℂ)⁻¹ • e.symm z) ?_
      refine Fintype.sum_equiv (MulAction.toPerm (⟨u, hu⟩ : U) : Equiv.Perm Q) _ _ fun c => ?_
      obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (L.K.subgroupOf U) (⟨u, hu⟩ * c.out)
      have h2 : MulAction.toPerm (⟨u, hu⟩ : U) c = ((⟨u, hu⟩ * c.out : U) : Q) := by
        conv_lhs => rw [← c.out_eq]
        rfl
      rw [h2, hk]
      simp only [Subgroup.coe_mul, ← mul_assoc]
      exact (inv f _ (Subgroup.mem_subgroupOf.1 k.2) _).symm⟩ : LevelInvariantFunctions₂ D U))
    fun (f f' : ArithmeticGroupCohomology.Fn a (δ → ℂ)) => Subtype.ext (funext fun g => by
      show (Fintype.card Q : ℂ)⁻¹ • e.symm (∑ c : Q, (ArithmeticGroupCohomology.Fn.val (a := a) f (g * (c.out : U).1) + ArithmeticGroupCohomology.Fn.val (a := a) f' (g * (c.out : U).1))) =
        (Fintype.card Q : ℂ)⁻¹ • e.symm (∑ c : Q, ArithmeticGroupCohomology.Fn.val (a := a) f (g * (c.out : U).1)) + (Fintype.card Q : ℂ)⁻¹ • e.symm (∑ c : Q, ArithmeticGroupCohomology.Fn.val (a := a) f' (g * (c.out : U).1))
      rw [Finset.sum_add_distrib, map_add, smul_add])
  let q : GL (Fin D.N) D.K →* standardParabolic D.K D.N ∅ :=
    (MonoidHom.id _).codRestrict _ fun γ => by rw [parabolic_empty_eq_top]; trivial
  have hR : ∀ γ x, R (Br.ρ (q γ) x) = Ar.ρ γ (R x) := fun γ x => Subtype.ext (funext fun g => by
    show (Fintype.card Q : ℂ)⁻¹ • e.symm (∑ c : Q, matRep W γ (ArithmeticGroupCohomology.Fn.val (a := a) x ((iK D γ)⁻¹ * (g * (c.out : U).1)))) =
      σ γ ((Fintype.card Q : ℂ)⁻¹ • e.symm (∑ c : Q, ArithmeticGroupCohomology.Fn.val (a := a) x ((iK D γ)⁻¹ * g * (c.out : U).1)))
    rw [map_smul, ← map_sum]
    congr 1
    rw [LinearEquiv.symm_apply_eq, he, LinearEquiv.apply_symm_apply]
    simp only [mul_assoc])
  have hRP : ∀ x, R (P x) = x := fun x => Subtype.ext (funext fun g => by
    show (Fintype.card Q : ℂ)⁻¹ • e.symm (∑ c : Q, e (x.1 (g * (c.out : U).1))) = x.1 g
    have : ∀ c : Q, x.1 (g * (c.out : U).1) = x.1 g := fun c => x.2 _ c.out.2 g
    simp only [this, Finset.sum_const, Finset.card_univ, map_nsmul, LinearEquiv.symm_apply_apply]
    rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul])
  refine ⟨cohAdd Ar Br (standardParabolic D.K D.N ∅).subtype P hP i, ?_, ?_, ?_⟩
  · refine Function.LeftInverse.injective (g := cohAdd Br Ar q R hR i) fun x => ?_
    obtain ⟨z, rfl⟩ := AutomorphicCohomology.CocycleAdditiveEquivalence.pi_surj Ar i x
    rw [cohAdd_pi, cohAdd_pi]
    congr 1
    refine cocycles_ext_iCocycles Ar i fun y => ?_
    rw [pullbackCocycle_val, pullbackCocycle_val]
    exact hRP _
  · intro c x
    obtain ⟨z, rfl⟩ := AutomorphicCohomology.CocycleAdditiveEquivalence.pi_surj Ar i x
    rw [← pi_smul, cohAdd_pi, cohAdd_pi, ← pi_smul]
    congr 1
    refine cocycles_ext_iCocycles Br i fun y => ?_
    rw [pullbackCocycle_val, iCocycles_smul_apply, iCocycles_smul_apply, pullbackCocycle_val]
    refine ArithmeticGroupCohomology.Fn.ext (a := a) fun g => ?_
    set v := P ((iCocycles Ar i z : (Fin i → GL (Fin D.N) D.K) → Ar.V) fun k => (standardParabolic D.K D.N ∅).subtype (y k)) with hv
    show e (c • _) = ArithmeticGroupCohomology.transl _ (a.op (algebraMap ℂ T c)) (ArithmeticGroupCohomology.Fn.val (a := a) v) g
    rw [ArithmeticGroupCohomology.Level.Act.congr _ (a.alg c) (show ArithmeticGroupCohomology.Fn.val (a := a) v ∈ L.sub _ from Subtype.property _), AlgHom.commutes, hv]
    exact map_smul e c _
  · intro φ t h x
    obtain ⟨z, rfl⟩ := AutomorphicCohomology.CocycleAdditiveEquivalence.pi_surj Ar i x
    show cohAdd Ar Br (standardParabolic D.K D.N ∅).subtype P hP i ((AutomorphicCohomology.ProductCohomologyBijection.toR φ).coh i (π Ar i z)) = _
    rw [AutomorphicCohomology.ProductCohomologyBijection.coh_pi', cohAdd_pi, cohAdd_pi, ← pi_smul]
    congr 1
    refine cocycles_ext_iCocycles Br i fun y => ?_
    rw [pullbackCocycle_val, iCocycles_smul_apply, pullbackCocycle_val, AutomorphicCohomology.ProductCohomologyBijection.i_map]
    refine ArithmeticGroupCohomology.Fn.ext (a := a) fun g => ?_
    set v : LevelInvariantFunctions₂ D U := (iCocycles Ar i z : (Fin i → GL (Fin D.N) D.K) → Ar.V) fun k => (standardParabolic D.K D.N ∅).subtype (y k)
    show e ((φ.hom v).1 g) = ArithmeticGroupCohomology.transl _ (a.op t) (fun g => e (v.1 g)) g
    rw [h]
    exact (transl_lin e.toLinearMap _ _ _).symm
end ArtinGaloisProofs.l1a
