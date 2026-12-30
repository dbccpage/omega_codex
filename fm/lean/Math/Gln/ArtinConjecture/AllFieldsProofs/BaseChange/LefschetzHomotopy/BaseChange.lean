import Mathlib
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.LefschetzHomotopy.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
open CategoryTheory Limits Opposite IsLocalRing TensorProduct

section General
variable {W : Type} [CommRing W] (A : Type) [CommRing A] [Algebra W A] (M : Type) [AddCommGroup M] [Module W M]

private def bcT : Module.Dual W M ⊗[W] M →+ Module.Dual A (A ⊗[W] M) ⊗[A] (A ⊗[W] M) :=
  TensorProduct.liftAddHom
    { toFun := fun φ =>
        { toFun := fun m => Module.Dual.baseChange A φ ⊗ₜ[A] ((1 : A) ⊗ₜ[W] m)
          map_zero' := by simp
          map_add' := by intros; simp [TensorProduct.tmul_add] }
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp [TensorProduct.add_tmul] }
    (by
      intro c φ m
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_smul]
      rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul']
      exact (TensorProduct.tmul_smul _ _ _).symm)

@[simp] private lemma baseChange_dual_tensor_tmul (φ : Module.Dual W M) (m : M) :
    bcT A M (φ ⊗ₜ m) = Module.Dual.baseChange A φ ⊗ₜ[A] ((1 : A) ⊗ₜ[W] m) := rfl

private lemma contractLeft_baseChange_dual_tensor (t : Module.Dual W M ⊗[W] M) :
    contractLeft A _ (bcT A M t) = algebraMap W A (contractLeft W M t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ m => simp [Algebra.smul_def]
  | add x y hx hy => simp [hx, hy]

private lemma dualTensorHom_baseChange_dual_tensor (t : Module.Dual W M ⊗[W] M) (a : A) (x : M) :
    dualTensorHom A _ _ (bcT A M t) (a ⊗ₜ x) = a ⊗ₜ (dualTensorHom W M M t x) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ m =>
    simp [dualTensorHom_apply, TensorProduct.smul_tmul', Algebra.smul_def]
  | add y z hy hz => simp [hy, hz, TensorProduct.tmul_add]

end General

private lemma baseChange_eq_of_mem {W : Type} [CommRing W] (I : Ideal W) (A : Type) [CommRing A] [Algebra W A]
    (hI : ∀ c ∈ I, algebraMap W A c = 0) (M : Type) [AddCommGroup M] [Module W M]
    (t : Module.Dual W M ⊗[W] M) (F : M →ₗ[W] M)
    (h : ∀ x, F x - dualTensorHom W M M t x ∈ I • (⊤ : Submodule W M)) :
    F.baseChange A = dualTensorHom A _ _ (bcT A M t) := by
  ext x
  simp only [TensorProduct.AlgebraTensorModule.curry_apply, TensorProduct.curry_apply,
    LinearMap.coe_restrictScalars, LinearMap.baseChange_tmul]
  rw [dualTensorHom_baseChange_dual_tensor]
  rw [← sub_eq_zero, ← TensorProduct.tmul_sub]
  have key : ∀ y ∈ I • (⊤ : Submodule W M), ((1 : A) ⊗ₜ[W] y : A ⊗[W] M) = 0 := by
    intro y hy
    refine Submodule.smul_induction_on hy (fun c hc z _ => ?_) (fun y z hy hz => ?_)
    · rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, hI c hc, zero_mul,
        TensorProduct.zero_tmul]
    · rw [TensorProduct.tmul_add, hy, hz, add_zero]
  exact key _ (h x)

variable {W : Type} [CommRing W] (I : Ideal W)

theorem trace_extendScalarsChainComplex (P : ChainComplex (ModuleCat.{0} W) ℕ) [∀ i, Module.Free W (P.X i)]
    [∀ i, Module.Finite W (P.X i)] (g : P ⟶ P) (i : ℕ) :
    LinearMap.trace (W ⧸ I) _ (((extendScalarsChainComplex (Ideal.Quotient.mk I)).map g).f i).hom =
      Ideal.Quotient.mk I (LinearMap.trace W _ (g.f i).hom) := by
  let _ : Algebra W (W ⧸ I) := ((algebraMap (W ⧸ I) (W ⧸ I)).comp (Ideal.Quotient.mk I)).toAlgebra
  exact LinearMap.trace_baseChange (g.f i).hom (W ⧸ I)

theorem exists_red_tensor (C : ChainComplex (ModuleCat.{0} W) ℕ) [∀ i, Module.Free W (C.X i)] (f : C ⟶ C)
    (t : ∀ i, Module.Dual W (C.X i) ⊗[W] C.X i) (ht : ∃ d, ∀ i, d ≤ i → t i = 0) (s : ∀ i j, C.X i ⟶ C.X j)
    (h : ∀ i x, (f - Homotopy.nullHomotopicMap s).f i x - dualTensorHom W _ _ (t i) x ∈ I • (⊤ : Submodule W (C.X i))) :
    ∃ (tb : ∀ i, Module.Dual (W ⧸ I) (((extendScalarsChainComplex (Ideal.Quotient.mk I)).obj C).X i) ⊗[W ⧸ I] ((extendScalarsChainComplex (Ideal.Quotient.mk I)).obj C).X i),
      (∃ d, ∀ i, d ≤ i → tb i = 0) ∧
      (∀ i, contractLeft (W ⧸ I) _ (tb i) = Ideal.Quotient.mk I (contractLeft W _ (t i))) ∧
      (∀ i, (((extendScalarsChainComplex (Ideal.Quotient.mk I)).map f -
          Homotopy.nullHomotopicMap (fun i j => (ModuleCat.extendScalars (Ideal.Quotient.mk I)).map (s i j))).f i).hom =
        dualTensorHom (W ⧸ I) _ _ (tb i)) := by
  let _ : Algebra W (W ⧸ I) := ((algebraMap (W ⧸ I) (W ⧸ I)).comp (Ideal.Quotient.mk I)).toAlgebra
  have hI : ∀ c ∈ I, algebraMap W (W ⧸ I) c = 0 := fun c hc => Ideal.Quotient.eq_zero_iff_mem.2 hc
  refine ⟨fun i => bcT (W ⧸ I) (C.X i) (t i), ?_, ?_, ?_⟩
  · obtain ⟨d, hd⟩ := ht
    exact ⟨d, fun i hi => by simp only [hd i hi, map_zero]; rfl⟩
  · intro i
    exact contractLeft_baseChange_dual_tensor (W ⧸ I) (C.X i) (t i)
  · intro i
    rw [← Homotopy.map_nullHomotopicMap, ← Functor.map_sub]
    exact baseChange_eq_of_mem I (W ⧸ I) hI (C.X i) (t i) ((f - Homotopy.nullHomotopicMap s).f i).hom (h i)

end ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
