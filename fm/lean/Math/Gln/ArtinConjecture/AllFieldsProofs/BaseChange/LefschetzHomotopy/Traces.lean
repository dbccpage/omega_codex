import Mathlib
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
open CategoryTheory Limits Opposite IsLocalRing TensorProduct

variable {R : Type} [CommRing R]

theorem trace_comp_dualTensorHom {M N : Type} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [Module.Free R N] [Module.Finite R N] (v : N →ₗ[R] M) (u : M →ₗ[R] N) (t : Module.Dual R M ⊗[R] M) :
    LinearMap.trace R N (u ∘ₗ dualTensorHom R M M t ∘ₗ v) =
      contractLeft R M (TensorProduct.map (v ∘ₗ u).dualMap LinearMap.id t) := by
  have h1 : u ∘ₗ dualTensorHom R M M t ∘ₗ v = dualTensorHom R N N (TensorProduct.map v.dualMap u t) := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul φ m => ext x; simp [dualTensorHom_apply]
    | add a b ha hb => rw [map_add, map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, ha, hb]
  rw [h1, LinearMap.trace_eq_contract_apply]
  clear h1
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul φ m => simp
  | add a b ha hb => simp only [map_add, ha, hb]

theorem finsum_trace_eq_of_homotopy (P : ChainComplex (ModuleCat.{0} R) ℕ) [∀ i, Module.Free R (P.X i)]
    [∀ i, Module.Finite R (P.X i)] (hb : ∃ d, ∀ i, d ≤ i → Subsingleton (P.X i)) {φ ψ : P ⟶ P}
    (H : Homotopy φ ψ) :
    ∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace R _ (φ.f i).hom = ∑ᶠ i : ℕ, (-1) ^ i * LinearMap.trace R _ (ψ.f i).hom := by
  obtain ⟨d, hd⟩ := hb
  have tr0 : ∀ i, d ≤ i → ∀ f : P.X i ⟶ P.X i, LinearMap.trace R _ f.hom = 0 := by
    intro i hi f
    have := hd i hi
    have : f.hom = 0 := by ext x; exact Subsingleton.elim _ _
    rw [this, map_zero]
  let a : ℕ → R := fun i => LinearMap.trace R (P.X i) ((H.hom i (i + 1) ≫ P.d (i + 1) i).hom)
  have hprev : ∀ i, LinearMap.trace R _ (prevD i H.hom).hom = a i := by
    intro i
    rw [prevD_eq H.hom (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl)]
  have hnext : ∀ i, LinearMap.trace R _ (dNext (i + 1) H.hom).hom = a i := by
    intro i
    rw [dNext_eq H.hom (show (ComplexShape.down ℕ).Rel (i + 1) i from rfl)]
    show LinearMap.trace R _ ((H.hom i (i + 1)).hom ∘ₗ (P.d (i + 1) i).hom) = _
    rw [LinearMap.trace_comp_comm']
    rfl
  have key : ∀ i, LinearMap.trace R _ (φ.f i).hom =
      LinearMap.trace R _ (ψ.f i).hom + ((match i with | 0 => 0 | j + 1 => a j) + a i) := by
    intro i
    rw [H.comm i, ModuleCat.hom_add, ModuleCat.hom_add, map_add, map_add, hprev]
    rcases i with _ | j
    · rw [Homotopy.dNext_zero_chainComplex]; simp; ring
    · rw [hnext]; ring
  have ha : ∀ i, d ≤ i → a i = 0 := fun i hi => tr0 i hi _
  have hsub : ∀ g : ℕ → R, (∀ i, d ≤ i → g i = 0) →
      ∑ᶠ i : ℕ, (-1) ^ i * g i = ∑ i ∈ Finset.range d, (-1) ^ i * g i := by
    intro g hg
    apply finsum_eq_sum_of_support_subset
    intro i hi
    simp only [Function.mem_support] at hi
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hi (by rw [hg i (by omega), mul_zero])
  rw [hsub _ (fun i hi => tr0 i hi _), hsub _ (fun i hi => tr0 i hi _)]
  rw [Finset.sum_congr rfl (fun i _ => by rw [key i, mul_add]), Finset.sum_add_distrib]
  suffices htel : ∀ n, ∑ i ∈ Finset.range n, (-1 : R) ^ i * ((match i with | 0 => 0 | j + 1 => a j) + a i) =
      (match n with | 0 => 0 | m + 1 => (-1) ^ m * a m) by
    rw [htel d]
    rcases d with _ | m
    · simp
    · have ham : a m = 0 := by
        show LinearMap.trace R _ ((P.d (m + 1) m).hom ∘ₗ (H.hom m (m + 1)).hom) = 0
        rw [LinearMap.trace_comp_comm']
        exact tr0 (m + 1) le_rfl (P.d (m + 1) m ≫ H.hom m (m + 1))
      simp [ham]
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    rcases n with _ | m
    · simp
    · simp only [pow_succ]; ring

end ArtinAllFieldsProofs.LefschetzHomotopyBaseChange
