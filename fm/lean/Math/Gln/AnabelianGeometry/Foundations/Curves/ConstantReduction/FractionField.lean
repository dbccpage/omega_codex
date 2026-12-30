import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.ReductionFormula

noncomputable section

namespace PadicSections.G.ThetaVarieties

variable {K Ω F : Type} [Field K] [Field Ω] [Field F] [Algebra K Ω] [Algebra Ω F] [Algebra K F]
  [IsScalarTower K Ω F]

theorem exists_linearIndependent_sum_repr_of_mem_span (F₀ : Subfield F) (hK0 : ∀ c : K, algebraMap K F c ∈ F₀) {x : F}
    (hx : x ∈ Submodule.span Ω (F₀ : Set F)) :
    ∃ (n : ℕ) (b : Fin n → F) (c : Fin n → Ω), (∀ i, b i ∈ F₀) ∧ LinearIndependent K b ∧
      x = ∑ i, algebraMap Ω F (c i) * b i := by
  classical
  let iK0 : Algebra K F₀ := ((algebraMap K F).codRestrict F₀ hK0).toAlgebra
  let bF := Module.Basis.ofVectorSpace K F₀
  let v : _ → F := fun i => (bF i : F)
  have hsm : ∀ (r : K) (y : F₀), ((r • y : F₀) : F) = algebraMap K F r * (y : F) := by
    intro r y; rw [Algebra.smul_def]; rfl
  have hv : LinearIndependent K v := by
    let g : F₀ →ₗ[K] F :=
      { toFun := fun x => (x : F)
        map_add' := fun _ _ => rfl
        map_smul' := fun c x => by
          show ((c • x : F₀) : F) = c • (x : F)
          rw [hsm, Algebra.smul_def] }
    exact bF.linearIndependent.map' g (by
      rw [LinearMap.ker_eq_bot]; exact Subtype.val_injective)
  have hsub : Submodule.span Ω (F₀ : Set F) ≤ Submodule.span Ω (Set.range v) := by
    rw [Submodule.span_le]
    intro f hf
    have e := bF.linearCombination_repr ⟨f, hf⟩
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at e
    have e' := congr_arg F₀.subtype e
    rw [map_sum] at e'
    simp only [Subfield.subtype_apply, hsm] at e'
    change f ∈ (Submodule.span Ω (Set.range v) : Set F)
    rw [← e']
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [IsScalarTower.algebraMap_apply K Ω F, ← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨c, hc⟩ := (Finsupp.mem_span_range_iff_exists_finsupp).1 (hsub hx)
  let S := c.support
  let e := S.equivFin
  refine ⟨S.card, fun k => v (e.symm k), fun k => c (e.symm k), fun k => (bF _).2,
    hv.comp _ (Subtype.val_injective.comp e.symm.injective), ?_⟩
  rw [← hc, Finsupp.sum]
  rw [← Finset.sum_coe_sort S]
  rw [← e.symm.sum_comp]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Algebra.smul_def]

theorem mul_mem_span_subfield (F₀ : Subfield F) {a b : F} (ha : a ∈ Submodule.span Ω (F₀ : Set F))
    (hb : b ∈ Submodule.span Ω (F₀ : Set F)) : a * b ∈ Submodule.span Ω (F₀ : Set F) := by
  have h := Submodule.mul_mem_mul ha hb
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  intro z hz
  obtain ⟨x, hx, y, hy, rfl⟩ := hz
  exact F₀.mul_mem hx hy

theorem exists_mul_eq_mem_span_subfield (F₀ : Subfield F)
    (htop : ∀ x : F, x ∈ Subfield.closure ((F₀ : Set F) ∪ Set.range (algebraMap Ω F))) (x : F) :
    ∃ a ∈ Submodule.span Ω (F₀ : Set F), ∃ b ∈ Submodule.span Ω (F₀ : Set F), b ≠ 0 ∧ x * b = a := by
  have h1 : (1 : F) ∈ Submodule.span Ω (F₀ : Set F) := Submodule.subset_span F₀.one_mem
  induction htop x using Subfield.closure_induction with
  | mem y hy =>
    refine ⟨y, ?_, 1, h1, one_ne_zero, mul_one y⟩
    rcases hy with hy | ⟨c, rfl⟩
    · exact Submodule.subset_span hy
    · rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ _ h1
  | one => exact ⟨1, h1, 1, h1, one_ne_zero, mul_one 1⟩
  | add y z _ _ hy hz =>
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hy
    obtain ⟨a', ha', b', hb', hb0', e'⟩ := hz
    refine ⟨a * b' + a' * b, Submodule.add_mem _ (mul_mem_span_subfield F₀ ha hb')
      (mul_mem_span_subfield F₀ ha' hb), b * b', mul_mem_span_subfield F₀ hb hb', mul_ne_zero hb0 hb0', ?_⟩
    rw [← e, ← e']; ring
  | neg y _ hy =>
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hy
    refine ⟨-a, Submodule.neg_mem _ ha, b, hb, hb0, ?_⟩
    rw [← e]; ring
  | inv y _ hy =>
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hy
    by_cases hy0 : y = 0
    · exact ⟨0, Submodule.zero_mem _, 1, h1, one_ne_zero, by simp [hy0]⟩
    · refine ⟨b, hb, a, ha, ?_, ?_⟩
      · rw [← e]; exact mul_ne_zero hy0 hb0
      · rw [← e]; field_simp
  | mul y z _ _ hy hz =>
    obtain ⟨a, ha, b, hb, hb0, e⟩ := hy
    obtain ⟨a', ha', b', hb', hb0', e'⟩ := hz
    refine ⟨a * a', mul_mem_span_subfield F₀ ha ha', b * b', mul_mem_span_subfield F₀ hb hb',
      mul_ne_zero hb0 hb0', ?_⟩
    rw [← e, ← e']; ring

end PadicSections.G.ThetaVarieties
