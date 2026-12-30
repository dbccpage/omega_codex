import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.BoundedElements.IntegralOfBounded

noncomputable section

namespace PadicSections.G.ValuationBoundedElements

open PadicSections.G.NorthcottReduction PadicSections.G.BoundedPolynomialFiniteness PadicSections.G.StandardBoundingSetNorthcott

variable {p d : ℕ} {k : Type} [Field k] [Algebra (MvRatFuncZMod p d) k]

def Bd (p d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k] (E : ℕ) (y : k) : Prop :=
  ∀ w : ValuationSubring k, ∃ γ ∈ standardBoundingSet p d k E, w.valuation y ≤ w.valuation γ

theorem one_mem_standardBoundingSet (E : ℕ) : (1 : k) ∈ standardBoundingSet p d k E := by
  classical
  simp [standardBoundingSet]

def mu (p d : ℕ) (k : Type) [Field k] [Algebra (MvRatFuncZMod p d) k] (w : ValuationSubring k) :
    w.ValueGroup :=
  (standardBoundingSet p d k 1).sup' ⟨1, one_mem_standardBoundingSet 1⟩ w.valuation

theorem one_le_boundingValue (w : ValuationSubring k) : 1 ≤ mu p d k w := by
  have := Finset.le_sup' w.valuation (one_mem_standardBoundingSet (p := p) (d := d) (k := k) 1)
  simpa [mu] using this

theorem bounded_iff_valuation_le_pow (E : ℕ) (y : k) :
    Bd p d k E y ↔ ∀ w : ValuationSubring k, w.valuation y ≤ mu p d k w ^ E := by
  classical
  constructor
  · intro h w
    obtain ⟨γ, hγ, hle⟩ := h w
    refine hle.trans ?_
    simp only [standardBoundingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hγ
    rcases hγ with rfl | ⟨j, rfl⟩
    · rw [map_one]; exact one_le_pow₀ (one_le_boundingValue w)
    · rw [map_pow]
      refine pow_le_pow_left₀ zero_le ?_ E
      have hm : mvPolynomialToExtensionField p d k (MvPolynomial.X j) ^ 1 ∈ standardBoundingSet p d k 1 := by
        classical
        exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem
          (fun j => mvPolynomialToExtensionField p d k (MvPolynomial.X j) ^ 1) (Finset.mem_univ j))
      have h2 : w.valuation (mvPolynomialToExtensionField p d k (MvPolynomial.X j) ^ 1) ≤ mu p d k w :=
        Finset.le_sup' w.valuation hm
      simpa only [pow_one] using h2
  · intro h w
    obtain ⟨γ0, hγ0, heq⟩ := Finset.exists_mem_eq_sup' ⟨1, one_mem_standardBoundingSet (p := p) (d := d) (k := k) 1⟩ w.valuation
    refine ⟨γ0 ^ E, ?_, ?_⟩
    · simp only [standardBoundingSet, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hγ0 ⊢
      rcases hγ0 with rfl | ⟨j, rfl⟩
      · left; simp
      · right; exact ⟨j, by rw [pow_one]⟩
    · rw [map_pow]
      have : mu p d k w = w.valuation γ0 := heq
      rw [← this]; exact h w

theorem boundedElement_mul {E E' : ℕ} {y z : k} (hy : Bd p d k E y) (hz : Bd p d k E' z) :
    Bd p d k (E + E') (y * z) := by
  rw [bounded_iff_valuation_le_pow] at *
  intro w
  rw [map_mul, pow_add]
  exact mul_le_mul' (hy w) (hz w)

theorem boundedElement_add {E : ℕ} {y z : k} (hy : Bd p d k E y) (hz : Bd p d k E z) :
    Bd p d k E (y + z) := by
  rw [bounded_iff_valuation_le_pow] at *
  intro w
  exact (Valuation.map_add _ _ _).trans (max_le (hy w) (hz w))

theorem boundedElement_neg {E : ℕ} {y : k} (hy : Bd p d k E y) : Bd p d k E (-y) := by
  rw [bounded_iff_valuation_le_pow] at *
  intro w; rw [Valuation.map_neg]; exact hy w

theorem boundedElement_mono {E E' : ℕ} (h : E ≤ E') {y : k} (hy : Bd p d k E y) : Bd p d k E' y := by
  rw [bounded_iff_valuation_le_pow] at *
  intro w
  exact (hy w).trans (pow_le_pow_right₀ (one_le_boundingValue w) h)

theorem boundedElement_zero (E : ℕ) : Bd p d k E (0 : k) := by
  rw [bounded_iff_valuation_le_pow]; intro w; simp

theorem valuation_bounded_one (E : ℕ) : Bd p d k E (1 : k) := by
  rw [bounded_iff_valuation_le_pow]; intro w; rw [map_one]; exact one_le_pow₀ (one_le_boundingValue w)

theorem boundedElement_sum {ι' : Type} (s : Finset ι') (E : ℕ) (f : ι' → k)
    (h : ∀ i ∈ s, Bd p d k E (f i)) : Bd p d k E (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using boundedElement_zero E
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact boundedElement_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end PadicSections.G.ValuationBoundedElements
