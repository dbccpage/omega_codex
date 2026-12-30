import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.KummerReduction.GaussNorm

noncomputable section

namespace PadicSections
namespace G

open Polynomial

section

variable {F F' : Type} [Field F] [Field F'] [Algebra F F'] {A : ValuationSubring F}
  {Fb : Type} [Field Fb] (res : A →+* Fb)

theorem root_mem_valuationSubring_of_pow_eq {B : ValuationSubring F'} (hB : B.comap (algebraMap F F') = A) {l : ℕ}
    (hl : l ≠ 0) {f : F} (hf : f ∈ A) {y : F'} (hy : y ^ l = algebraMap F F' f) : y ∈ B := by
  by_contra hyB
  have h1 : 1 < B.valuation y := by rw [← not_le, B.valuation_le_one_iff]; exact hyB
  have h2 : B.valuation (y ^ l) ≤ 1 := by
    rw [hy, B.valuation_le_one_iff, algebraMap_mem_iff_of_comap_eq hB]; exact hf
  rw [map_pow] at h2
  exact absurd h2 (not_le.2 (one_lt_pow₀ h1 hl))

theorem mem_iff_exists_sum_integral_coeff_root_pow {B : ValuationSubring F'} (hB : B.comap (algebraMap F F') = A)
    (hsurj : Function.Surjective res) (hres0 : ∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1)
    {l : ℕ} (hl : 0 < l) {f : F} (hf : f ∈ A) (hirr : Irreducible (X ^ l - C (res ⟨f, hf⟩)))
    {y : F'} (hy : y ^ l = algebraMap F F' f)
    (hyF : IntermediateField.adjoin F ({y} : Set F') = ⊤) (z : F') :
    z ∈ B ↔ ∃ a : Fin l → F, (∀ i, a i ∈ A) ∧ z = ∑ i, algebraMap F F' (a i) * y ^ (i : ℕ) := by
  have hyB := root_mem_valuationSubring_of_pow_eq hB hl.ne' hf hy
  constructor
  · intro hz
    obtain ⟨a, rfl⟩ := exists_eq_sum_mul_root_pow hl hy hyF z
    refine ⟨a, fun i => ?_, rfl⟩
    by_cases h0 : ∃ i₀, a i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := h0
      obtain ⟨j, hj, hv⟩ := gauss_norm_valuation_sum_eq_max res hB hsurj hres0 hf hirr hyB hy a i₀ hi₀
      rw [← algebraMap_mem_iff_of_comap_eq hB, ← B.valuation_le_one_iff]
      exact (hj i).trans (hv ▸ (B.valuation_le_one_iff _).2 hz)
    · push Not at h0
      rw [h0 i]; exact A.zero_mem
  · rintro ⟨a, ha, rfl⟩
    refine B.sum_mem fun i _ => B.mul_mem _ _ ((algebraMap_mem_iff_of_comap_eq hB _).2 (ha i)) (B.pow_mem hyB _)

theorem valuationSubring_unique_of_irreducible_residue {B₁ B₂ : ValuationSubring F'} (h₁ : B₁.comap (algebraMap F F') = A)
    (h₂ : B₂.comap (algebraMap F F') = A)
    (hsurj : Function.Surjective res) (hres0 : ∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1)
    {l : ℕ} (hl : 0 < l) {f : F} (hf : f ∈ A) (hirr : Irreducible (X ^ l - C (res ⟨f, hf⟩)))
    {y : F'} (hy : y ^ l = algebraMap F F' f)
    (hyF : IntermediateField.adjoin F ({y} : Set F') = ⊤) : B₁ = B₂ :=
  ValuationSubring.ext _ _ fun z => by
    rw [mem_iff_exists_sum_integral_coeff_root_pow res h₁ hsurj hres0 hl hf hirr hy hyF,
      mem_iff_exists_sum_integral_coeff_root_pow res h₂ hsurj hres0 hl hf hirr hy hyF]

theorem exists_valuation_eq_valuation_algebraMap_kummer {B : ValuationSubring F'} (hB : B.comap (algebraMap F F') = A)
    (hsurj : Function.Surjective res) (hres0 : ∀ a : A, res a = 0 ↔ A.valuation (a : F) < 1)
    {l : ℕ} (hl : 0 < l) {f : F} (hf : f ∈ A) (hirr : Irreducible (X ^ l - C (res ⟨f, hf⟩)))
    {y : F'} (hy : y ^ l = algebraMap F F' f)
    (hyF : IntermediateField.adjoin F ({y} : Set F') = ⊤) (z : F') :
    ∃ a : F, B.valuation z = B.valuation (algebraMap F F' a) := by
  have hyB := root_mem_valuationSubring_of_pow_eq hB hl.ne' hf hy
  obtain ⟨a, rfl⟩ := exists_eq_sum_mul_root_pow hl hy hyF z
  by_cases h0 : ∃ i₀, a i₀ ≠ 0
  · obtain ⟨i₀, hi₀⟩ := h0
    obtain ⟨j, -, hv⟩ := gauss_norm_valuation_sum_eq_max res hB hsurj hres0 hf hirr hyB hy a i₀ hi₀
    exact ⟨a j, hv⟩
  · push Not at h0
    exact ⟨0, by simp [h0]⟩

end

end G
end PadicSections
