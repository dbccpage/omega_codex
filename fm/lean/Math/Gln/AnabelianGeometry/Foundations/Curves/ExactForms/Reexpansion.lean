import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.DistinctOrdersModP

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv

theorem frobeniusCoeff_reexpand_shift {F Ω : Type} [Field F] [Field Ω] [Algebra Ω F] {p : ℕ} [Fact p.Prime]
    [CharP F p] (c : Ω) (σ : F) (G : Fin p → F) (r : Fin p → Fin p → Ω)
    (hr : ∀ j l : Fin p, r j l ^ p = ((j : ℕ).choose (l : ℕ) : Ω) * c ^ ((j : ℕ) - (l : ℕ))) :
    ∑ l : Fin p, (∑ j : Fin p, algebraMap Ω F (r j l) * G j) ^ p * σ ^ (l : ℕ) =
      ∑ j : Fin p, G j ^ p * (algebraMap Ω F c + σ) ^ (j : ℕ) := by
  have h1 : ∀ l : Fin p, (∑ j : Fin p, algebraMap Ω F (r j l) * G j) ^ p =
      ∑ j : Fin p, algebraMap Ω F (((j : ℕ).choose (l : ℕ) : Ω) * c ^ ((j : ℕ) - (l : ℕ))) * G j ^ p := by
    intro l
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, hr]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm (algebraMap Ω F c) σ, add_pow, Finset.mul_sum]
  have hj : (j : ℕ) + 1 ≤ p := j.2
  rw [Fin.sum_univ_eq_sum_range (fun l => algebraMap Ω F (((j : ℕ).choose l : Ω) * c ^ ((j : ℕ) - l)) *
      G j ^ p * σ ^ l) p]
  rw [← Finset.sum_subset (Finset.range_subset_range.mpr hj)]
  · refine Finset.sum_congr rfl fun m _ => ?_
    simp only [map_mul, map_natCast, map_pow]
    ring
  · intro l _ hl
    rw [Finset.mem_range, not_lt] at hl
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

end PadicSections.G
