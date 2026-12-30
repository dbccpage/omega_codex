import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorsModPrime.DegreeZeroSumZero

namespace PadicSections
namespace G
open B

variable {k F : Type} [Field k] [Field F] [Algebra k F]

theorem exists_deg_zero_divisorReductionMod_eq (l : ℕ) [NeZero l] (hd : ∀ V : HPlace k F, V.deg = 1)
    (v : HPlace k F →₀ ZMod l) (hv : v ∈ SumZeroFinsupp (HPlace k F) (ZMod l)) :
    ∃ D : HDiv k F, HDiv.deg D = 0 ∧ DivisorReductionMod k F l D = v := by
  by_cases h0 : v = 0
  · exact ⟨0, by simp [HDiv.deg], by subst h0; ext; simp [DivisorReductionMod]⟩
  obtain ⟨P, -⟩ := Finsupp.support_nonempty_iff.2 h0
  set D0 : HDiv k F := Finsupp.mapRange (fun a : ZMod l => ((a.val : ℕ) : ℤ)) (by simp) v
  have hr : DivisorReductionMod k F l D0 = v := by ext V; simp [D0, DivisorReductionMod]
  set s : ℤ := D0.sum fun _ n => n
  have hs : (s : ZMod l) = 0 := by
    rw [← sum_divisorReductionMod_eq_cast, hr]; exact hv
  refine ⟨D0 - Finsupp.single P s, ?_, ?_⟩
  · rw [deg_eq_sum_of_place_deg_one₂ hd, Finsupp.sum_sub_index (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
    simp [s]
  · rw [divisorReductionMod_sub, hr]
    have : DivisorReductionMod k F l (Finsupp.single P s) = 0 := by
      simp [DivisorReductionMod, Finsupp.mapRange_single, hs]
    rw [this, sub_zero]

end G
end PadicSections
