import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.HenselNormLifting.FibreReduction
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.MainTheorem.FunctionFieldStatement

noncomputable section

namespace PadicSections
namespace G

open PadicSections.B PadicSections.V

theorem divisor_eq_zero_of_nonneg_of_deg_eq_zero {K L : Type} [Field K] [Field L] [Algebra K L]
    (hall : ∀ V : HPlace K L, V.deg = 1) (Y : HDiv K L) (h0 : ∀ V, 0 ≤ Y V)
    (hd : HDiv.deg Y = 0) : Y = 0 := by
  classical
  unfold HDiv.deg Finsupp.sum at hd
  simp only [hall, Nat.cast_one, mul_one] at hd
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun V _ => h0 V)).1 hd
  ext V
  by_cases hV : V ∈ Y.support
  · exact hz V hV
  · simpa using hV

theorem divisor_deg_smul_sum_single {K L : Type} [Field K] [Field L] [Algebra K L]
    (hall : ∀ V : HPlace K L, V.deg = 1) (n g : ℕ) (P : Fin g → HPlace K L) :
    HDiv.deg (n • ∑ i, Finsupp.single (P i) (1 : ℤ)) = n * g := by
  change degHom K L _ = _
  rw [map_nsmul, map_sum]
  have : ∀ i, degHom K L (Finsupp.single (P i) (1 : ℤ)) = 1 := by
    intro i
    change HDiv.deg _ = _
    unfold HDiv.deg
    rw [Finsupp.sum_single_index (by simp), one_mul, hall, Nat.cast_one]
  simp [this]

theorem eq_of_valuation_sub_algebraMap_lt_one₃ {K L : Type} [Field K] [Field L] [Algebra K L] (W : HPlace K L) (x : L)
    (c d : K) (hc : W.1.valuation (x - algebraMap K L c) < 1)
    (hd : W.1.valuation (x - algebraMap K L d) < 1) : c = d := by
  by_contra hne
  have hs : W.1.valuation (algebraMap K L (d - c)) < 1 := by
    have e : algebraMap K L (d - c) = (x - algebraMap K L c) - (x - algebraMap K L d) := by
      rw [map_sub]; ring
    rw [e]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hc hd)
  rw [place_valuation_algebraMap_eq_one₅ (sub_ne_zero.2 (Ne.symm hne)) W] at hs
  exact lt_irrefl _ hs

end G
end PadicSections
