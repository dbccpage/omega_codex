import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Constants
import Gln.AnabelianGeometry.Foundations.Curves.IntegralModelBasis.ScalingToUnit
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRoch.Part01
import Gln.AnabelianGeometry.Foundations.Curves.RiemannRochSpaces.ValuationCriterion
import Gln.AnabelianGeometry.Foundations.Curves.RegularFunctions.Constant
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section M4B
variable {K L : Type} [Field K] [Field L] [Algebra K L]

theorem mem_of_val_at_place {P : HPlace K L} {x : L} {c : K} (h : Val P x c) : x ∈ P.1 := by
  have h1 : x - algebraMap K L c ∈ P.1 := (P.1.valuation_le_one_iff _).1 (le_of_lt h)
  have h2 : algebraMap K L c ∈ P.1 := P.2.1 c
  simpa using P.1.add_mem _ _ h1 h2

theorem val_algebraMap_eq {P : HPlace K L} {z c : K} (h : Val P (algebraMap K L z) c) : c = z := by
  by_contra hne
  have h1 := Q.PoleBoundCriterion.valuation_algebraMap_eq_one₃ P (sub_ne_zero.2 (Ne.symm hne))
  have h2 : P.1.valuation (algebraMap K L z - algebraMap K L c) < 1 := h
  rw [← map_sub, h1] at h2
  exact lt_irrefl _ h2

theorem ne_zero_of_val_ne_zero {P : HPlace K L} {x : L} {c : K} (h : Val P x c) (hc : c ≠ 0) : x ≠ 0 := by
  rintro rfl
  have h2 : P.1.valuation (0 - algebraMap K L c) < 1 := h
  rw [zero_sub, Valuation.map_neg, Q.PoleBoundCriterion.valuation_algebraMap_eq_one₃ P hc] at h2
  exact lt_irrefl _ h2

theorem val_eq_zero_of_valuation_lt_one {P : HPlace K L} {x : L} {c : K} (h : Val P x c) (hx : P.1.valuation x < 1) : c = 0 := by
  by_contra hne
  have h2 : P.1.valuation (x - algebraMap K L c) < 1 := h
  have h3 : algebraMap K L c = x - (x - algebraMap K L c) := by ring
  have h4 : P.1.valuation (algebraMap K L c) < 1 := by
    rw [h3]
    exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hx h2)
  rw [Q.PoleBoundCriterion.valuation_algebraMap_eq_one₃ P hne] at h4
  exact lt_irrefl _ h4

end M4B
end PadicSections.G.LocalCurveModels
