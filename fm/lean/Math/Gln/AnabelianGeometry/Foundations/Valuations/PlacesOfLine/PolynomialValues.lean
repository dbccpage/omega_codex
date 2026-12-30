import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ArithmeticStepStatement
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.FrobeniusPeriodicSubfield
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FrobeniusCorrespondenceLevels.FrobeniusConjugation

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialValuesNear

open HE LineArithmeticStep Polynomial

variable (p : ℕ) [Fact p.Prime]

theorem val_le_one {A : Type} [Field A] (W : ValuationSubring A) {x : A} (hx : x ∈ W) :
    W.valuation x ≤ 1 := (W.valuation_le_one_iff x).2 hx

theorem mem_valuationSubring_of_mem_kA (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p} (hc : c ∈ kA p) : c ∈ W :=
  FrobeniusOnConstants.mem_valuationSubring_of_mem_kSet p W hc

theorem valuation_eq_one_of_mem_kA (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p} (hc : c ∈ kA p) (h0 : c ≠ 0) :
    W.valuation c = 1 := by
  have h1 := val_le_one W (mem_valuationSubring_of_mem_kA p W hc)
  have h2 := val_le_one W (mem_valuationSubring_of_mem_kA p W (FrobeniusOnConstants.inv_mem_kSet p hc))
  rw [map_inv₀] at h2
  have hpos : 0 < W.valuation c := (W.valuation.pos_iff).2 h0
  exact le_antisymm h1 (by
    by_contra hlt
    push Not at hlt
    exact absurd (one_lt_inv_iff₀.2 ⟨hpos, hlt⟩) (not_lt.2 h2))

theorem eval_close (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p} (hc : c ∈ kA p)
    (hW : W.valuation (cX p - c) < 1) (P : Polynomial (RatFuncZModClosure p)) (hP : ∀ n, P.coeff n ∈ kA p) :
    W.valuation (P.eval (cX p) - P.eval c) < 1 := by
  have hcW : c ∈ W := mem_valuationSubring_of_mem_kA p W hc
  have hxc : cX p - c ∈ W := (W.valuation_le_one_iff _).1 hW.le
  have hxW : cX p ∈ W := by
    have := W.add_mem _ _ hxc hcW
    simpa using this
  set T : Subring (RatFuncZModClosure p) := W.toSubring
  have hPT : (P.coeffs : Set (RatFuncZModClosure p)) ⊆ T := by
    intro z hz
    obtain ⟨n, -, rfl⟩ := Polynomial.mem_coeffs_iff.1 hz
    exact mem_valuationSubring_of_mem_kA p W (hP n)
  set PT := P.toSubring T hPT
  have hmap : PT.map T.subtype = P := Polynomial.map_toSubring P T hPT
  obtain ⟨r, hr⟩ := Polynomial.sub_dvd_eval_sub (⟨cX p, hxW⟩ : T) ⟨c, hcW⟩ PT
  have hev : ∀ y : T, ((PT.eval y : T) : RatFuncZModClosure p) = P.eval (y : RatFuncZModClosure p) := by
    intro y
    conv_rhs => rw [← hmap]
    rw [Polynomial.eval_map, show ((y : RatFuncZModClosure p)) = T.subtype y from rfl, Polynomial.eval₂_at_apply]
    rfl
  have key : P.eval (cX p) - P.eval c = (cX p - c) * (r : RatFuncZModClosure p) := by
    have := congrArg (fun z : T => (z : RatFuncZModClosure p)) hr
    simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul] at this
    rw [hev, hev] at this
    exact this
  rw [key, map_mul]
  calc W.valuation (cX p - c) * W.valuation (r : RatFuncZModClosure p) ≤ W.valuation (cX p - c) * 1 :=
        by gcongr; exact val_le_one W r.2
    _ < 1 := by rw [mul_one]; exact hW

end PolynomialValuesNear
end G
end PadicSections
