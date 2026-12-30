import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ConstantValueOfCoordinate

noncomputable section

namespace PadicSections
namespace G
namespace PolynomialOrderFinitePlace

open HE LineArithmeticStep PolynomialValuesNear QuotientConstantValues PlacesOverInfinityValues Polynomial

variable (p : ℕ) [Fact p.Prime]

abbrev kS : Subfield (RatFuncZModClosure p) := FrobeniusPeriodicSubfield.sub (F := RatFuncZModClosure p) p

theorem mem_lifts_kS_of_coeff_mem_kA {P : Polynomial (RatFuncZModClosure p)} (hP : ∀ n, P.coeff n ∈ kA p) :
    P ∈ Polynomial.lifts (kS p).subtype := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  exact ⟨⟨_, hP n⟩, rfl⟩

theorem coeffs_div {P : Polynomial (RatFuncZModClosure p)} (hP : ∀ n, P.coeff n ∈ kA p) {c : RatFuncZModClosure p}
    (hc : c ∈ kA p) (m : ℕ) : ∀ n, (P /ₘ (X - C c) ^ m).coeff n ∈ kA p := by
  obtain ⟨PS, hPS⟩ := mem_lifts_kS_of_coeff_mem_kA p hP
  have hPS' : PS.map (kS p).subtype = P := hPS
  have hc' : c ∈ kS p := hc
  have hmon : ((X - C (⟨c, hc'⟩ : kS p)) ^ m).Monic := (monic_X_sub_C _).pow m
  have e : (PS /ₘ (X - C (⟨c, hc'⟩ : kS p)) ^ m).map (kS p).subtype = P /ₘ (X - C c) ^ m := by
    rw [map_divByMonic _ hmon, hPS']
    simp
  intro n
  rw [← e, coeff_map]
  exact Subtype.property _

theorem val_ord (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p} (hc : c ∈ kA p)
    (hW : W.valuation (cX p - c) < 1) {P : Polynomial (RatFuncZModClosure p)} (hP : ∀ n, P.coeff n ∈ kA p)
    (h0 : P ≠ 0) :
    W.valuation (P.eval (cX p)) = W.valuation (cX p - c) ^ P.rootMultiplicity c := by
  set m := P.rootMultiplicity c
  have e := pow_mul_divByMonic_rootMultiplicity_eq P c
  have hS : (P /ₘ (X - C c) ^ m).eval c ≠ 0 := eval_divByMonic_pow_rootMultiplicity_ne_zero c h0
  have hu := unit_near p W hc hW _ (coeffs_div p hP hc m) hS
  conv_lhs => rw [← e]
  rw [eval_mul, map_mul, hu, mul_one, eval_pow, eval_sub, eval_X, eval_C, map_pow]

theorem gamma_pos (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p} (hc : c ∈ kA p) :
    0 < W.valuation (cX p - c) := (W.valuation.pos_iff).2 (sub_ne p c hc)

theorem eval_ne (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p} (hc : c ∈ kA p)
    (hW : W.valuation (cX p - c) < 1) {Q : Polynomial (RatFuncZModClosure p)} (hQ : ∀ n, Q.coeff n ∈ kA p)
    (h0 : Q ≠ 0) : Q.eval (cX p) ≠ 0 := by
  intro h
  have := val_ord p W hc hW hQ h0
  rw [h, map_zero] at this
  exact (pow_pos (gamma_pos p W hc) _).ne' this.symm

theorem mem_iff_ord (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p} (hc : c ∈ kA p)
    (hW : W.valuation (cX p - c) < 1) {P Q : Polynomial (RatFuncZModClosure p)} (hP : ∀ n, P.coeff n ∈ kA p)
    (hQ : ∀ n, Q.coeff n ∈ kA p) (hQ0 : Q ≠ 0) :
    P.eval (cX p) / Q.eval (cX p) ∈ W ↔ P = 0 ∨ Q.rootMultiplicity c ≤ P.rootMultiplicity c := by
  by_cases hP0 : P = 0
  · simp [hP0]
  simp only [hP0, false_or]
  rw [← W.valuation_le_one_iff, map_div₀, val_ord p W hc hW hP hP0, val_ord p W hc hW hQ hQ0]
  have hg := gamma_pos p W hc
  rw [div_le_one₀ (pow_pos hg _)]
  exact pow_le_pow_iff_right_of_lt_one₀ hg hW

end PolynomialOrderFinitePlace
end G
end PadicSections
