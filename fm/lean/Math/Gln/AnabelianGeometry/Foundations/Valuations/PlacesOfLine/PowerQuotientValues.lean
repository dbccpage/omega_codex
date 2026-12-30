import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ConjugatePlacesRestriction

noncomputable section

namespace PadicSections
namespace G
namespace PowerQuotientConstantValues

open HE LineArithmeticStep ConstantsPolynomialPullback PolynomialValuesNear QuotientConstantValues PlacesOverInfinityValues PolynomialOrderFinitePlace Polynomial

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K)

theorem coeff_pow_mem_kA {g : Polynomial (RatFuncZModClosure p)} (hg : ∀ n, g.coeff n ∈ kA p) (k : ℕ) :
    ∀ n, (g ^ k).coeff n ∈ kA p := by
  have h : g ^ k ∈ Polynomial.lifts (kS p).subtype := pow_mem (mem_lifts_kS_of_coeff_mem_kA p hg) k
  rw [Polynomial.lifts_iff_coeff_lifts] at h
  intro n
  obtain ⟨x, hx⟩ := h n
  rw [← hx]; exact x.2

theorem hv_mem_kA {g g' : Polynomial (RatFuncZModClosure p)} (hg : ∀ n, g.coeff n ∈ kA p)
    (hg' : ∀ n, g'.coeff n ∈ kA p) {c : RatFuncZModClosure p} (hc : c ∈ kA p) : hv p g g' c ∈ kA p := by
  unfold hv
  exact (kS p).div_mem ((kS p).pow_mem (eval_mem p hc g hg) _)
    ((kS p).pow_mem (eval_mem p hc g' hg') _)

theorem valAt_fin {e1 : D.Om → RatFuncZModClosure p} (W : ValuationSubring (RatFuncZModClosure p)) {c : RatFuncZModClosure p}
    (hc : c ∈ kA p) (hW : W.valuation (cX p - c) < 1) {g g' : Polynomial (RatFuncZModClosure p)}
    (hg : ∀ n, g.coeff n ∈ kA p) (hg' : ∀ n, g'.coeff n ∈ kA p) (h0 : g.eval c ≠ 0)
    (h0' : g'.eval c ≠ 0) {P Q : Polynomial D.Om} (hP : cMapE1 p D e1 P = g ^ g'.natDegree)
    (hQ : cMapE1 p D e1 Q = g' ^ g.natDegree) : CValAt p D e1 W P Q (hv p g g' c) := by
  refine ⟨hv_mem_kA p hg hg' hc, ?_, ?_⟩
  · unfold hv
    exact div_ne_zero (pow_ne_zero _ h0) (pow_ne_zero _ h0')
  · rw [hP, hQ]
    have := quot_close p W hc hW (g ^ g'.natDegree) (g' ^ g.natDegree) (coeff_pow_mem_kA p hg _)
      (coeff_pow_mem_kA p hg' _) (by rw [eval_pow]; exact pow_ne_zero _ h0')
    simp only [eval_pow] at this ⊢
    exact this

theorem valAt_inf {e1 : D.Om → RatFuncZModClosure p} (W : ValuationSubring (RatFuncZModClosure p)) (hX : cX p ∉ W)
    {g g' : Polynomial (RatFuncZModClosure p)} (hm : g.Monic) (hm' : g'.Monic) (hg : ∀ n, g.coeff n ∈ kA p)
    (hg' : ∀ n, g'.coeff n ∈ kA p) {P Q : Polynomial D.Om}
    (hP : cMapE1 p D e1 P = g ^ g'.natDegree) (hQ : cMapE1 p D e1 Q = g' ^ g.natDegree) :
    CValAt p D e1 W P Q 1 := by
  refine ⟨⟨1, le_rfl, by simp⟩, one_ne_zero, ?_⟩
  rw [hP, hQ]
  exact (quot_inf p W hX (g ^ g'.natDegree) (g' ^ g.natDegree) (hm.pow _) (hm'.pow _)
    (by rw [hm.natDegree_pow, hm'.natDegree_pow, mul_comm]) (coeff_pow_mem_kA p hg _) (coeff_pow_mem_kA p hg' _)).2

end PowerQuotientConstantValues
end G
end PadicSections
