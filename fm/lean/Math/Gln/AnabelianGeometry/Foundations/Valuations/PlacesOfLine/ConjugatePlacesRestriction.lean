import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.PolynomialPullback
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.ConjugatePointOrders

noncomputable section

namespace PadicSections
namespace G
namespace PlacesSameRestriction

open HE LineArithmeticStep ConstantsPolynomialPullback PolynomialOrderFinitePlace OrdersAtInfinity ConjugatePointsOrders Polynomial

variable {K : Type} [Field K] (p : ℕ) [Fact p.Prime] (D : Datum K)

theorem coeff_cMapE1_mem_kA {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) {P : Polynomial D.Om}
    (hP : ∀ n, P.coeff n ∈ algebraicConstants p D) (n : ℕ) : (cMapE1 p D e1 P).coeff n ∈ kA p := by
  rw [cMap_coeff p D he]; exact he.2.1 (hP n)

theorem cMap_ne {e1 : D.Om → RatFuncZModClosure p} {Q : Polynomial D.Om}
    (h : (cMapE1 p D e1 Q).eval (cX p) ≠ 0) : cMapE1 p D e1 Q ≠ 0 := by
  intro h0; rw [h0, eval_zero] at h; exact h rfl

theorem same_inf {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) (W W' : ValuationSubring (RatFuncZModClosure p))
    (hW : cX p ∉ W) (hW' : cX p ∉ W') : CSameK p D e1 W W' := by
  intro P Q hco hQ
  rw [mem_iff_inf p W hW (coeff_cMapE1_mem_kA p D he fun n => (hco n).1) (coeff_cMapE1_mem_kA p D he fun n => (hco n).2)
      (cMap_ne p D hQ),
    mem_iff_inf p W' hW' (coeff_cMapE1_mem_kA p D he fun n => (hco n).1) (coeff_cMapE1_mem_kA p D he fun n => (hco n).2)
      (cMap_ne p D hQ)]

variable [CharP D.Om p]

theorem same_conj {e1 : D.Om → RatFuncZModClosure p} (he : IsConstantFieldEmbedding p D e1) (W W' : ValuationSubring (RatFuncZModClosure p))
    {c₀ c₁ : RatFuncZModClosure p} (hc₀ : c₀ ∈ kA p) (hc₁ : c₁ ∈ kA p) (hW : W.valuation (cX p - c₀) < 1)
    (hW' : W'.valuation (cX p - c₁) < 1) (hcj : Conj p (constantFieldImage p D he) c₀ c₁) :
    CSameK p D e1 W W' := by
  intro P Q hco hQ
  have hPk : ∀ n, (cMapE1 p D e1 P).coeff n ∈ constantFieldImage p D he := fun n => by
    rw [cMap_coeff p D he]; exact e1_mem p D he (hco n).1
  have hQk : ∀ n, (cMapE1 p D e1 Q).coeff n ∈ constantFieldImage p D he := fun n => by
    rw [cMap_coeff p D he]; exact e1_mem p D he (hco n).2
  rw [mem_iff_ord p W hc₀ hW (coeff_cMapE1_mem_kA p D he fun n => (hco n).1)
      (coeff_cMapE1_mem_kA p D he fun n => (hco n).2) (cMap_ne p D hQ),
    mem_iff_ord p W' hc₁ hW' (coeff_cMapE1_mem_kA p D he fun n => (hco n).1)
      (coeff_cMapE1_mem_kA p D he fun n => (hco n).2) (cMap_ne p D hQ),
    mult_conj p (constantFieldImage p D he) (kP_subset_kA p D he) hc₀ hcj _ hPk,
    mult_conj p (constantFieldImage p D he) (kP_subset_kA p D he) hc₀ hcj _ hQk]

end PlacesSameRestriction
end G
end PadicSections
