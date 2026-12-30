import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.PlacesOfLine.PlacesOverInfinity

noncomputable section

namespace PadicSections
namespace G
namespace IntegralVariableConstantValue

open HE LineArithmeticStep PolynomialValuesNear QuotientConstantValues PlacesOverInfinityValues Polynomial

variable (p : ℕ) [Fact p.Prime]

theorem algebraMap_zmod_mem_kA (z : ZMod p) : algebraMap (ZMod p) (RatFuncZModClosure p) z ∈ kA p :=
  ⟨1, le_rfl, by rw [pow_one, ← map_pow, ZMod.pow_card]⟩

theorem unit_of_far (W : ValuationSubring (RatFuncZModClosure p)) (hXW : cX p ∈ W)
    (hfar : ∀ c ∈ kA p, ¬ W.valuation (cX p - c) < 1) (R : Polynomial (ZMod p)) (hR : R ≠ 0) :
    W.valuation (aeval (cX p) R) = 1 := by
  set φ := algebraMap (ZMod p) (RatFuncZModClosure p)
  have hsp := IsAlgClosed.splits (R.map φ)
  have e := hsp.eq_prod_roots
  rw [aeval_def, eval₂_eq_eval_map, e, eval_mul, eval_C, eval_multiset_prod, Multiset.map_map,
    map_mul, map_multiset_prod, Multiset.map_map]
  have hroot : ∀ r ∈ (R.map φ).roots, r ∈ kA p := by
    intro r hr
    have hne : R.map φ ≠ 0 := (Polynomial.map_ne_zero_iff φ.injective).2 hR
    have := (mem_roots hne).1 hr
    exact FrobeniusPeriodicSubfield.mem_of_root (F := RatFuncZModClosure p) p hne (fun n => by rw [coeff_map]; exact algebraMap_zmod_mem_kA p _) this
  have hlead : W.valuation (R.map φ).leadingCoeff = 1 := by
    apply valuation_eq_one_of_mem_kA p W
    · rw [leadingCoeff_map]; exact algebraMap_zmod_mem_kA p _
    · rw [leadingCoeff_map]
      exact (map_ne_zero_iff φ φ.injective).2 (leadingCoeff_ne_zero.2 hR)
  rw [hlead, one_mul]
  apply Multiset.prod_eq_one
  intro v hv
  rw [Multiset.mem_map] at hv
  obtain ⟨r, hr, rfl⟩ := hv
  simp only [Function.comp_apply, eval_sub, eval_X, eval_C]
  have hr' := hroot r hr
  have h1 : W.valuation (cX p - r) ≤ 1 :=
    val_le_one W (W.sub_mem hXW (mem_valuationSubring_of_mem_kA p W hr'))
  exact le_antisymm h1 (not_lt.1 (hfar r hr'))

theorem map_poly (P : Polynomial (ZMod p)) :
    algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p) (algebraMap (Polynomial (ZMod p)) (RatFunc (ZMod p)) P) =
      aeval (cX p) P := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ, map_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow, RatFunc.algebraMap_X,
      RatFunc.algebraMap_C]
    simp only [aeval_mul, aeval_C, aeval_X_pow, cX]
    congr 1

theorem xval (W : ValuationSubring (RatFuncZModClosure p)) (hW : W ≠ ⊤) (hXW : cX p ∈ W) :
    ∃ c ∈ kA p, W.valuation (cX p - c) < 1 := by
  by_contra hno
  have hfar : ∀ c ∈ kA p, ¬ W.valuation (cX p - c) < 1 := fun c hc h => hno ⟨c, hc, h⟩
  apply hW
  have hle : ∀ P : Polynomial (ZMod p), W.valuation (aeval (cX p) P) ≤ 1 := by
    intro P
    by_cases hP : P = 0
    · rw [hP, map_zero, map_zero]; exact zero_le'
    · rw [unit_of_far p W hXW hfar P hP]
  have hrat : ∀ z : RatFunc (ZMod p), algebraMap _ (RatFuncZModClosure p) z ∈ W := by
    intro z
    rw [← RatFunc.num_div_denom z, map_div₀, map_poly, map_poly]
    apply (W.valuation_le_one_iff _).1
    rw [map_div₀, unit_of_far p W hXW hfar _ (RatFunc.denom_ne_zero z), div_one]
    exact hle _
  refine le_antisymm le_top fun a _ => ?_
  have hint : IsIntegral (RatFunc (ZMod p)) a := Algebra.IsIntegral.isIntegral a
  obtain ⟨m, hm, hma⟩ := hint
  have hlift : (m.map (algebraMap (RatFunc (ZMod p)) (RatFuncZModClosure p))) ∈ Polynomial.lifts (algebraMap W (RatFuncZModClosure p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, hrat _⟩, rfl⟩
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (hm.map _)
  have hiW : IsIntegral W a := by
    refine ⟨q, hqm, ?_⟩
    rw [eval₂_eq_eval_map, hq, eval_map, hma]
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := W) (K := RatFuncZModClosure p)).1 hiW
  rw [← hy]
  exact y.2

end IntegralVariableConstantValue
end G
end PadicSections
