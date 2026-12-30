import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.TripodFamily.InertiaConjugation

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots EulerProductAndPowerSums RationalSubfieldSection SecGcInstI0.P HR.RatFuncPlaceTransport

variable {K : Type} [Field K]

abbrev PolynomialToRatFunc (P : Polynomial (HE.Cl K)) : Lr K := P.eval₂ (algebraMap (HE.Cl K) (Lr K)) RatFunc.X

theorem algebraMap_eq_polynomialToRatFunc (P : Polynomial (HE.Cl K)) :
    algebraMap (Polynomial (HE.Cl K)) (Lr K) P = PolynomialToRatFunc P := by
  have h : algebraMap (Polynomial (HE.Cl K)) (Lr K) =
      Polynomial.eval₂RingHom (algebraMap (HE.Cl K) (Lr K)) RatFunc.X := by
    apply Polynomial.ringHom_ext
    · intro c; simp [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    · simp [RatFunc.algebraMap_X]
  rw [h]; rfl

theorem exists_coeff_max_valuation₂ (u : ValuationSubring (HE.Cl K)) (f : Polynomial (HE.Cl K)) (hf : f ≠ 0) :
    ∃ i0, f.coeff i0 ≠ 0 ∧ ∀ i, u.valuation (f.coeff i) ≤ u.valuation (f.coeff i0) := by
  obtain ⟨i0, hi0, hmax⟩ := f.support.exists_max_image (fun i => u.valuation (f.coeff i))
    (Polynomial.support_nonempty.2 hf)
  refine ⟨i0, Polynomial.mem_support_iff.1 hi0, fun i => ?_⟩
  by_cases hi : f.coeff i = 0
  · rw [hi, map_zero]; exact zero_le'
  · exact hmax i (Polynomial.mem_support_iff.2 hi)

theorem primitive_normalize_coeff (u : ValuationSubring (HE.Cl K)) (f : Polynomial (HE.Cl K)) (i0 : ℕ)
    (hc : f.coeff i0 ≠ 0) (hm : ∀ i, u.valuation (f.coeff i) ≤ u.valuation (f.coeff i0)) :
    (∀ i, (Polynomial.C (f.coeff i0)⁻¹ * f).coeff i ∈ u) ∧
      u.valuation ((Polynomial.C (f.coeff i0)⁻¹ * f).coeff i0) = 1 := by
  have hpos : 0 < u.valuation (f.coeff i0) := (Valuation.pos_iff _).2 hc
  refine ⟨fun i => ?_, ?_⟩
  · rw [Polynomial.coeff_C_mul, ← u.valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_iff₀ hpos, mul_one]
    exact hm i
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc, map_one]

theorem polynomialToRatFunc_eq_coeff_mul_normalize (f : Polynomial (HE.Cl K)) (i0 : ℕ) (hc : f.coeff i0 ≠ 0) :
    PolynomialToRatFunc f = algebraMap (HE.Cl K) (Lr K) (f.coeff i0) *
      PolynomialToRatFunc (Polynomial.C (f.coeff i0)⁻¹ * f) := by
  conv_lhs => rw [show f = Polynomial.C (f.coeff i0) * (Polynomial.C (f.coeff i0)⁻¹ * f) by
    rw [← mul_assoc, ← Polynomial.C_mul, mul_inv_cancel₀ hc, Polynomial.C_1, one_mul]]
  simp only [PolynomialToRatFunc, Polynomial.eval₂_mul, Polynomial.eval₂_C]

theorem gaussRing_valuation (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring (Lr K))
    (hV : TowerReductionStatements.GaussL (K := K) u (RatFunc.X : Lr K) V) (f : Polynomial (HE.Cl K)) (i0 : ℕ)
    (hc : f.coeff i0 ≠ 0) (hm : ∀ i, u.valuation (f.coeff i) ≤ u.valuation (f.coeff i0)) :
    V.valuation (PolynomialToRatFunc f) = V.valuation (algebraMap (HE.Cl K) (Lr K) (f.coeff i0)) := by
  obtain ⟨h1, h2⟩ := primitive_normalize_coeff u f i0 hc hm
  rw [polynomialToRatFunc_eq_coeff_mul_normalize f i0 hc, map_mul, hV.2 _ h1 ⟨i0, h2⟩, mul_one]

theorem gaussRing_valuation_constant (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring (Lr K))
    (hV : TowerReductionStatements.GaussL (K := K) u (RatFunc.X : Lr K) V) (c : HE.Cl K) :
    V.valuation (algebraMap (HE.Cl K) (Lr K) c) ≤ 1 ↔ u.valuation c ≤ 1 := by
  rw [V.valuation_le_one_iff, u.valuation_le_one_iff]; exact hV.1 c

theorem gaussRing_valuation_lt (u : ValuationSubring (HE.Cl K)) (V : ValuationSubring (Lr K))
    (hV : TowerReductionStatements.GaussL (K := K) u (RatFunc.X : Lr K) V) (c : HE.Cl K) (hc : u.valuation c < 1) :
    V.valuation (algebraMap (HE.Cl K) (Lr K) c) < 1 := by
  by_cases h0 : c = 0
  · rw [h0, map_zero, map_zero]; exact zero_lt_one
  rcases lt_or_eq_of_le ((gaussRing_valuation_constant u V hV c).2 hc.le) with h | h
  · exact h
  · exfalso
    have h2 : V.valuation (algebraMap (HE.Cl K) (Lr K) c⁻¹) ≤ 1 := by rw [map_inv₀, map_inv₀, h, inv_one]
    have h3 := (gaussRing_valuation_constant u V hV _).1 h2
    rw [map_inv₀] at h3
    have hpos : 0 < u.valuation c := (Valuation.pos_iff _).2 h0
    exact absurd ((inv_le_one₀ hpos).1 h3) (not_le.2 hc)

theorem eq_num_div_denom_polynomialToRatFunc (x : Lr K) :
    x = PolynomialToRatFunc x.num / PolynomialToRatFunc x.denom := by
  rw [← algebraMap_eq_polynomialToRatFunc, ← algebraMap_eq_polynomialToRatFunc, RatFunc.num_div_denom]

theorem gaussRing_unique (u : ValuationSubring (HE.Cl K)) (V V' : ValuationSubring (Lr K))
    (hV : TowerReductionStatements.GaussL (K := K) u (RatFunc.X : Lr K) V) (hV' : TowerReductionStatements.GaussL (K := K) u (RatFunc.X : Lr K) V') :
    V = V' := by
  ext x
  by_cases hx : x = 0
  · subst hx; simp
  have hnum : x.num ≠ 0 := fun h => hx (by rw [← RatFunc.num_div_denom x, h]; simp)
  have hden : x.denom ≠ 0 := x.denom_ne_zero
  obtain ⟨i0, hc0, hm0⟩ := exists_coeff_max_valuation₂ u _ hnum
  obtain ⟨j0, hd0, hn0⟩ := exists_coeff_max_valuation₂ u _ hden
  have key : ∀ W : ValuationSubring (Lr K), TowerReductionStatements.GaussL (K := K) u (RatFunc.X : Lr K) W →
      (x ∈ W ↔ u.valuation (x.num.coeff i0 / x.denom.coeff j0) ≤ 1) := by
    intro W hW
    rw [← W.valuation_le_one_iff]
    conv_lhs => rw [eq_num_div_denom_polynomialToRatFunc x]
    rw [map_div₀, gaussRing_valuation u W hW _ i0 hc0 hm0, gaussRing_valuation u W hW _ j0 hd0 hn0,
      ← map_div₀, ← map_div₀, gaussRing_valuation_constant u W hW]
  rw [key V hV, key V' hV']

theorem coeffAction_polynomialToRatFunc (g : HE.GK K) (P : Polynomial (HE.Cl K)) :
    coefficientGaloisAction g (PolynomialToRatFunc P) = PolynomialToRatFunc (P.map (g : HE.Cl K →+* HE.Cl K)) := by
  have h := Polynomial.hom_eval₂ P (algebraMap (HE.Cl K) (Lr K)) (coefficientGaloisAction g).toRingHom RatFunc.X
  have hc : (coefficientGaloisAction g).toRingHom.comp (algebraMap (HE.Cl K) (Lr K)) =
      (algebraMap (HE.Cl K) (Lr K)).comp (g : HE.Cl K →+* HE.Cl K) := by
    exact RingHom.ext fun c => tT_C _ c
  change (coefficientGaloisAction g).toRingHom (PolynomialToRatFunc P) = _
  rw [PolynomialToRatFunc, h, hc, show (coefficientGaloisAction g).toRingHom RatFunc.X = RatFunc.X from tT_X _, ← Polynomial.eval₂_map]

end AffineCurveCorrespondences
end G
end PadicSections
