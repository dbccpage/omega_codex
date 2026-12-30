import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ResiduePairingSpecialization.IntegralPairing
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.LogarithmicDerivativePower

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section L

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem valuation_deriv_div_deriv_uniformizer_le_one (hDe : DerivationStatementTwo) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (x : C.CurvePlace₂) (e : C.F) (he : e ∈ x.1) :
    x.1.valuation (Δ.dr e / Δ.dr (un C x)) ≤ 1 := by
  have ht := isUnif_chosen_uniformizer hC.1 x
  have hcf := laurentExpansion_Cf_holds p K k Ω hp hU C hC x (un C x) ht
  have h3 := (hDe p K k Ω hp hU C hC Δ).2.2.1
  have he' : x.1.valuation e ≤ x.1.valuation (un C x) ^ (-(0 : ℤ)) := by
    rw [neg_zero, zpow_zero]; exact (ValuationSubring.valuation_le_one_iff _ _).2 he
  have hz : ∀ j : ℤ, 0 < j → C.cf x (un C x) j e = 0 := (hcf.2.2.1 e 0).1 he'
  have hq : x.1.valuation (Δ.dr e / Δ.dr (un C x)) ≤ x.1.valuation (un C x) ^ (-(0 : ℤ)) := by
    refine (hcf.2.2.1 _ 0).2 (fun j hj => ?_)
    obtain ⟨i, rfl⟩ : ∃ i : ℤ, j = i + 1 := ⟨j - 1, by ring⟩
    rw [h3 x (un C x) i e ht]
    rcases (show i = 0 ∨ 0 < i by omega) with h | h
    · subst h; simp
    · rw [hz i h, mul_zero]
  rwa [neg_zero, zpow_zero] at hq

theorem residue_mul_dlog_unit_eq_zero (hDe : DerivationStatementTwo) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (x : C.CurvePlace₂) (w e : C.F) (hw : w ∈ x.1) (he : e ∈ x.1) (he' : e⁻¹ ∈ x.1) :
    Δ.rs x (w * Δ.dl e) = 0 := by
  apply residue_eq_zero_of_regular hp hU hC Δ x
  have h : w * Δ.dl e / Δ.dr (un C x) = w * e⁻¹ * (Δ.dr e / Δ.dr (un C x)) := by
    unfold CoordinateDerivation₂.dl; ring
  rw [h, map_mul, map_mul]
  exact mul_le_one' (mul_le_one' ((ValuationSubring.valuation_le_one_iff _ _).2 hw)
    ((ValuationSubring.valuation_le_one_iff _ _).2 he')) (valuation_deriv_div_deriv_uniformizer_le_one hDe hp hU hC Δ x e he)

theorem dlog_pow_char_eq_zero (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (a : C.F) :
    Δ.dl (a ^ p) = 0 := by
  have : CharP K p := hU.1
  have : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have : CharP C.F p := charP_of_injective_algebraMap (algebraMap Ω C.F).injective p
  unfold CoordinateDerivation₂.dl
  rw [Derivation.leibniz_pow, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul, zero_div]

theorem residue_mul_dlog_eq_zero_of_order_pDivisible (hDe : DerivationStatementTwo) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (x : C.CurvePlace₂) (w g : C.F) (hw : w ∈ x.1) (hg : g ≠ 0) (m : ℤ)
    (hv : x.1.valuation g = x.1.valuation (un C x) ^ ((p : ℤ) * m)) :
    Δ.rs x (w * Δ.dl g) = 0 := by
  have ht := isUnif_chosen_uniformizer hC.1 x
  have hτ0 : un C x ≠ 0 := uniformizer_ne_zero₄ ht
  have hvτ := B.Voc_unif_ne_zero x ht
  set a := un C x ^ m with ha
  have ha0 : a ≠ 0 := zpow_ne_zero _ hτ0
  set e := g * (a ^ p)⁻¹ with he
  have hap : a ^ p ≠ 0 := pow_ne_zero _ ha0
  have he0 : e ≠ 0 := mul_ne_zero hg (inv_ne_zero hap)
  have hve : x.1.valuation e = 1 := by
    rw [he, map_mul, map_inv₀, map_pow, ha, map_zpow₀, hv, ← zpow_natCast, ← zpow_mul,
      mul_comm m, mul_inv_cancel₀ (zpow_ne_zero _ hvτ)]
  have hge : g = e * a ^ p := by rw [he]; field_simp
  rw [hge, coordinateLogDeriv_mul Δ he0 hap, dlog_pow_char_eq_zero hp hU Δ a, add_zero]
  refine residue_mul_dlog_unit_eq_zero hDe hp hU hC Δ x w e hw ?_ ?_
  · exact (ValuationSubring.valuation_le_one_iff _ _).1 hve.le
  · exact (ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hve, inv_one])

end L

end PadicSections.G.Mv
