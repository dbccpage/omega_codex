import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.OrthogonalAdeles
import Gln.AnabelianGeometry.Foundations.Curves.ResidueTheorem.LogarithmicResidue

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section L

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
  [Algebra K Ω] [IsScalarTower K k Ω]

theorem dlog_inv₂ {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (a : C.F) (ha : a ≠ 0) :
    Δ.dl a⁻¹ = -Δ.dl a := by
  have h := coordinateLogDeriv_mul Δ ha (inv_ne_zero ha)
  rw [mul_inv_cancel₀ ha] at h
  have h1 : Δ.dl (1 : C.F) = 0 := by unfold CoordinateDerivation₂.dl; rw [Derivation.map_one_eq_zero, zero_div]
  rw [h1] at h
  linear_combination -h

theorem dlog_zpow₂ {C : Cv K Ω} (Δ : CoordinateDerivation₂ C) (a : C.F) (ha : a ≠ 0) (n : ℤ) :
    Δ.dl (a ^ n) = (n : C.F) * Δ.dl a := by
  induction n using Int.induction_on with
  | zero => simp [CoordinateDerivation₂.dl]
  | succ i ih =>
    rw [zpow_add_one₀ ha, coordinateLogDeriv_mul Δ (zpow_ne_zero _ ha) ha, ih]; push_cast; ring
  | pred i ih =>
    rw [zpow_sub_one₀ ha, coordinateLogDeriv_mul Δ (zpow_ne_zero _ ha) (inv_ne_zero ha), ih,
      dlog_inv₂ Δ a ha]; push_cast; ring

theorem residue_regular_mul_dlog (hDe : DerivationStatementTwo) (hCa : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω}
    (hC : C.IsCurveModel) (Δ : CoordinateDerivation₂ C) (V : C.CurvePlace₂) (a : C.F) (ha : a ∈ V.1) (f : C.F) (hf : f ≠ 0)
    (Dd : C.Dv) (hDf : B.IsDivOf Ω C.F f Dd) :
    Δ.rs V (a * Δ.dl f) = (Dd V : Ω) * C.vl V a := by
  have hΩ : IsAlgClosed Ω := hU.2.2.1
  have ht := isUnif_chosen_uniformizer hC.1 V
  set τ := un C V with hτ
  have hτ0 : τ ≠ 0 := uniformizer_ne_zero₄ ht
  have hvτ := B.Voc_unif_ne_zero V ht
  set c := C.vl V a
  set b := a - algebraMap Ω C.F c with hb
  have hbv : V.1.valuation b < 1 := PlaceValueLinearity.valuation_sub_value_lt_one₄ C hC.1 V a ha
  have hbV : b ∈ V.1 := (ValuationSubring.valuation_le_one_iff _ _).1 hbv.le
  set n := Dd V
  set e := f * τ ^ (-n) with he
  have he0 : e ≠ 0 := mul_ne_zero hf (zpow_ne_zero _ hτ0)
  have hve : V.1.valuation e = 1 := by
    rw [he, map_mul, map_zpow₀, hDf V τ ht, ← zpow_add₀ hvτ, add_neg_cancel, zpow_zero]
  have hfe : f = e * τ ^ n := by
    rw [he, mul_assoc, ← zpow_add₀ hτ0, neg_add_cancel, zpow_zero, mul_one]
  have hdl : Δ.dl f = Δ.dl e + (n : C.F) * Δ.dl τ := by
    rw [hfe, coordinateLogDeriv_mul Δ he0 (zpow_ne_zero _ hτ0), dlog_zpow₂ Δ τ hτ0 n]
  have ha' : a = algebraMap Ω C.F c + b := by rw [hb]; ring
  have hb1 : Δ.rs V (b * Δ.dl e) = 0 :=
    residue_mul_dlog_unit_eq_zero hDe hp hU hC Δ V b e hbV
      ((ValuationSubring.valuation_le_one_iff _ _).1 hve.le)
      ((ValuationSubring.valuation_le_one_iff _ _).1 (by rw [map_inv₀, hve, inv_one]))
  have hb2 : Δ.rs V (b * Δ.dl τ) = 0 := by
    apply residue_eq_zero_of_regular hp hU hC Δ V
    have hd := derivation_uniformizer_ne_zero₂ Δ ht
    have : b * Δ.dl τ / Δ.dr τ = b / τ := by unfold CoordinateDerivation₂.dl; field_simp
    rw [← hτ, this, map_div₀]
    exact div_le_one_of_le₀ (ht.2 b hbv) zero_le
  have hrs : Δ.rs V (b * Δ.dl f) = 0 := by
    rw [hdl, mul_add, residue_add₂ hp hU hC Δ, hb1, zero_add,
      show b * ((n : C.F) * Δ.dl τ) = (n : Ω) • (b * Δ.dl τ) by
        rw [Algebra.smul_def, map_intCast]; ring]
    have := residue_smul_add hp hU hC Δ V (n : Ω) (b * Δ.dl τ) 0
    rw [add_zero, hb2, residue_zero₂ hp hU hC Δ, add_zero, mul_zero] at this
    exact this
  have hc : Δ.rs V (algebraMap Ω C.F c * Δ.dl f) = c * (n : Ω) := by
    have := residue_smul_add hp hU hC Δ V c (Δ.dl f) 0
    rw [add_zero, residue_zero₂ hp hU hC Δ, add_zero] at this
    rw [← Algebra.smul_def, this, residue_dlog_eq_order hp hU hC Δ hCa V τ f ht hf n (hDf V τ ht)]
  rw [ha', add_mul, residue_add₂ hp hU hC Δ, hc, hrs, add_zero, mul_comm]

theorem value_mem_k0_of_regular (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) (V : C.CurvePlace₂)
    (hV : C.IsRationalPointOver (k0 K k Ω) V) (f : C.F) (hf : f ∈ C.FunctionSubfieldOver (k0 K k Ω)) (hfV : f ∈ V.1) :
    C.vl V f ∈ k0 K k Ω := by
  obtain ⟨t, htL, ht⟩ := hV.1
  rw [(laurentExpansion_Cf_holds p K k Ω hp hU C hC V t ht).2.2.2 f hfV]
  exact (Jp_of_Cf laurentExpansion_Cf_holds p K k Ω hp hU C hC (k0 K k Ω) 0 (fun V hV => by simp at hV)).2.1 V t f 0
    hV htL ht hf

end L

end PadicSections.G.Mv
