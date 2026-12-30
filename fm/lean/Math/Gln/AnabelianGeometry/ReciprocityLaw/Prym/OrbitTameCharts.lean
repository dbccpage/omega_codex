import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part24.LemmasFour.Part02
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.CurvesPositiveCharacteristic.SecondLemmas.Part01

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Tame
open ProPGrothendieck.CurveTowers.G ProPGrothendieck.MotivicMarkedExtensions.T1

variable {F : Type} [Field F] {U W : ValuationSubring F} {σ : RingAut F} {a b : F}

theorem valuation_mul_lt_one (ha : a ∈ U) (hb : U.valuation b < 1) : U.valuation (a * b) < 1 :=
  (map_mul ..).trans_lt ((mul_le_of_le_one_left' ((U.valuation_le_one_iff a).2 ha)).trans_lt hb)

variable (W σ) in
def fixedMod : Subring F where
  carrier := {a | a ∈ W ∧ W.valuation (σ a - a) < 1}
  zero_mem' := by simp
  one_mem' := by simp
  neg_mem' ha := ⟨neg_mem ha.1, by rw [map_neg, neg_sub_neg, Valuation.map_sub_swap]; exact ha.2⟩
  add_mem' ha hb := ⟨add_mem ha.1 hb.1, by
    rw [map_add, add_sub_add_comm]; exact W.valuation.map_add_lt ha.2 hb.2⟩
  mul_mem' {a b} ha hb := ⟨mul_mem ha.1 hb.1, by
    rw [show σ (a * b) - a * b = (σ a - a + a) * (σ b - b) + b * (σ a - a) by rw [map_mul]; ring]
    exact W.valuation.map_add_lt (valuation_mul_lt_one
      (add_mem (W.mem_of_valuation_le_one _ ha.2.le) ha.1) hb.2) (valuation_mul_lt_one hb.1 ha.2)⟩

theorem mem_fixedMod_of_mul (hb : b ∈ fixedMod W σ) (hunit : W.valuation b = 1)
    (h : b * a ∈ fixedMod W σ) : a ∈ fixedMod W σ := by
  have hb0 : b ≠ 0 := fun e => by simp [e] at hunit
  have hσ : W.valuation (σ b) = 1 := hunit ▸ W.valuation.map_eq_of_sub_lt (hunit ▸ hb.2)
  rw [← inv_mul_cancel_left₀ hb0 a]
  refine mul_mem ⟨W.mem_of_valuation_le_one _ (by simp [hunit]), ?_⟩ h
  rw [map_inv₀, inv_sub_inv (by simpa) hb0, map_div₀, map_mul, hσ, hunit, Valuation.map_sub_swap]
  simpa using hb.2

variable {p : ℕ} [Fact p.Prime] [Algebra (PadicAlgCl p) F] {v : AbsoluteValue F ℝ}
  {D : Derivation (PadicAlgCl p) F F} {L : IntermediateField (PadicAlgCl p) F} {x y : F}

variable (p U x) in
structure OverGauss : Prop where
  const_mem : ∀ c : PadicAlgCl p, algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1
  mem : x ∈ U
  inv_mem : ∀ c : PadicAlgCl p, ‖c‖ ≤ 1 → (x - algebraMap _ F c)⁻¹ ∈ U

theorem OverGauss.comap (h : OverGauss U p x) (hx : σ x = x)
    (hσ : ∀ c : PadicAlgCl p, ∃ c' : PadicAlgCl p,
      σ (algebraMap _ F c) = algebraMap _ F c' ∧ ‖c'‖ = ‖c‖) :
    OverGauss (U.comap (σ : F →+* F)) p x := by
  choose g hg hnorm using hσ
  exact ⟨fun c => by simp [hg, h.const_mem, hnorm], by simp [hx, h.mem], fun c hc => by
    simpa [hx, hg] using h.inv_mem (g c) (hnorm c ▸ hc)⟩

theorem overGauss_or (hU : ∀ c : PadicAlgCl p, algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1) (x : F) :
    OverGauss U p x ∨ ∃ y ∈ U, (y = x ∨ y = x⁻¹) ∧
      ∃ c : unitBallValuationSubring₂ p, U.valuation (y - algebraMap (PadicAlgCl p) F c) < 1 := by
  by_cases hx : x ∈ U
  · refine or_iff_not_imp_right.2 fun h => ⟨hU, hx, fun c hc => not_not.1 fun hinv => ?_⟩
    exact h ⟨x, hx, .inl rfl, ⟨c, hc⟩, (valuation_lt_one_iff_eq_zero_or_inv_notMem U _).2 (.inr hinv)⟩
  · exact .inr ⟨x⁻¹, (U.mem_or_inv_mem x).resolve_left hx, .inr rfl, 0,
      (valuation_lt_one_iff_eq_zero_or_inv_notMem U _).2 (.inr (by simpa))⟩

theorem const_mem_chart {c : PadicAlgCl p} (hc : ‖c‖ ≤ 1) : algebraMap _ F c ∈ integralChartSubring L y :=
  ⟨L.algebraMap_mem c, d3_in (.inr ⟨c, hc, rfl⟩)⟩

theorem map_mem_chart (hy : σ y = y)
    (hσ : ∀ c : PadicAlgCl p, σ (algebraMap _ F c) = algebraMap _ F c) (hL : ∀ a ∈ L, σ a ∈ L)
    (ha : a ∈ integralChartSubring L y) : σ a ∈ integralChartSubring L y := by
  refine ⟨hL a ha.1, d3_val.2 fun W hW => d3_val.1 ha.2 (W.comap (σ : F →+* F)) fun z hz => ?_⟩
  have := hW hz
  obtain rfl | ⟨c, -, rfl⟩ := hz <;> simpa [hy, hσ] using this

theorem map_mem_point_iff (hgood : Gd v D L x) (hx : x ≠ 0) (hy : y = x ∨ y = x⁻¹) (hW : IsSpecialFibrePoint₂ p v W)
    (hyW : y ∈ W) (hv : ∀ a ∈ L, v (σ a) = v a) (h : ∀ a ∈ integralChartSubring L y, W.valuation (σ a - a) < 1)
    (ha : a ∈ L) : σ a ∈ W ↔ a ∈ W := by
  have comp_eq_chart {a} (ha : a ∈ ModelChart L y) : a ∈ fixedMod W σ := ⟨mem_of_mem_modelChart hW hyW ha, h a ha⟩
  have hfixed {a} (ha : a ∈ L) (haW : a ∈ W) : a ∈ fixedMod W σ := by
    obtain ⟨b, hb, hab⟩ := hgood.2.2 W hW a ha haW
    obtain ⟨f, hf, hunit, hfb⟩ := d3_loc hx hgood.1.1.1 hb hyW hy
    rw [← sub_add_cancel a b]
    exact add_mem ⟨hW.2.1 _ hab, W.valuation.map_sub_lt
      (a1_small hW ((hv _ (sub_mem ha (a1_lr hW hb).1)).trans_lt hab)) (a1_small hW hab)⟩
      (mem_fixedMod_of_mul (comp_eq_chart hf) hunit (comp_eq_chart hfb))
  refine ⟨fun hσ => not_not.1 fun haW => ?_, fun haW => ?_⟩
  · have := W.valuation.map_add_lt (hfixed (inv_mem ha) ((W.mem_or_inv_mem a).resolve_left haW)).2
      ((valuation_lt_one_iff_eq_zero_or_inv_notMem W a⁻¹).2 (.inr (by simpa)))
    rw [sub_add_cancel, valuation_lt_one_iff_eq_zero_or_inv_notMem] at this
    exact haW ((by simpa [hσ] using this : a = 0) ▸ zero_mem W)
  · simpa using add_mem (W.mem_of_valuation_le_one _ (hfixed ha haW).2.le) haW

variable (hgood : Gd v D L x) (hC : dsC v D L x)
include hC

theorem abs_coordinate : v x = 1 := by simpa using abv_sub_algebraMap_eq_one hC.hv hC.hc hC.sm.1 0 (by simp)

theorem overGauss_self : OverGauss (abvValuationSubring v hC.hv) p x :=
  ⟨fun c => hC.hc c ▸ .rfl, (abs_coordinate hC).le, fun c hc =>
    show v _ ≤ 1 by rw [map_inv₀, abv_sub_algebraMap_eq_one hC.hv hC.hc hC.sm.1 c hc, inv_one]⟩

theorem exists_residue_generators : ∃ T : Finset F, (∀ a ∈ T, a ∈ L) ∧ ∀ σ : RingAut F, σ x = x →
    (∀ a ∈ T, σ a = a) →
    (∀ c : PadicAlgCl p, ‖c‖ ≤ 1 → v (σ (algebraMap _ F c) - algebraMap _ F c) < 1) →
    ∀ a ∈ L, v a ≤ 1 → v (σ a - a) < 1 := by
  classical
  obtain ⟨n, f, q, hf, hq, hspan⟩ := hC.exists_finite_model_of_chart
  refine ⟨Finset.univ.image f, by simpa using fun j => (hf j).1, fun σ hx hT hσ a ha hle => ?_⟩
  let R := fixedMod (abvValuationSubring v hC.hv) σ
  have hpoly {r} (hr : r ∈ integralPolynomialRing p x) : r ∈ R := by
    refine mem_of_mem_integralPolynomialRing R (fun c hc => ?_) ?_ hr
    · exact ⟨(hC.hc c).trans_le hc, (abvValuationSubring_valuation_lt_one_iff _ _).2 (hσ c hc)⟩
    · exact ⟨(abs_coordinate hC).le, by simp [hx]⟩
  have hdivide {q a} (hq : isNormOneDenominator p v x q) : q * a ∈ R → a ∈ R :=
    mem_fixedMod_of_mul (hpoly (mem_integralPolynomialRing_of_isNormOneDenominator hq)) <|
      ((abvValuationSubring v hC.hv).valuation_le_one ⟨q, (hC.vD hq).le⟩).eq_of_not_lt
        (mt (abvValuationSubring_valuation_lt_one_iff _ _).1 (hC.vD hq).not_lt)
  obtain ⟨q', hq', comp_eq_chart⟩ := hC.den ha hle
  obtain ⟨r, hr, e⟩ := hspan _ comp_eq_chart
  refine (abvValuationSubring_valuation_lt_one_iff hC.hv _).1 (hdivide hq' (hdivide hq (e ▸ sum_mem fun j _ => ?_))).2
  exact mul_mem (hpoly (hr j)) ⟨hC.abs_le_one_of_isIntegral_polynomialRing (hf j).2, by simp [hT (f j) (by simp)]⟩

include hgood

theorem valuation_lt_one_of_chart (hU : ∀ c : PadicAlgCl p, algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1)
    (hy : y = x ∨ y = x⁻¹) (hyU : y ∈ U) (ha : a ∈ integralChartSubring L y) (h : v a < 1) : U.valuation a < 1 := by
  obtain rfl | ha0 := eq_or_ne a 0
  · simp
  obtain ⟨c, hc0, hc, hunit⟩ := hC.nrm' ha.1 ha0
  rw [← smul_inv_smul₀ hc0 a, Algebra.smul_def, mul_comm]
  refine valuation_mul_lt_one (mem_valuationSubring_of_isIntegral_integralPolynomialRing U (fun c => (hU c).2) hyU (hgood.2.1 y hy a ha _ hunit.le).2)
    ((valuation_lt_one_iff_eq_zero_or_inv_notMem U _).2 (.inr ?_))
  rwa [← map_inv₀, hU, norm_inv, not_le, one_lt_inv₀ (norm_pos_iff.2 hc0), ← hc]

theorem OverGauss.mem_iff (hU : OverGauss U p x) (ha : a ∈ L) : a ∈ U ↔ v a ≤ 1 := by
  have hmem {a} (ha : a ∈ L) (hle : v a ≤ 1) : a ∈ U := by
    obtain ⟨q, hq, comp_eq_chart⟩ := hC.den ha hle
    rw [← inv_mul_cancel_left₀ (v.pos_iff.1 (hC.vD hq ▸ one_pos)) a]
    refine mul_mem ?_ (mem_valuationSubring_of_isIntegral_integralPolynomialRing U (fun c => (hU.const_mem c).2) hU.mem comp_eq_chart.2)
    obtain ⟨g, hg, u, hu, hnear, rfl⟩ := hq
    obtain ⟨l, rfl⟩ := exists_monic_eq_prod_X_sub_C_unitBall g hg
    have hunit := U.valuation.map_one_add_of_lt (valuation_lt_one_of_chart hgood hC hU.const_mem
      (.inl rfl) hU.mem (mem_dsB_of_mem_integralPolynomialRing hC.sm.1.1 (sub_mem hu (one_mem _))) hnear)
    rw [add_sub_cancel] at hunit
    rw [mul_inv, aeval_list_prod_X_sub_C, List.prod_inv, List.map_map]
    exact mul_mem (list_prod_mem (List.forall_mem_map.2 fun c _ => hU.inv_mem c c.2))
      (U.mem_of_valuation_le_one _ (by simp [hunit]))
  refine ⟨fun haU => ?_, hmem ha⟩
  obtain rfl | ha0 := eq_or_ne a 0
  · simp
  obtain ⟨c, hc⟩ := hC.nrm ha
  rw [hc, ← hU.const_mem, ← div_mul_cancel₀ (algebraMap _ F c) ha0]
  exact mul_mem (hmem (div_mem (L.algebraMap_mem c) ha)
    (by rw [map_div₀, hC.hc, hc]; exact div_self_le_one _)) haU

theorem exists_point (hU : ∀ c : PadicAlgCl p, algebraMap _ F c ∈ U ↔ ‖c‖ ≤ 1)
    (hy : y = x ∨ y = x⁻¹) (hyU : y ∈ U) :
    ∃ W, IsSpecialFibrePoint₂ p v W ∧ y ∈ W ∧ ∀ a ∈ integralChartSubring L y, U.valuation a < 1 → W.valuation a < 1 := by
  have hx := abs_coordinate hC
  have hy1 : v y = 1 := by obtain rfl | rfl := hy <;> simp [hx]
  have hyL : y ∈ L := by obtain rfl | rfl := hy <;> simp [hC.sm.1.1]
  have hpole : y⁻¹ ∉ regularOnSpecialFibreChart p v y := fun h => by
    obtain ⟨c, hc⟩ := d3_const hC.hv hC.hc h (d3_in (.inl rfl))
    obtain rfl | rfl := hy
    · have hc1 : v (algebraMap _ F c) = 1 := by
        simpa [hx] using hC.hv.add_eq_left_of_lt (b := y⁻¹) (a := algebraMap _ F c - y⁻¹)
          v.map_neg (by simpa [hx, v.map_sub] using hc)
      have := CurvesPositiveChar.u0_x hC.sm.1 c⁻¹
      rw [map_inv₀, ← inv_inv y, inv_sub_inv (v.pos_iff.1 (by simp [hx]))
        (v.pos_iff.1 (hc1 ▸ one_pos))] at this
      exact hc.not_ge (by simpa [hx, hc1, v.map_sub] using this)
    · exact (CurvesPositiveChar.u0_x hC.sm.1 c).not_gt (by simpa using hc)
  let I : AddSubgroup F :=
    { carrier := {z | ∃ b ∈ integralChartSubring L y, U.valuation b < 1 ∧ v (z - b) < 1}
      zero_mem' := ⟨0, by simp⟩
      neg_mem' := fun ⟨b, hb, hU, hv⟩ =>
        ⟨-b, neg_mem hb, by simpa, by rwa [neg_sub_neg, v.map_sub]⟩
      add_mem' := fun ⟨b, hb, hU, hv⟩ ⟨b', hb', hU', hv'⟩ =>
        ⟨b + b', add_mem hb hb', U.valuation.map_add_lt hU hU', by
          rw [add_sub_add_comm]; exact (hC.hv _ _).trans_lt (max_lt hv hv')⟩ }
  by_contra! hnone
  obtain ⟨b, hb, hsmall, hnear⟩ : 1 ∈ I := by
    refine d3_glue hC.hv hC.hc hyL hy1 hpole I ?_ (fun a ha => ⟨0, by simpa⟩) (by simp) ?_
    · rintro r hr z ⟨b, hb, hsmall, hnear⟩
      refine ⟨r * b, mul_mem hr hb,
        valuation_mul_lt_one (mem_valuationSubring_of_isIntegral_integralPolynomialRing U (fun c => (hU c).2) hyU hr.2) hsmall, ?_⟩
      rw [← mul_sub, map_mul]
      exact (mul_le_of_le_one_left (v.nonneg _) (d3_le hC.hv hC.hc hy1.le (mem_regularOnSpecialFibreChart_of_mem_modelChart hr))).trans_lt hnear
    · intro W hW hyW
      obtain ⟨a, ha, hsmall, hunit⟩ := hnone W hW hyW
      exact ⟨a, ha, hunit.antisymm' (W.valuation_le_one ⟨a, mem_of_mem_modelChart hW hyW ha⟩), a, ha, hsmall, by simp⟩
  simpa using U.valuation.map_add_lt hsmall
    (valuation_lt_one_of_chart hgood hC hU hy hyU (sub_mem (one_mem _) hb) hnear)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Prym.Orbit.Tame
