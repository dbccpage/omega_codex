import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.SecondSliceRegular
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.Statements

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductPart04

open ThetaProductFreezeSecond

theorem prime_not_dvd_of_mem_singleton_one {p : ℕ} (hp : p.Prime) : ∀ n ∈ ({1} : Finset ℤ), ¬ (p : ℤ) ∣ n := by
  intro n hn hd
  rw [Finset.mem_singleton] at hn
  subst hn
  exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) hd)

theorem p10 (hS0a : S0a) (hS0b : S0b) : Statements₆.ThetaProductTenthClause := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h h' T T' hT hT' L A f hL hA hf
  obtain ⟨-, c2, c3, -⟩ := c0_of p K k Ω hp hU
  have hk0 : k0 K k Ω ≤ L := (c2 L hL).1
  have hA1 : T.IsFixedOverSubfield L A.1 := ThetaProductFixedPoints.fx_fst_of_fx_prod T T' L A hA
  have hA2 : T'.IsFixedOverSubfield L A.2 := ThetaProductFixedPoints.fx_snd_of_fx_prod T T' L A hA
  have step2 : ∀ X2 : T'.M, ∃ c : Ω, ∀ X1, f ((X1, X2) : T.M × T'.M) = c * T.ϑ (X1 + A.1) := by
    intro X2
    obtain ⟨L2, hL2, hfx2⟩ := hT'.o5h X2
    obtain ⟨L', hL', hle, -⟩ := c3 L L2 hL.2 hL2.2
    have hLL : L ≤ L' := le_sup_left.trans hle
    have hX2 : T'.IsFixedOverSubfield L' X2 := isRationalPoint_of_le T' (le_sup_right.trans hle) hfx2
    have hu : (fun X1 => f ((X1, X2) : T.M × T'.M)) ∈ T.LevelOneThetaSections L' A.1 := by
      refine ThetaProductLocalRegularity.mem_degreeOneSections_of_regular hS0a hS0b hp hU T hT L L' hL hL' hLL _ A.1 hA1 ?_
      intro B1 E1 hB1 hE1 hE1s
      obtain ⟨Z2, hZ2, hexistsCoeffNeZero⟩ := hT'.o11 {X2} {1} (prime_not_dvd_of_mem_singleton_one hp)
      simp only [Finset.mem_singleton, forall_eq, one_smul] at hexistsCoeffNeZero
      have hZ2L : T'.IsFixedOverSubfield L Z2 := isRationalPoint_of_le T' hk0 hZ2
      let B' : (ThetaVarietyData.prod T T').M := ((B1, Z2) : T.M × T'.M)
      have hB' : (ThetaVarietyData.prod T T').IsFixedOverSubfield L B' := ThetaProductFixedPoints.isRationalPoint_prod_mk T T' L _ _ hB1 hZ2L
      have hG := hf B' hB'
      have r := ThetaProductFreezeSecond.regular_slice_div_thetaProd hS0a hp hU T T' hT hT' L L' hL hL' hLL 2 le_rfl (A + B')
        (isRationalPoint_add_of_both _ hA hB') _ hG X2 hX2 E1 hE1 hE1s
      have hc'L : T'.ϑ (X2 + Z2) ∈ L' :=
        (hT'.o6a L' hL' _ (isRationalPoint_add_of_both T' hX2 (isRationalPoint_of_le T' hLL hZ2L))).1
      have r2 := RegularFunctionClosure.regular_mul₂ T L' (RegularFunctionClosure.regular_const₂ T L' (T.ThetaTranslateProduct E1) (T'.ϑ (X2 + Z2))⁻¹
        (IntermediateField.inv_mem _ hc'L)) r
      have e : (fun X => f ((X, X2) : T.M × T'.M) * T.ϑ (X + B1) / T.ThetaTranslateProduct E1 X) =
          fun X => (T'.ϑ (X2 + Z2))⁻¹ * (f ((X, X2) : T.M × T'.M) *
            (ThetaVarietyData.prod T T').ϑ ((show (ThetaVarietyData.prod T T').M from ((X, X2) : T.M × T'.M)) + B') / T.ThetaTranslateProduct E1 X) := by
        funext X
        show _ = _ * (f ((X, X2) : T.M × T'.M) * (T.ϑ (X + B1) * T'.ϑ (X2 + Z2)) / T.ThetaTranslateProduct E1 X)
        field_simp
      rw [e]
      exact r2
    obtain ⟨c, -, hc⟩ := hT.o10 L' A.1 _ hL' (isRationalPoint_of_le T hLL hA1) hu
    exact ⟨c, hc⟩
  obtain ⟨Z1, hZ1, hyp355⟩ := hT.o11 {A.1} {1} (prime_not_dvd_of_mem_singleton_one hp)
  simp only [Finset.mem_singleton, forall_eq, one_smul] at hyp355
  have hZ1L : T.IsFixedOverSubfield L Z1 := isRationalPoint_of_le T hk0 hZ1
  have hv : (fun X2 => f ((Z1, X2) : T.M × T'.M)) ∈ T'.LevelOneThetaSections L A.2 := by
    refine ThetaProductLocalRegularity.mem_degreeOneSections_of_regular hS0a hS0b hp hU T' hT' L L hL hL le_rfl _ A.2 hA2 ?_
    intro B2 E2 hB2 hE2 hE2s
    obtain ⟨W1, hW1, hyp328⟩ := hT.o11 {Z1} {1} (prime_not_dvd_of_mem_singleton_one hp)
    simp only [Finset.mem_singleton, forall_eq, one_smul] at hyp328
    have hW1L : T.IsFixedOverSubfield L W1 := isRationalPoint_of_le T hk0 hW1
    let B' : (ThetaVarietyData.prod T T').M := ((W1, B2) : T.M × T'.M)
    have hB' : (ThetaVarietyData.prod T T').IsFixedOverSubfield L B' := ThetaProductFixedPoints.isRationalPoint_prod_mk T T' L _ _ hW1L hB2
    have hG := hf B' hB'
    have r := ThetaProductFreezeFirst.regular_quotient_of_fix_fst hS0a hp hU T T' hT hT' L L hL hL le_rfl 2 le_rfl (A + B')
      (isRationalPoint_add_of_both _ hA hB') _ hG Z1 hZ1L E2 hE2 hE2s
    have hc'L : T.ϑ (Z1 + W1) ∈ L := (hT.o6a L hL _ (isRationalPoint_add_of_both T hZ1L hW1L)).1
    have r2 := RegularFunctionClosure.regular_mul₂ T' L (RegularFunctionClosure.regular_const₂ T' L (T'.ThetaTranslateProduct E2) (T.ϑ (Z1 + W1))⁻¹
      (IntermediateField.inv_mem _ hc'L)) r
    have e : (fun X => f ((Z1, X) : T.M × T'.M) * T'.ϑ (X + B2) / T'.ThetaTranslateProduct E2 X) =
        fun X => (T.ϑ (Z1 + W1))⁻¹ * (f ((Z1, X) : T.M × T'.M) *
          (ThetaVarietyData.prod T T').ϑ ((show (ThetaVarietyData.prod T T').M from ((Z1, X) : T.M × T'.M)) + B') / T'.ThetaTranslateProduct E2 X) := by
      funext X
      show _ = _ * (f ((Z1, X) : T.M × T'.M) * (T.ϑ (Z1 + W1) * T'.ϑ (X + B2)) / T'.ThetaTranslateProduct E2 X)
      field_simp
    rw [e]
    exact r2
  obtain ⟨b, hb, hb'⟩ := hT'.o10 L A.2 _ hL hA2 hv
  have ht : T.ϑ (Z1 + A.1) ≠ 0 := by rw [add_comm]; exact hyp355
  have htL : T.ϑ (Z1 + A.1) ∈ L := (hT.o6a L hL _ (isRationalPoint_add_of_both T hZ1L hA1)).1
  refine ⟨b / T.ϑ (Z1 + A.1), IntermediateField.div_mem _ hb htL, fun X => ?_⟩
  obtain ⟨c, hc⟩ := step2 X.2
  have e1 := hc X.1
  have e2 := hc Z1
  have e3 := hb' X.2
  show f ((X.1, X.2) : T.M × T'.M) = _ * (T.ϑ (X.1 + A.1) * T'.ϑ (X.2 + A.2))
  rw [e1, div_mul_eq_mul_div, eq_div_iff ht]
  linear_combination (T.ϑ (X.1 + A.1)) * (e2.symm.trans e3)

end ThetaProductPart04

end PadicSections.G.ThetaVarieties
