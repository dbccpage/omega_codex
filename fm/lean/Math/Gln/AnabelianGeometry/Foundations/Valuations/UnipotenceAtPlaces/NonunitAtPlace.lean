import Gln.AnabelianGeometry.Foundations.Valuations.UnipotenceAtPlaces.ResidueOne

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace NonunitAtPlace

open FrobeniusLevelData Polynomial NilpotenceDefinitions FrobeniusIteratesInSpan LocalizedSubring ThetaIterateSubring ReductionKernel ReductionOfUnits ReductionResidueOne

variable {X : FrobeniusLevelData} {La : Finset X.A} {S : X.A}

theorem valuation_reduction_lt_one_iff_cusp (hC : IsIntegralLiftChoice X La S) : ∀ v : ValuationSubring X.K, v ≠ ⊤ → X.red X.Dt.y ∈ v →
    (v.valuation (X.red S) < 1 ↔ X.Cusp v) := by
  obtain ⟨-, -, -, -, -, h, -⟩ := hC; exact h

theorem red_ne_zero_of_ch (hC : IsIntegralLiftChoice X La S) : X.red S ≠ 0 := by
  obtain ⟨-, -, -, -, h, -⟩ := hC; exact h

theorem F4 (hX : X.IsFrobeniusLevelData) : ∀ v : ValuationSubring X.K, v ≠ ⊤ → X.red X.Dt.y ∈ v →
    v.valuation (X.red ((X.D0.map (algebraMap X.Wk X.A)).eval X.Dt.y)) < 1 →
    Nat.card (IsLocalRing.ResidueField v) = X.q := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hX; exact h

theorem inv_not_nonunit (V : ValuationSubring X.K) {x : X.K} (hx : x ≠ 0) (hxi : x⁻¹ ∈ V) :
    x ∉ V.nonunits := by
  rw [ValuationSubring.mem_nonunits_iff_or]; push Not; exact ⟨hx, hxi⟩

theorem no_place (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) (u u' : List (Fin X.t → ℕ)) (hp : u.Perm u')
    (i : ℕ) (V : ValuationSubring X.K) (hy : X.red X.Dt.y ∈ V) (hs : X.red S ∈ V)
    (hsi : (X.red S)⁻¹ ∈ V) (hd : X.red (X.EvalAtCoordinate X.D0) ∈ V.nonunits)
    (hf : X.red (S ^ i * ((∏ j, X.H j ^ PsiSemilinearData.xw X.q u j) * (∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j)) -
      S ^ i) ∈ V)
    (hfi : (X.red (S ^ i * ((∏ j, X.H j ^ PsiSemilinearData.xw X.q u j) * (∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j)) -
      S ^ i))⁻¹ ∈ V)
    (hf0 : X.red (S ^ i * ((∏ j, X.H j ^ PsiSemilinearData.xw X.q u j) * (∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j)) -
      S ^ i) ≠ 0) : False := by
  have hd0 := d_ne hX
  have hdi : (X.red (X.EvalAtCoordinate X.D0))⁻¹ ∉ V := by
    rw [ValuationSubring.mem_nonunits_iff_or] at hd
    exact hd.resolve_left hd0
  have hVt : V ≠ ⊤ := by rintro rfl; exact hdi (ValuationSubring.mem_top _)
  have hyD : V.valuation X.yD < 1 := by
    rw [← ValuationSubring.mem_nonunits_iff, ValuationSubring.mem_nonunits_iff_or]
    right
    intro h
    apply hdi
    have hyu : X.red X.Dt.y ≠ 0 := by
      intro h0
      obtain ⟨w, hw⟩ := (PsiIterateDenominator.y_unit hX).exists_right_inv
      have := congrArg X.red hw
      rw [map_mul, h0, zero_mul, map_one] at this
      exact zero_ne_one this
    have e : (X.red (X.EvalAtCoordinate X.D0))⁻¹ = X.red X.Dt.y * X.yD⁻¹ := by
      unfold FrobeniusLevelData.yD
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hyu, one_mul]; rfl
    rw [e]; exact mul_mem hy h
  have hnc : ¬ X.Cusp V := by
    rw [← valuation_reduction_lt_one_iff_cusp hC V hVt hy, ← ValuationSubring.mem_nonunits_iff]
    exact inv_not_nonunit V (red_ne_zero_of_ch hC) hsi
  have hhb : ∀ j, X.hb j ∈ V ∧ (X.hb j)⁻¹ ∈ V := by
    intro j
    by_contra hj
    apply hnc
    refine ⟨hVt, hy, hyD, j, ?_⟩
    by_cases h1 : X.hb j ∈ V
    · right; intro h2; exact hj ⟨h1, h2⟩
    · left; exact h1
  have hcard := F4 hX V hVt hy (by
    exact (ValuationSubring.mem_nonunits_iff V).1 hd)
  obtain ⟨z, hz, hz1⟩ := res_one V hhb hcard u u' hp
  let sV : V := ⟨X.red S, hs⟩
  have hmem : sV ^ i * (z - 1) ∈ IsLocalRing.maximalIdeal V := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_mul, map_sub, hz1, map_one, sub_self, mul_zero]
  rw [ValuationSubring.valuation_lt_one_iff] at hmem
  have hcoe : ((sV ^ i * (z - 1) : V) : X.K) =
      X.red (S ^ i * ((∏ j, X.H j ^ PsiSemilinearData.xw X.q u j) * (∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j)) - S ^ i) := by
    rw [map_sub, map_mul, map_pow]
    push_cast
    rw [hz]; ring
  rw [hcoe, ← ValuationSubring.mem_nonunits_iff] at hmem
  exact inv_not_nonunit V hf0 hfi hmem

end NonunitAtPlace
end Hzk
end G
end PadicSections
