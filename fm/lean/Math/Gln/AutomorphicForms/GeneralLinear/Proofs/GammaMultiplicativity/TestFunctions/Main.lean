import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.PreparedPair

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.TestFunctionsMain

theorem main : LocalWhittakerFactorHasLevel → ExistsPreparedPair → IntegralOnUnipotentCompactDomain → ExistsPreparedData := by
  intro hfkl hprF hprZ k _ _ _ v m c S a b ϖ Φ Ξ w w' κ κ' t₀ hm hv hUn hϖ hAA hAA' hFk hFk' ht0 hSw hSw'
  obtain ⟨r, Φ₁, κ₁, F₀, ε', M', hPrp, hMGX, hFk₁, hF₀, hε, hε2, hMd, hc, hi, hs, hp, hl⟩ := hprF k v m c S a b Φ Ξ w w' κ κ' hm hv hUn hAA hAA' hFk hFk'
  obtain ⟨z1, z2⟩ := hprZ k m (S.erase v) (fun h => κ₁ (up m.le_succ h) * κ' h) F₀ ε' M' hc hi hF₀ hε hε2 hMd hs hp hl
  have hone : w 1 * κ 1 ≠ 0 := by
    have := hFk.1 1
    rw [map_one] at this
    rw [← this]; exact hAA.one
  have hone' : w' 1 * κ' 1 ≠ 0 := by
    have := hFk'.1 1
    rw [map_one] at this
    rw [← this]; exact hAA'.one
  have hκ : κ ≠ 0 := fun h => right_ne_zero_of_mul hone (by rw [h]; rfl)
  have hκ' : κ' ≠ 0 := fun h => right_ne_zero_of_mul hone' (by rw [h]; rfl)
  obtain ⟨M, -, hLev⟩ := hAA.lev
  obtain ⟨r₁, hMG⟩ := hAA.mg
  obtain ⟨M₂, -, hLev'⟩ := hAA'.lev
  exact ⟨r, Φ₁, κ₁, {
    hm := hm
    hv := hv
    hc := hUn
    hϖ := hϖ
    isPreparedVector := hPrp
    mgX := hMGX
    invX := hAA'.inv
    satX := hAA'.sat
    fk := hFk₁
    fk' := hFk'
    w1 := ⟨left_ne_zero_of_mul hone, left_ne_zero_of_mul hone'⟩
    t0 := ht0
    wh := ⟨(hfkl k v (m + 1) c Φ w κ M hMG.1 hAA.inv hLev hFk hκ).1, hSw, (hfkl k v m (-c) Ξ w' κ' M₂ hMGX.1 hAA'.inv hLev' hFk' hκ').1, hSw'⟩
    zr := ⟨z1, z2⟩ }⟩

end GeneralLinearForms.Proofs₂.TestFunctionsMain
