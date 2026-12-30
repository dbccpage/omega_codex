import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.GlobalIntegral

open NumberField IsDedekindDomain RamanujanSelberg Complex MeasureTheory Matrix
open scoped Classical ENNReal Matrix.Norms.Operator
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.GammaMultiplicativity

namespace GeneralLinearForms.Proofs₂.FunctionalEquationUnfolding

theorem main : ReductionTheory.ReductionTheoryDef3 → AdelicAnalysis.St_cmp → AdelicAnalysis.AllIdeleLogNormProperties → ReductionTheory.St_mat → EisensteinSums.MirabolicCoefficientProperties → EisensteinSums.UnipotentCosetSumConverges → EisensteinSums.MirabolicFourierWhittakerExpansion → GlobalIntegralUnfolding → GlobalIntegralUnfoldingFarRight := by
  intro _ _ _ hmat hcoC hsumS hexpS hztw k _ _ _ m c Φ Ξ χ r u₁ hc hGd hMG hInv hχ
  have M1 := hmat (Ad k) (m + 1)
  have M0 := hmat (Ad k) m
  have hNE : IsUnipotentEquivariant₃ c (wH c Φ) := by
    intro y g hy
    unfold wH
    rw [map_mul, (hcoC k (m + 1) c Φ (m + 1) hGd.cont hGd.inv 0 (Nat.zero_le _)).2.2.1 _ _ ((M1.up m m.le_succ y).2.2.1 1 ((M0.z0 y).2.2.1.mp hy)),
      (M1.up m m.le_succ y).2.2.2.1 0]
  obtain ⟨σ₀, hσ⟩ := hztw k m c (wH c Φ) r hGd.gg hNE
  have hdet : Continuous fun h : G k m => GeneralLinearGroup.det h := by
    exact Continuous.units_map (Matrix.detMonoidHom (n := Fin m) (R := Ad k)) (continuous_id.matrix_det)
  have hMG' : HasModerateGrowthOfOrder r (tw Ξ χ) := by
    obtain ⟨h1, C, h2⟩ := hMG
    refine ⟨h1.mul (hχ.cont.comp hdet), C, fun g => ?_⟩
    unfold GammaMultiplicativity.tw
    rw [norm_mul, hχ.abs, mul_one]; exact h2 g
  have hInv' : IsInvariantRationalUnipotentFromRow m (tw Ξ χ) := by
    intro γ g hγ
    unfold GammaMultiplicativity.tw
    rw [hInv γ g hγ, map_mul, map_mul]
    have : χ (GeneralLinearGroup.det (rat γ : G k m)) = 1 := by
      have e : GeneralLinearGroup.det (rat γ : G k m) = Units.map (algebraMap k (Ad k)).toMonoidHom (GeneralLinearGroup.det γ) := by
        ext
        simp [rat, GeneralLinearGroup.map, RingHom.map_det, RingHom.mapMatrix_apply]
      rw [e, hχ.triv]
    rw [this, one_mul]
  have hexp : ∀ h : G k m, Φ (up m.le_succ h) = sumOverUnipotentCosets (wH c Φ) h := by
    intro h
    have := hexpS k m c {g | IsUnipotentFromRow m (gv u₁ g)} Φ hc
      (fun y g hy hg => by
        show IsUnipotentFromRow m (gv u₁ (y * g))
        rw [map_mul]
        exact ((hmat _ (m + 1)).qs m).2.1 _ _ (((M1.map _ (pv u₁)).2.2.2 y).2.2.1 m hy) hg)
      hGd.cont (fun γ g _ => hGd.inv γ g (((hmat k (m + 1)).z0 γ).2.2.2.2.1)) hGd.z (up m.le_succ h)
      (by
        show IsUnipotentFromRow m (gv u₁ (up m.le_succ h))
        have e : gv u₁ (up m.le_succ h) = up m.le_succ (gv u₁ h) := (M1.map _ (pv u₁)).2.1 m m.le_succ h
        rw [e]
        exact (((hmat _ (m + 1)).up m m.le_succ _).2.1 m le_rfl).mpr (((hmat _ m).z0 _).2.2.2.2.1))
      (by
        have := hsumS k m c (wH c Φ) hGd.gg hNE h
        simpa [wH, map_mul] using this)
    rw [this]
    unfold sumOverUnipotentCosets wH
    simp [map_mul]
  refine ⟨σ₀ + 1 / 2, fun s hs => ?_⟩
  have hs' : σ₀ ≤ (s - 1 / 2).re := by
    simp only [sub_re, one_div, inv_re, re_ofNat, normSq_ofNat]
    norm_num at hs ⊢
    linarith
  obtain ⟨i1, e1⟩ := hσ (s - 1 / 2) hs' (tw Ξ χ) hMG' hInv'
  simp only [hexp]
  exact ⟨i1, e1⟩

end GeneralLinearForms.Proofs₂.FunctionalEquationUnfolding
