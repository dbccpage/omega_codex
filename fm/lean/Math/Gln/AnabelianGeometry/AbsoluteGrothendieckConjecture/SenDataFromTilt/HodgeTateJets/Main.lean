import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.FibreAndJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.Main

namespace AbsoluteGrothendieck.SenDataFromTilt.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm AbsoluteGrothendieck.SenOperatorRankOne.Arch
  MvPowerSeries Filter Topology Matrix

noncomputable section

theorem jet_condition_of_diff_quotient_zero : jetConditionOfDiffQuotient := by
  intro hyp119 p _ hp3 Cb _ _ _ _ _ _ TD R H0 H U T hGal hHo hHH0 hT hPin
  have hD0 : diffQuotientLimitZero p := hyp119 p hp3 Cb TD
  refine ⟨(multFormalGroupData p hp3).n0, le_rfl, fun n _ χ hχ => ?_⟩
  obtain ⟨_hζ, _hζr, hf⟩ := firstTwoTaylorCoeffs_holds p hp3 n χ hχ
  have hTn : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) :=
    hT _ ((multFormalGroupFunctions p hp3).rho_mem n)
  obtain ⟨he, hob⟩ := torsionPointRelations_holds₂ p hp3 R H0 H U T hD0 hGal hHo hHH0 hT n (hPin n) χ hχ
  set A : Matrix (Fin R) (Fin R) (rankOneBaseCp p).PS :=
    T.map (fun f => taylorExpansionAtChar (rankOneBaseCp p) χ ((multFormalGroupFunctions p hp3).jt n f)) with hA
  have hA0 : A.map constantCoeff = T.map (seriesEvalCp (torsionRootOfUnity p χ n - 1)) := by
    ext i j
    exact (hf _ (hTn i j)).1
  have hA1 : A.map (coeff (Finsupp.single 0 1)) = (((p : ℂ_[p]) ^ n)⁻¹ * torsionRootOfUnity p χ n) •
      T.map (fun f => seriesEvalCp (torsionRootOfUnity p χ n - 1) (pderiv (R := ℂ_[p]) 0 f)) := by
    ext i j
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Matrix.map_apply]
    exact (hf _ (hTn i j)).2
  have h1 : A.map constantCoeff * A.map constantCoeff = A.map constantCoeff := by
    rw [hA0]; exact he
  have h2 : (1 - A.map constantCoeff) * A.map (coeff (Finsupp.single 0 1)) * A.map constantCoeff =
      0 := by
    rw [hA0, hA1, Matrix.mul_smul, Matrix.smul_mul, hob, smul_zero]
  obtain ⟨g, hg, Q, hgQ⟩ := nf_core (K := ℂ_[p]) A h1 h2
  have hE : (⇑(rankOneBaseCp p).E) = fun f => X 0 * pderiv (R := ℂ_[p]) 0 f := by
    funext f; rfl
  refine ⟨g, hg, Q, ?_⟩
  rw [hE]
  exact hgQ

end

end AbsoluteGrothendieck.SenDataFromTilt.J
