import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.NormalForm
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.TaylorCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.JetRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.GammaModules.PointLimits
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.DifferenceQuotients.Main

namespace AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.SenOperatorRankOne.Stmt MvPowerSeries Filter Topology

noncomputable section

theorem formalNormalFormExists_holds : formalNormalFormExists := fun _ _ _ _ A h1 h2 => nf_core A h1 h2

theorem torsionPointRelations_holds : torsionPointRelations := rel_of_lim AbsoluteGrothendieck.SenOperatorRankOne.A.diffQuotLimitAtPoint_holds

theorem torsion_normal_form_of_norm_convergence (hS2n : diffQuotNormConvergence) : torsionNormalFormExists := by
  intro p _ hp3 R m0 U hG T hT hST
  refine ⟨(multFormalGroupData p hp3).n0, le_rfl, fun n _ χ hχ => ?_⟩
  obtain ⟨hζ, hζr, hf⟩ := firstTwoTaylorCoeffs_holds p hp3 n χ hχ
  have hTn : ∀ i j, T i j ∈ tateAlgebraEqualRadius ℂ_[p] (rankOneBaseCp p).g (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key.levelRadius p n) :=
    hT _ ((multFormalGroupFunctions p hp3).rho_mem n)
  obtain ⟨he, hob⟩ := torsionPointRelations_holds hS2n p hp3 R m0 U hG T hT hST n (n + 1) (torsionRootOfUnity p χ n) hζ hζr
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
  have h2 : (1 - A.map constantCoeff) * A.map (coeff (Finsupp.single 0 1)) * A.map constantCoeff = 0 := by
    rw [hA0, hA1, Matrix.mul_smul, Matrix.smul_mul, hob, smul_zero]
  obtain ⟨g, hg, Q, hgQ⟩ := nf_core (K := ℂ_[p]) A h1 h2
  have hE : (⇑(rankOneBaseCp p).E) = fun f => X 0 * pderiv (R := ℂ_[p]) 0 f := by
    funext f; rfl
  refine ⟨g, hg, Q, ?_⟩
  rw [hE]
  exact hgQ

theorem torsion_normal_form_exists : torsionNormalFormExists := torsion_normal_form_of_norm_convergence AbsoluteGrothendieck.SenOperatorRankOne.DifferenceQuotients.diffQuotNormConvergence_holds

end

end AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm
