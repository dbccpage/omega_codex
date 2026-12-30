import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.Rank
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersToLine.Statement

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints

noncomputable section

theorem rankFormula_of_in_atEveryPrime (p : ℕ) [Fact p.Prime] (_h : InAtEveryPrime p) : RankFormulaAtEveryPrime p := by
  intro X M
  have hr := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.riemann_hurwitz_free p X.F X.hyp.1.2.2.1 X.hyp.1.2.2.2.1 M.V M.ex.1
  rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.finrank_hc_eq_of_freeSys p M.V M.ex.1 M.b M.ex.2.1] at hr
  have ht := finrank_continuousHom_top_add_one p X.hyp.2.1
  have hn := X.hyp.2.1.1
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℂ_[p] (AbsoluteGrothendieck.SenOperatorFreeProP.ContinuousPadicComplexHoms p (⊤ : Subgroup X.F)) = k := ⟨_, rfl⟩
  rw [hk] at hr ht
  have : 2 * X.g + X.n = k + 1 := by omega
  rw [this]
  nlinarith

end

end AbsoluteGrothendieck.TowerFormsPoints.CU
