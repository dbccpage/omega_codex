import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.RankFormulas.SchreierFormula
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.FreeSystems.CountInDouble

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
noncomputable section

theorem finrank_continuousHom_top_add_one (p : ℕ) [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {g n : ℕ} {α β : Fin g → F} {x : Fin n → F}
    (hM : MarkSys p α β x) : Module.finrank ℂ_[p] (AbsoluteGrothendieck.SenOperatorFreeProP.ContinuousPadicComplexHoms p (⊤ : Subgroup F)) + 1 = 2 * g + n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := hM.1; omega⟩
  obtain ⟨a, ha⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.CuspClassBasis.alpha_free p α β x hM
  rw [AbsoluteGrothendieck.CuspedSurfaceGroupWeights.RankFormulas.finrank_hc_eq_of_freeSys p ⊤ isOpen_univ a ha]
  ring

theorem rankFormula_of_in (p : ℕ) [Fact p.Prime] (_h : In p) : RankFormula p := by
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
