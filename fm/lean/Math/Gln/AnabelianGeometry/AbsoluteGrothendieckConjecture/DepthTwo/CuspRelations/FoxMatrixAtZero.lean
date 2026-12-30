import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.CuspRelations.EigenRelationStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.FreeBases

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Core

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo
  MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem foxMatrix_at_zero_eq_transpose : foxMatrixAtZero p := by
  intro H0 V _ _ _ _ _ _ g gen ρ e _ hHyp H a U hFox σ hσ i j
  obtain ⟨-, -, -, hg, -, -, -, -, -, -⟩ := hHyp
  obtain ⟨-, hHH0, -, hF4, hF5⟩ := hFox
  have hV : IsOpen ((⊤ : Subgroup V) : Set V) := by
    rw [Subgroup.coe_top]
    exact isOpen_univ
  have hA1 := free_basis_exists_homs p V (⊤ : Subgroup V) (g * 2) (surfaceBasisTop gen) hV hg
  obtain ⟨f, ⟨hfa, hfg⟩, -⟩ := hA1.2.1 (Pi.single i 1)
  set ψ : (⊤ : Subgroup V) →* ℂ_[p]ˣ := 1 with hψ
  have hψc : IsPPowerOrderChar p (⊤ : Subgroup V) ψ :=
    ⟨IsLocallyConstant.of_constant _ fun x y => by simp [hψ], 0, fun v => by simp [hψ]⟩
  have hφZ : (fun v => (rankOneBaseCp p).ι (f v)) ∈ crossedHomSubmodule p (⊤ : Subgroup V) ψ :=
    ⟨(rankOneBaseCp p).ι_cont.comp hfa.1, fun v w => by simp [hψ, hfa.2]⟩
  have h5 := hF5 ⟨σ, hHH0 hσ⟩ hσ ψ hψc _ hφZ j
  have h4 := hF4 ⟨σ, hHH0 hσ⟩ hσ f hfa j
  have hz : (fun k => (ψ (surfaceBasisTop gen k) : ℂ_[p]) - 1) = 0 := by
    funext k
    simp [hψ]
  rw [h4, hz] at h5
  simp [hfg, Pi.single_apply, apply_ite (rankOneBaseCp p).ι] at h5
  exact h5.symm

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Core
