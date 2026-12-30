import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Classes.PairRange
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.TowerOfLevels.Statements.Notation


section

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Fox
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.L0 Filter Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_action_pair₃_atEveryPrime {X : CtxAtEveryPrime p} (M : ModAtEveryPrime X) : ∃ act : OpenInertiaAction p M.h, Pair p X.ρ M.V act M.ab := by
  obtain ⟨-, -, act, -, -, -, hP, -⟩ := (exists_pair_foxDerivationMatrix₂_atEveryPrime M)
  exact ⟨act, hP⟩

theorem range_beta_proj_iff_cong_zero_atEveryPrime {X : CtxAtEveryPrime p} (M M' : ModAtEveryPrime X) (k : ℕ) (π : M'.B →ₗ[ℤ_[p]] M.B) (hV : M.IsModPowerKernel k M'.V)
    (hπ : ∀ v ∈ M'.V, M.ab v = π (M'.ab v)) {CC : Type} (β : M.B → CC) (y : CC) :
    (∃ a', y = β (π a')) ↔ ∃ a, Cong k a 0 ∧ y = β a := by
  obtain ⟨act, hP⟩ := exists_action_pair₃_atEveryPrime M
  obtain ⟨act', hP'⟩ := exists_action_pair₃_atEveryPrime M'
  constructor
  · rintro ⟨a', rfl⟩
    obtain ⟨v, hv, rfl⟩ := hP'.2.2.2.1 a'
    refine ⟨π (M'.ab v), fun i => ?_, rfl⟩
    rw [Pi.zero_apply, sub_zero, ← hπ v hv]
    exact ((hV v).1 hv).2 i
  · rintro ⟨a, ha, rfl⟩
    have hdiv : ∀ i, ∃ c : ℤ_[p], a i = (p : ℤ_[p]) ^ k * c := fun i => by
      obtain ⟨c, hc⟩ := ha i
      exact ⟨c, by rw [← hc, Pi.zero_apply, sub_zero]⟩
    choose c hc using hdiv
    obtain ⟨v, hv, hvc⟩ := hP.2.2.2.1 c
    have hpow := isHom_map_pow_eq_nsmul hP.2.2.1 hv (p ^ k)
    have hmem : v ^ p ^ k ∈ M'.V := by
      refine (hV _).2 ⟨M.V.pow_mem hv _, fun i => ?_⟩
      rw [hpow, hvc]
      exact ⟨c i, by simp [nsmul_eq_mul]⟩
    refine ⟨M'.ab (v ^ p ^ k), ?_⟩
    rw [← hπ _ hmem, hpow, hvc]
    congr 1
    funext i
    rw [hc i]
    simp [nsmul_eq_mul]

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q.W72.Fox

end
