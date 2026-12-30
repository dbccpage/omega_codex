import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.ClosedSurfaceGroups.PairOfClosedGroup
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocal.SurfaceGroupTowers.Notation
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂ AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

theorem isQuotientMap_pr₃_atEveryPrime (X : CtxAtEveryPrime p) : IsQuotientMap X.pr := X.pr_cont.isClosedMap.isQuotientMap X.pr_cont X.pr_surjective₅

theorem isOpen_moduleSubgroup_atEveryPrime (M : ModAtEveryPrime X) : IsOpen (M.V : Set X.F) := by
  rw [← (isQuotientMap_pr₃_atEveryPrime X).isOpen_preimage]
  have : X.pr ⁻¹' (M.V : Set X.F) = M.up.V := Set.ext fun y => (M.hV y).symm
  rw [this]
  exact M.up.ex.1

theorem pair_of_pair_cover_atEveryPrime (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (h : Pair p X.P.ρ M.up.V act M.up.ab) : Pair p X.ρ M.V act M.ab := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun τ hτ => (X.mem_H0_iff₂ τ).1 (h1 hτ), fun σ hσ y => ?_, fun i => ⟨?_, fun a ha b hb => ?_⟩, fun a => ?_,
    fun σ hσ v hv i => ?_⟩
  · obtain ⟨y, rfl⟩ := X.pr_surjective₅ y
    rw [← X.pr_eq ⟨σ, h1 hσ⟩ σ rfl, ← M.hV, ← M.hV]
    exact h2 ⟨σ, h1 hσ⟩ hσ y
  · have hq := (isQuotientMap_pr₃_atEveryPrime X).restrictPreimage_isOpen (isOpen_moduleSubgroup_atEveryPrime M)
    rw [continuousOn_iff_continuous_restrict, hq.continuous_iff]
    exact ((h3 i).1.comp_continuous continuous_subtype_val fun y => (M.hV _).2 y.2).congr fun y =>
      congrFun (M.hab _ ((M.hV _).2 y.2)) i
  · obtain ⟨a, rfl⟩ := X.pr_surjective₅ a
    obtain ⟨b, rfl⟩ := X.pr_surjective₅ b
    rw [← M.hV] at ha hb
    have := (h3 i).2 a ha b hb
    simp only [M.hab _ ha, M.hab _ hb, M.hab _ (M.up.V.mul_mem ha hb), map_mul] at this
    exact this
  · obtain ⟨v, hv, e⟩ := h4 a
    exact ⟨X.pr v, (M.hV v).1 hv, (M.hab v hv).symm.trans e⟩
  · obtain ⟨v, rfl⟩ := X.pr_surjective₅ v
    rw [← M.hV] at hv
    have := h5 ⟨σ, h1 hσ⟩ hσ v hv i
    rw [M.hab _ ((h2 ⟨σ, h1 hσ⟩ hσ v).2 hv), X.pr_eq ⟨σ, h1 hσ⟩ σ rfl, M.hab v hv] at this
    exact this

theorem exists_pair_foxDerivationMatrix₂_atEveryPrime (M : ModAtEveryPrime X) : IsOpen (M.V : Set X.F) ∧ True ∧
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M.h)),
      Pair p X.ρ M.V act M.ab ∧ (Pair p X.P.ρ M.up.V act M.up.ab ∧
        IsFoxDerivationMatrix (R := M.FreeModuleRank₂) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U) ∧
      ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p M.d M.e M.FreeModuleRank₂ act c up U M.T M.δ (M.D '' (ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x : Set X.P.F)) M.lam := by
  obtain ⟨-, -, act, c, up, U, h1, h2, h3⟩ := M.up.ex
  exact ⟨isOpen_moduleSubgroup_atEveryPrime M, trivial, act, c, up, U, pair_of_pair_cover_atEveryPrime M act h1, ⟨h1, h2⟩, h3⟩

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Q
