import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.PairSymmetries.ClosedGroupPair
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Classes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedGroupsModuloCusps.SurfaceGroupClasses.ClosedGroups

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Pr
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.CompleteCurveLocalTheorem₂ AbsoluteGrothendieck.ClosedSurfaceClasses.L0 Topology

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p}

theorem ap_quot_atEveryPrime (X : CtxAtEveryPrime p) : IsQuotientMap X.pr := X.pr_cont.isClosedMap.isQuotientMap X.pr_cont X.pr_surjective₅

theorem ap_open_atEveryPrime (M : ModAtEveryPrime X) : IsOpen (M.V : Set X.F) := by
  rw [← (ap_quot_atEveryPrime X).isOpen_preimage]
  have : X.pr ⁻¹' (M.V : Set X.F) = M.up.V := Set.ext fun y => (M.hV y).symm
  rw [this]
  exact M.up.ex.1

theorem ap_pair_atEveryPrime (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (h : Pair p X.P.ρ M.up.V act M.up.ab) : Pair p X.ρ M.V act M.ab := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨fun τ hτ => (X.mem_H0_iff₂ τ).1 (h1 hτ), fun σ hσ y => ?_, fun i => ⟨?_, fun a ha b hb => ?_⟩, fun a => ?_,
    fun σ hσ v hv i => ?_⟩
  · obtain ⟨y, rfl⟩ := X.pr_surjective₅ y
    rw [← X.pr_eq ⟨σ, h1 hσ⟩ σ rfl, ← M.hV, ← M.hV]
    exact h2 ⟨σ, h1 hσ⟩ hσ y
  · have hq := (ap_quot_atEveryPrime X).restrictPreimage_isOpen (ap_open_atEveryPrime M)
    rw [continuousOn_iff_continuous_domRestrict, hq.continuous_iff]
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

theorem _root_.AbsoluteGrothendieck.ClosedSurfaceClasses.L0.ModAtEveryPrime.ex (M : ModAtEveryPrime X) : IsOpen (M.V : Set X.F) ∧ True ∧
    ∃ (act : OpenInertiaAction p M.h) (c : Fin (M.d + 1) → (padicRationalSpace p M.h →+ ℂ_[p])) (up : Fin M.e → (padicRationalSpace p M.h →+ ℂ_[p]))
      (U : padicInertiaSubgroup p → Matrix (Fin M.FreeModuleRank₂) (Fin M.FreeModuleRank₂) (padicIntMvPowerSeries p M.h)),
      Pair p X.ρ M.V act M.ab ∧ (Pair p X.P.ρ M.up.V act M.up.ab ∧
        IsFoxDerivationMatrix (R := M.FreeModuleRank₂) (m := 0) p X.P.ρ M.up.V M.up.V act M.up.ab M.up.b Fin.elim0 M.D U) ∧
      ClosedSurfaceClasses.IsFreeSenModuleWithJetCondition p M.d M.e M.FreeModuleRank₂ act c up U M.T M.δ (M.D '' (ClosedSurfaceGroupGalois.Up.L0.Rad X.P.x : Set X.P.F)) M.lam := by
  obtain ⟨-, -, act, c, up, U, h1, h2, h3⟩ := M.up.ex
  exact ⟨ap_open_atEveryPrime M, trivial, act, c, up, U, ap_pair_atEveryPrime M act h1, ⟨h1, h2⟩, h3⟩

theorem ap_cen_atEveryPrime (M : ModAtEveryPrime X) (act : OpenInertiaAction p M.h) (hP : Pair p X.ρ M.V act M.ab) (k : ℕ) {κ : X.F} (hκ : κ ∈ M.V)
    (hc : ∀ w ∈ M.V, κ * w ^ p ^ k = w ^ p ^ k * κ) : M.ab κ = 0 := by
  obtain ⟨g, a, b, hS⟩ := AbsoluteGrothendieck.OpenSubgroupsFreeSurfaceProP.Final.schreierSurfaceProP_holds p X.F X.hyp.1.2.2.1 X.hyp.1.2.2.2.1 M.V (ap_open_atEveryPrime M)
  exact funext fun i => hom_eq_zero_of_centralises_pow hS k ⟨κ, hκ⟩ (fun j => Subtype.ext (hc _ (a j).2)) _ (hP.2.2.1 i)

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.Pr
