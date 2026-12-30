import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientModule.EquivariantHorizontal
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UnramifiedTowers.FreeQuotientModule.BasisExpansions
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.GaussFieldsAndJets
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RestrictedAction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.PointExistence.RestrictionToInertia
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.ActionContinuity

namespace AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
  AbsoluteGrothendieck.W71.Ex Matrix
noncomputable section

theorem free_quotient_map_horizontal (p : ℕ) [Fact p.Prime] : AbsoluteGrothendieck.UnramifiedTowerOpen.Quo_Cut p := by
  intro X A M z Q _ _ _ _ _ _ f hf _ hSt hK hfr
  obtain ⟨act, c, up, U, hP, hF, hB, hc, -⟩ := ((((W71.w71_Ex p).2.2.2 X).2.2 M).2.2.2.2 z).2
  obtain ⟨U1, hU1, hU1k⟩ := hSt
  have hA : isJointlyContinuousAction p X.H0 X.F X.ρ := X.hyp.1.2.2.2.2.1
  have hp3 : 3 ≤ p := by
    have h2 := (Fact.out : p.Prime).two_le
    have hne : p ≠ 2 := X.hyp.1.1
    omega
  have hab := hP.2.2.1
  have h0 : ∀ v, f v = 1 → M.ab v = 0 := fun v hv => (hK v hv).2
  obtain ⟨r, e, ξ, hb, hξ, hξe⟩ := fox_exists_crossedHom_dual_basis f hf M.ex.1 hab hK hfr
  have hGo : IsOpen ((act.G ⊓ inertiaPartOfInf₂ A U1 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) :=
    act.G_open.inter (inertiaPartOfInf₂_open A hU1)
  have hle : act.G ⊓ inertiaPartOfInf₂ A U1 ≤ act.G := inf_le_left
  have hP' : Pair p X.ρ M.V (restrictToOpenSubgroup act _ hGo hle) M.ab := restrictToOpenSubgroup_pair hP
  have hHT : openActionHodgeTateData p M.d M.e (restrictToOpenSubgroup act _ hGo hle) c up :=
    ⟨fun σ a ha i => ht_int hP' σ a ha i, fun a => ht_cont hP' hA a, hB.1.2.2.1, hB.1.2.2.2.1,
      hB.1.2.2.2.2.1, fun σ hσ j a => by
        rw [restrictToOpenSubgroup_mem (show σ ∈ act.G ⊓ inertiaPartOfInf₂ A U1 from hσ)]
        exact hB.1.2.2.2.2.2.1 σ (hle hσ) j a, fun σ hσ l a => by
        rw [restrictToOpenSubgroup_mem (show σ ∈ act.G ⊓ inertiaPartOfInf₂ A U1 from hσ)]
        exact hB.1.2.2.2.2.2.2.1 σ (hle hσ) l a, hB.1.2.2.2.2.2.2.2⟩
  obtain ⟨U', hU', hE⟩ := exists_quotient_module_action hA hP' hb h0 hξ hξe fun σ hσ v hv => by
    have h1 := Subgroup.mem_inf.1 (show (σ : padicInertiaSubgroup p) ∈ act.G ⊓ inertiaPartOfInf₂ A U1 from hσ).2
    rw [← A.res σ ⟨_, h1.2⟩ rfl]
    exact hU1k ⟨_, h1.2⟩ h1.1 v hv
  have hDb : ∀ l, M.D (M.b l) = Pi.single l 1 := hF.2.1
  have hD : ∀ j, ∀ v ∈ M.V, ξ j v = ∑ l, ξ j (M.b l) * M.D v l := fun j v hv =>
    crossedHom_eq_sum_basis M.ex.2.1 hab (hξ j) hF.1 hF.2.2.2.1 hDb hv
  obtain ⟨T', hT'⟩ := equivariant_map_horizontal (W71.restrictionToSigmaRingHom_holds p) hp3 hB hHT (fun τ hτ => ⟨hle hτ, restrictToOpenSubgroup_mem hτ⟩) hU'
    (Matrix.of fun j l => ξ j (M.b l)) (fun σ hσ => Matrix.ext fun j l => by
      have h1 := hE ⟨σ, hP'.1 hσ⟩ hσ j _ (M.b l).2
      have h2 := hF.2.2.2.2 ⟨σ, hP'.1 hσ⟩ (hle hσ) _ (M.b l).2
      rw [hD j _ ((hP'.2.1 ⟨σ, hP'.1 hσ⟩ hσ _).2 (M.b l).2), h2, hDb] at h1
      erw [omv_single_eq_column] at h1
      exact h1) z.G.CC z.G.io z.G.θ
  have hβ : beta p z.G.io z.G.θ c = z.β := funext fun a => by simp only [beta, Pt.β, hc]
  rw [hβ] at hT'
  exact ⟨r, fun j => e j, ξ, T', fun j => ⟨(e j).2, hξ j⟩, fun v hv => ⟨fun j => hD j v hv,
    th_ab_sub_one_eq_sum hb hab h0 hξ hξe hv, ab_eq_sum_constantCoeff hb hab h0 hξ hξe hv⟩, hT'⟩

end
end AbsoluteGrothendieck.UnramifiedTowerOpen.FreeQuotientModule
