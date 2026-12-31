import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedQuotient.WholeGroupWeights
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.CappedQuotient.FillingCusps

namespace AbsoluteGrothendieck.UniformWeights.CapQ
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.T0
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem cappedQuotientExists_holds : CappedQuotientExists p := cappedQuotientExists_by_filling_cusps

theorem cuspidalGroupWeights_of_closedGroupWeights (J : inertiaActionProperty p) (hQ : CappedQuotientExists p) (hU : CappedGroupUniformWeights p) (hJQ : passesToQuotients p J)
    (hJR : passesToOpenSubgroups p J) (hWc : closedGroupWeights p J) : cuspidalGroupWeights p J := by
  intro H0 F _ _ _ _ _ _ ρ g n α β x hyp hZ hJ V H k φ hVo hHo hHH0 hφ0 hφ
  obtain ⟨g', m, α', β', y, hMy, hCu, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.open_subgroup_type_with_cusps p F g n α β x
    hyp.1.2.2.1 hyp.2.1 V hVo ⟨0, hyp.2.1.1⟩
  obtain ⟨H1, h, ρ1, hρ1, hyp1, hZ1, -⟩ := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.Top.restriction_to_open_subgroup p H0 F ρ g n α β x hyp V g'
    (m + 1) α' β' y hVo hMy hCu
  have hJ1 := hJR H0 F ρ V H1 h ρ1 hVo hyp1.1.2.1 hyp.1.2.2.2.2.1 hρ1 hJ
  haveI : CompactSpace V := isCompact_iff_compactSpace.1 (V.isClosed_of_isOpen hVo).isCompact
  let φ1 : (⊤ : Subgroup V) → ℂ_[p] := fun w => φ w.1
  have hφ1 : isCyclotomicEigenHom p ρ1 ⊤ (H ⊓ H1) k φ1 := by
    refine ⟨⟨hφ.1.1.comp continuous_subtype_val, fun u v => hφ.1.2 u.1 v.1⟩, ?_⟩
    intro σ hσ u _
    have hmem : ρ ⟨σ, h σ.2⟩ ((u.1 : V) : F) ∈ V := by rw [← hρ1]; exact (ρ1 σ u.1).2
    have heq : ρ1 σ u.1 = ⟨_, hmem⟩ := Subtype.ext (hρ1 σ u.1)
    show φ (ρ1 σ u.1) = _
    rw [heq]
    exact hφ.2 ⟨σ, h σ.2⟩ hσ.1 u.1 hmem
  have hφ10 : φ1 ≠ 0 := by
    intro h0
    apply hφ0
    funext v
    exact congrFun h0 ⟨v, Subgroup.mem_top _⟩
  have hHo1 : IsOpen ((H ⊓ H1 : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hHo.inter hyp1.1.2.1
  exact weight_top_eq_zero_or_one J hQ hU hJQ hWc ρ1 hyp1 (hZ1 hZ) hJ1 (H ⊓ H1) hHo1 inf_le_right k φ1 hφ10 hφ1

theorem cappingFromHodgeTateJets_holds : CappingFromHodgeTateJets p := by
  intro hQ hU hJQ hJR hWc
  exact cuspidalGroupWeights_of_closedGroupWeights p (fun _ _ _ _ _ ρ => AugmentationJetsHodgeTate p ρ) hQ hU hJQ hJR hWc

end
end AbsoluteGrothendieck.UniformWeights.CapQ
