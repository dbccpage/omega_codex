import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.StabiliserMatching.LevelPlaces

noncomputable section

namespace PadicSections
namespace G
namespace StabilizerMatchingLevels

open B FrattiniFrame LabelledGroupData LevelPointProjections InverseLimitStatements CurveSequenceStatements TowerRestriction RestrictionUniqueTrans LabelMonotonicity

variable {p l m b n s : ℕ} {Q : Type} [Group Q]

theorem lev (c c' : Curve p l m b n s Q) (z : ℕ → HPlace c.k c.L) (z' : ℕ → HPlace c'.k c'.L)
    (al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l)
    (N i : ℕ) (V : HPlace c.k c.L) (V' : HPlace c'.k c'.L) (hV : sequenceLabelPlace c z N i = some V)
    (hV' : sequenceLabelPlace c' z' N i = some V') (e : (addedPointsDatum c z N N).Gp ≃* (addedPointsDatum c' z' N N).Gp)
    (hst : ∀ H, H ∈ (addedPointsDatum c z N N).stab i → H.map e.toMonoidHom ∈ (addedPointsDatum c' z' N N).stab i)
    (he : ∀ g, e (pr c z N g) = pr c' z' N (al g)) (W : fullTowerPlace c.k c.L c.A l)
    (hW : W.1.comap (algebraMap c.L _) = V.1) :
    ∃ W' : fullTowerPlace c'.k c'.L c'.A l, W'.1.comap (algebraMap c'.L _) = V'.1 ∧
      ((twStab W).map al.toMonoidHom).map (pr c' z' N) = (twStab W').map (pr c' z' N) := by
  have hR := curve_restrictionHypotheses c
  have hR' := curve_restrictionHypotheses c'
  obtain ⟨-, hdn, hst1⟩ := RestrictionStabilizerProof.stab_holds c.k c.L c.A l (TT c z N) Set.univ hR
    (Set.subset_univ _) _ (RestrictionFrattini.res_isRes RestrictionExistence₂.resEx_holds l hR (Set.subset_univ _))
  obtain ⟨hup', -, hst1'⟩ := RestrictionStabilizerProof.stab_holds c'.k c'.L c'.A l (TT c' z' N) Set.univ hR'
    (Set.subset_univ _) _ (RestrictionFrattini.res_isRes RestrictionExistence₂.resEx_holds l hR' (Set.subset_univ _))
  obtain ⟨W0, hA⟩ := hdn W
  have hmem : (twStab W).map (pr c z N) ∈ (addedPointsDatum c z N N).stab i := by
    refine ⟨V, hV, W0, ?_, ?_⟩
    · rw [← StabilizerConjugation.above_comap W W0 hA, hW]
    · exact (Subgroup.map_map _ _ _).symm.trans
        (congrArg (Subgroup.map (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ c.k c.L c.A l (TT c z N)) l (max N m))))
          (hst1 W W0 hA))
  obtain ⟨V'', hV'', W0', hc', hH'⟩ := hst _ hmem
  have hVV : V'' = V' := Option.some_injective _ (hV''.symm.trans hV')
  subst hVV
  obtain ⟨W1', hA'⟩ := hup' W0'
  refine ⟨W1', (StabilizerConjugation.above_comap W1' W0' hA').trans hc', ?_⟩
  have hcomp : (pr c' z' N).comp al.toMonoidHom = e.toMonoidHom.comp (pr c z N) := by
    ext g; exact (he g).symm
  exact (Subgroup.map_map _ _ _).trans ((congrArg (fun f => (twStab W).map f) hcomp).trans
    ((Subgroup.map_map _ _ _).symm.trans (hH'.trans ((congrArg
      (Subgroup.map (QuotientGroup.mk' (frattiniSeries₂ (towerGaloisGroup₂ c'.k c'.L c'.A l (TT c' z' N)) l (max N m))))
      (hst1' W1' W0' hA')).symm.trans (Subgroup.map_map _ _ _)))))

theorem side (hU : @TowerExhaustedByLevels p l m b n s Q _) (hOp : FrattiniOpenness.FrattiniSeriesIsOpen) (c c' : Curve p l m b n s Q)
    (z : ℕ → HPlace c.k c.L) (z' : ℕ → HPlace c'.k c'.L)
    (al : fullTowerGaloisGroup c.k c.L c.A l ≃ₜ* fullTowerGaloisGroup c'.k c'.L c'.A l) (hN' : NewSeq c' z') (hC' : Covers c' z')
    (N i : ℕ) (V : HPlace c.k c.L) (V' : HPlace c'.k c'.L) (hV : sequenceLabelPlace c z N i = some V)
    (hV' : sequenceLabelPlace c' z' N i = some V')
    (hE : ∀ N', ∃ e : (addedPointsDatum c z N' N').Gp ≃* (addedPointsDatum c' z' N' N').Gp,
      (∀ H, H ∈ (addedPointsDatum c z N' N').stab i → H.map e.toMonoidHom ∈ (addedPointsDatum c' z' N' N').stab i) ∧
      ∀ g, e (pr c z N' g) = pr c' z' N' (al g))
    (W : fullTowerPlace c.k c.L c.A l) (hW : W.1.comap (algebraMap c.L _) = V.1) :
    ∃ W' : fullTowerPlace c'.k c'.L c'.A l, W'.1.comap (algebraMap c'.L _) = V'.1 ∧
      (twStab W).map al.toMonoidHom = twStab W' := by
  have hR' := curve_restrictionHypotheses c'
  have hlevN : ∀ N', N ≤ N' → ∃ W' : fullTowerPlace c'.k c'.L c'.A l,
      W'.1.comap (algebraMap c'.L _) = V'.1 ∧
      ((twStab W).map al.toMonoidHom).map (pr c' z' N') = (twStab W').map (pr c' z' N') := by
    intro N' hN
    obtain ⟨e, hs, he⟩ := hE N'
    exact lev c c' z z' al N' i V V' (sequenceLabelPlace_eq_some_of_le c z hV hN) (sequenceLabelPlace_eq_some_of_le c' z' hV' hN) e hs he W hW
  obtain ⟨W0, hW0, -⟩ := hlevN N le_rfl
  have : CompactSpace (fullTowerGaloisGroup c'.k c'.L c'.A l) := (compact_totallyDisconnected_towerGroup c'.k c'.L c'.A l Set.univ).1
  have hHcl : IsClosed (((twStab W).map al.toMonoidHom : Subgroup _) :
      Set (fullTowerGaloisGroup c'.k c'.L c'.A l)) := by
    have he : (((twStab W).map al.toMonoidHom : Subgroup _) : Set (fullTowerGaloisGroup c'.k c'.L c'.A l)) =
        al.symm ⁻¹' (twStab W : Set _) := by
      ext x; exact Subgroup.mem_map_equiv (f := al.toMulEquiv)
    rw [he]
    exact (StabilizerConjugation.stab_closed c.hyp.1.2.2.2.1 W).preimage al.symm.continuous
  obtain ⟨g, hg⟩ := ConjugacyFromLevels.conj_of_levels (pr c' z') (ker_levelProjection_succ_le c' z') (isOpen_ker_pr_fullTowerGaloisGroup hOp c' z')
    (fun σ h => eq_one_of_forall_levelProjection_eq_one hU c' z' hN' hC' σ h) _ (twStab W0) hHcl
    (StabilizerConjugation.stab_closed c'.hyp.1.2.2.2.1 W0) N (by
      intro N' hN
      obtain ⟨W1, hW1, hm⟩ := hlevN N' hN
      obtain ⟨g, hg⟩ := towerTransitiveOnPlaces_holds c'.k c'.L c'.A l Set.univ hR' W0 W1 (hW0.trans hW1.symm)
      exact ⟨g, by rw [hm, StabilizerConjugation.stab_conj W1 W0 g hg]⟩)
  obtain ⟨W', hW'1, hW'2⟩ := StabilizerConjugation.exists_conjugate_towerPlace W0 g
  exact ⟨W', hW'2.trans hW0, hg.trans (StabilizerConjugation.stab_conj W' W0 g hW'1).symm⟩

end StabilizerMatchingLevels
end G
end PadicSections
