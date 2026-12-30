import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GraphOfGroups.Nodes
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.IntermediateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.GraphOfGroups.ClosedGroupHypotheses
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.Assembly

namespace AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nodes_main_atEveryPrime : AbsoluteGrothendieck.NodalSurfaceGroup.ExistsNodeFamilyClosedSurfaceGroupAtEveryPrime p := by
  intro hp Γ E _ _ _ _ _ _ π g a b hH
  have hH' := hH
  obtain ⟨hΓ, hπ, hsurj, hP, hS, -, -⟩ := hH'
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨ρ0, hO, -⟩ := existsSectionGaloisExtension_holds p Γ E π hΓ hπ hsurj hP
  obtain ⟨H1, h1, hH0, hC, -⟩ := inertia_section_conj_hypotheses_atEveryPrime p hp π hH ρ0 hO
  have hZ := ZG_comp_inclusion_of_isOpen p (ρ := ρ0) h1 hH0
  set ρ := ρ0.comp (Subgroup.inclusion h1) with hρe
  have hA : isJointlyContinuousAction p H1 π.ker ρ := hC.1.2.2.2.2.1
  obtain ⟨K, z, hz, hZG⟩ := StableClasses.finitelyManyStableClasses_holds_atEveryPrime p _ _ ρ g a b hC
  obtain ⟨m, κ, -, hκc, hκall⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.Top.exists_noncuspidal_nonconjugate_subfamily (Fin.elim0 : Fin 0 → π.ker) z
  have hzg := StableClasses.stableClassMemClosed_holds_atEveryPrime p _ _ ρ g a b hC
  have hw := fun j => StableClasses.cyclotomicActionWeightOne_holds₂_atEveryPrime p _ _ ρ g a b hC _ (hz (κ j)).1
    (stableClassCyclotomic_holds_atEveryPrime p _ _ ρ g a b hC _ (hz (κ j)).1 (hz (κ j)).2)
  refine ⟨m, fun j => z (κ j), ⟨hP, hS, fun j => (hz _).1, hκc,
    fun W hWn hWo g' a' b' hS' i j y y' hy hy' =>
      StableClasses.weightsOrthogonal_closed_holds_atEveryPrime p _ _ ρ g a b hC _ _ 1 1 (hw i) (hw j) (by omega) W hWn hWo g' a' b' hS' y y' hy hy'⟩, ?_⟩
  intro z' hz' _
  constructor
  · rintro ⟨S0, hS0⟩
    have hK : AbsoluteGrothendieck.ProPTreeDecomposition.OpenKeepsCyclicClass p ρ z' := by
      obtain ⟨s, -, -, hρ⟩ := hO
      exact keep_cover p hH0 hA hz' S0 fun σ =>
        hS0 (s (Subgroup.inclusion h1 σ)) (ρ σ z') (hρ _ z')
    rcases hZG (hzg z' hz' hK) with h | h
    · obtain ⟨i, hi⟩ := InertiaExtension.cusp_cc hz' h
      rcases hκall i with ⟨j, -⟩ | ⟨j, hj⟩
      · exact j.elim0
      · exact ⟨j, conjCyc_trans hj hi⟩
    · exact absurd h hz'.1
  · rintro ⟨e, he⟩
    obtain ⟨H, hHo, hHle, hK⟩ := (hz (κ e)).2
    have hK' : AbsoluteGrothendieck.ProPTreeDecomposition.OpenKeepsCyclicClass p ρ z' := ⟨H, hHo, hHle, fun σ hσ =>
      conjCyc_trans (conjCyc_symm₂ he) (conjCyc_trans (hK σ hσ) (conjCyc_action p hA σ he))⟩
    exact InertiaExtension.finite_conjCyc_orbit_of_maximal p π hΓ ρ0 hO z (hZ ▸ hZG) hz' (hZ ▸ hzg z' hz' hK')

end

end AbsoluteGrothendieck.NodalSurfaceGroup.NodalGraphOfGroups
