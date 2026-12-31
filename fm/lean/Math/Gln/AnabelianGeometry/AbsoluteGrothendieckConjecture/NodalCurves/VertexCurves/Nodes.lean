import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphOfGroupsStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.VertexCurves.ProcyclicClassStabiliser
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaReduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.InertiaExtension.FiniteOrbit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.NodeFamilyGraph
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Assembly.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.Double.CuspNodeFamily
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.CuspOrthogonality.OneCusp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPTrees.VertexGroupAction.ConjugatorsNearOne
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.InertiaSection.Weights

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClosedSurfaceGroups AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem nodes_main : Nodes_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g n α β x hH
  obtain ⟨hΓ, hπ, hsurj, hP, hMS, hME, hWE⟩ := hH
  have : CompactSpace π.ker := InertiaExtension.compactSpace_ker_galois_extension p π hπ
  obtain ⟨ρ, hO, hA⟩ := existsSectionGaloisExtension_holds p Γ E π hΓ hπ hsurj hP
  have hM : MarkedGaloisHypotheses p (InertiaOfOpenSubgroup p Γ) π.ker ρ α β x := (AbsoluteGrothendieck.CrossedProductExtension.InertiaSection.mHyp_and_weights_zero_one_of_overI p hp π hΓ hπ hP hMS hME hWE ρ hO).1
  obtain ⟨K, _, z, _, _, _, _, _, _, _, _, _, _, _, _, hZG, hz, _⟩ :=
    AbsoluteGrothendieck.ProPTreeDecomposition.Top.graphOfGroupsPairedFlags_holds p (InertiaOfOpenSubgroup p Γ) π.ker ρ g n α β x hM
  obtain ⟨m, κ, hκx, hκc, hκall⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.Top.exists_noncuspidal_nonconjugate_subfamily x z
  have hH0 : IsOpen ((InertiaOfOpenSubgroup p Γ : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := InertiaExtension.isOpen_inertiaOfOpenSubgroup p hΓ
  have hzg : ∀ z' : π.ker, AbsoluteGrothendieck.ProPTreeDecomposition.OpenKeepsCyclicClass p ρ z' → z' ∈ GaloisEigenclassElements p ρ := by
    rintro z' ⟨H, hHo, hHle, hK⟩
    exact AbsoluteGrothendieck.ProPTreeDecomposition.VertexGroupAction.stab_main p _ _ ρ g n α β x hM z' H hHo hHle hK
  refine ⟨m, fun j => z (κ j), fun j => ⟨(hz (κ j)).1, hκx j⟩, hκc, ?_, ?_⟩
  · intro z' hz' hzx
    constructor
    · rintro ⟨S0, hS0⟩
      have hK : AbsoluteGrothendieck.ProPTreeDecomposition.OpenKeepsCyclicClass p ρ z' := by
        obtain ⟨s, -, -, hρ⟩ := hO
        exact keep_cover p hH0 hA hz' S0 fun σ => hS0 (s σ) (ρ σ z') (hρ σ z')
      obtain ⟨i, hi⟩ := InertiaExtension.cusp_cc hz' (hZG (hzg z' hK))
      rcases hκall i with h | ⟨j, hj⟩
      · exfalso
        obtain ⟨u, hu⟩ := hi
        have hm : z' ∈ Cyc (u * z i * u⁻¹) := by
          rw [← hu]
          exact self_mem_cyc₃ z'
        exact hzx (AbsoluteGrothendieck.ProPTreeDecomposition.Top.mem_cusp_of_mem_cyc_conj h hm)
      · exact ⟨j, conjCyc_trans hj hi⟩
    · rintro ⟨e, he⟩
      obtain ⟨H, hHo, hHle, hK⟩ := AbsoluteGrothendieck.ProPTreeDecomposition.Top.openKeepsCyclicClass_of_openActsByCyclotomicOnClass p (hz (κ e)).2.2
      have hK' : AbsoluteGrothendieck.ProPTreeDecomposition.OpenKeepsCyclicClass p ρ z' := ⟨H, hHo, hHle, fun σ hσ =>
        conjCyc_trans (conjCyc_symm₂ he) (conjCyc_trans (hK σ hσ) (conjCyc_action p hA σ he))⟩
      exact InertiaExtension.finite_conjCyc_orbit_of_maximal p π hΓ ρ hO z (fun d hd => Or.inl (hZG hd)) hz' (hzg z' hK')
  · intro D _ _ _ _ _ _ G A B i i' r t c0 hD hn
    exact AbsoluteGrothendieck.ProPTreeDecomposition.DoubleActionExtension.familyHypotheses_holds₂ p (AbsoluteGrothendieck.ProPTreeDecomposition.TreeCuspOrthogonality.orthogonalityOneCusp_holds p) (InertiaOfOpenSubgroup p Γ) π.ker ρ g n α β x hM D G A B i i' r t c0
      hD hn m (fun j => z (κ j)) (fun _ => 1) (fun j => ⟨(hz (κ j)).1, hκx j, (hz (κ j)).2.1⟩) hκc
      (fun _ _ => by norm_num)

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
