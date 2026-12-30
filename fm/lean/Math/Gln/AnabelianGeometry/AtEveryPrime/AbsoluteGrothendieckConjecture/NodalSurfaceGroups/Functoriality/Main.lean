import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.VertexGroups
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.GraphBijection
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.Functoriality.Rigidity

namespace AbsoluteGrothendieck.NodalSurfaceGroup.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.MarkedGraphOfGroups AbsoluteGrothendieck.MarkedGraphOfGroups.Fn

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem closedSurfaceGroupFunctoriality_holds_atEveryPrime : ClosedSurfaceGroupFunctorialityAtEveryPrime p := by
  intro hp F _ _ _ _ _ _ g α β F' _ _ _ _ _ _ g' α' β' k k' G G' φ hP hM hM' hG hG' hφ h1 h2
  have hP' := fn_prop p φ hφ hP
  have hφs := as_symm_cont φ hφ
  have back : ∀ {a : F'} {b : F}, ConjCyc a (φ b) → ConjCyc b (φ.symm a) := fun {a b} h => by
    have h3 := ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ.symm : F' →* F) hφs h
    simp only [MonoidHom.coe_coe, MulEquiv.symm_apply_apply] at h3
    exact conjCyc_symm₂ h3
  obtain ⟨ε, hε⟩ : ∃ ε : Fin k ≃ Fin k', ∀ e : Fin k, ConjCyc (G'.c (ε e)) (φ (G.c e)) := by
    choose ε hε using h1
    refine ⟨Equiv.ofBijective ε ⟨fun e e' h => ?_, fun e' => ?_⟩, hε⟩
    · by_contra hne
      exact hG.2.1.2 e e' hne (conjCyc_trans (back (hε e)) (conjCyc_symm₂ (back (h ▸ hε e'))))
    · obtain ⟨e, he⟩ := h2 e'
      by_contra hne
      exact hG'.2.1.2 (ε e) e' (fun h => hne ⟨e, h⟩) (conjCyc_trans (hε e) (conjCyc_symm₂ he))
  obtain ⟨I, hN⟩ := exists_graphIso_of_vertexGroups_conj_atEveryPrime hp hP hG hG'
    (rig_main_atEveryPrime p hp F g α β k G hP hM hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.2.1)
    (rig_main_atEveryPrime p hp F' g' α' β' k' G' hP' hM' hG'.1 hG'.2.1 hG'.2.2.1 hG'.2.2.2.2.1) φ hφ h1 h2
    (exists_conj_map_vertexGroup_mem_vertexGroup_atEveryPrime hp hP hM hG hG' φ hφ ε hε)
    (exists_conj_map_vertexGroup_mem_vertexGroup_atEveryPrime hp hP' hM' hG' hG φ.symm hφs ε.symm (fun e' => back (by simpa using hε (ε.symm e'))))
  obtain ⟨u, hu⟩ := exists_common_flag_exponent hP hM' hG hG' φ hφ I hN
  exact ⟨u, I, hu⟩

end

end AbsoluteGrothendieck.NodalSurfaceGroup.Fn
