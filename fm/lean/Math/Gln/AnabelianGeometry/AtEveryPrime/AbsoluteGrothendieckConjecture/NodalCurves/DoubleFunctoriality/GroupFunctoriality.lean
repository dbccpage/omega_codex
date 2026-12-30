import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.GroupFunctoriality
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.VertexGroupConjugates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.FlagExponent

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂

noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem graphOfGroupsFunctoriality_of_graphBijection_atEveryPrime (hPT : PT_Cut p) (hRN : RN_Cut p) (hR : GraphOfGroupsRigidityAtEveryPrime p) (hC : InducedGraphBijectionAtEveryPrime p) : GraphOfGroupsFunctorialityAtEveryPrime p := by
  intro hp F _ _ _ _ _ _ g n α β x F' _ _ _ _ _ _ g' α' β' x' k k' G G' φ u hP hM hM' hG hG' hφ hmk h1 h2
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
  obtain ⟨I, hL, hN⟩ := hC hp F g n α β x F' g' α' β' x' k k' G G' φ u hP hM hM' hG hG'
    (hR hp F g n α β x k G hP hM hG.1 hG.2.1 hG.2.2.1 hG.2.2.2.2.1)
    (hR hp F' g' n α' β' x' k' G' hP' hM' hG'.1 hG'.2.1 hG'.2.2.1 hG'.2.2.2.2.1) hφ hmk h1 h2
    (ell_main_atEveryPrime p hPT hRN (mv2_main p) hp F g n α β x F' g' α' β' x' k k' G G' φ u ε hP hM hM' hG hG' hφ hmk hε)
    (ell_main_atEveryPrime p hPT hRN (mv2_main p) hp F' g' n α' β' x' F g α β x k' k G' G φ.symm u⁻¹ ε.symm hP' hM' hM hG' hG
      hφs (as_mk_symm hφ hmk) (fun e' => back (by simpa using hε (ε.symm e'))))
  exact ⟨I, hL, inducedFlagExponent_holds_atEveryPrime p hp F g n α β x F' g' α' β' x' k k' G G' φ u I hP hM hM' hG hG' hφ hmk hL hN⟩

end

end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
