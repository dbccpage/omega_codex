import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedProPNodal.Nodes.FiniteOrbit
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalSurfaceGroups.NodalData.Functoriality

namespace AbsoluteGrothendieck.ClosedProPSurfaceNodal
open AbsoluteGrothendieck.NodalDataConverse.NodeExhaustion AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProPTreeDecomposition.CrossedMapsCoboundaries AbsoluteGrothendieck.MarkedGraphOfGroups
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem no_other_nodes_of_treeAction (hT : NodalSurfaceGroup.TreeWithCharacterAction p) : Nod_Cut p := by
  intro hp Γ E _ _ _ _ _ _ π g α β k G hH hG hE hNS z hz hzx
  have hπ := hH.2.1
  have : CompactSpace π.ker := ClosedSurfaceGroups.InertiaExtension.compactSpace_ker_galois_extension p π hπ
  refine ⟨fun hF => ?_, fun ⟨e, he⟩ => finiteOrbit_of_conjCyclic_edge hπ hE he⟩
  obtain ⟨e0⟩ := nonempty_edges hG.1
  obtain ⟨k', G', -, hG', -, hN', -⟩ := hT hp Γ E π g α β (NodalSurfaceGroup.inertiaHypotheses_of_closedHypotheses hH)
    ⟨G.c e0, (hG.2.1.1 e0).1, finiteOrbit_of_conjCyclic_edge hπ hE (conjCyc_refl₂ _)⟩
  choose ε hε using fun e => (hN' (G.c e) (hG.2.1.1 e).1 (hG.2.1.1 e).2).1 (finiteOrbit_of_conjCyclic_edge hπ hE (conjCyc_refl₂ _))
  have hinj : Function.Injective ε := fun e e' h => by
    by_contra hne
    exact hG.2.1.2 e e' hne (conjCyc_trans (conjCyc_symm₂ (hε e)) (h ▸ hε e'))
  obtain ⟨e', t, ht⟩ := (hN' z hz hzx).1 hF
  obtain ⟨v, f, hf⟩ := exists_conj_vertexGroup_le₂ hp hH.2.2.2.1 hH.2.2.2.2.1 hG hG' ε hinj hε (G'.vt e')
  have h1 : t⁻¹ * z * t ∈ Cyc (G'.c e') := (mem_cyc_conj_iff₂ _ _ _).1 (ht ▸ grp_self _)
  have h2 : Cyc (G'.c e') ≤ G'.D (G'.vt e') :=
    Subgroup.topologicalClosure_minimal _ (by rw [Subgroup.zpowers_le]; exact G'.hy _) (hG'.1.1 _).1
  have h3 : (t * f)⁻¹ * z * (t * f)⁻¹⁻¹ ∈ G.D v := by
    convert hf _ (h2 h1) using 1
    group
  have hF' : HasFiniteConjClassOrbit π ((t * f)⁻¹ * z * (t * f)⁻¹⁻¹) := by
    obtain ⟨S, hS⟩ := hF
    refine ⟨S, fun γ c' hc' => hS (γ * ((t * f)⁻¹ : π.ker)) c' ?_⟩
    rw [hc']
    simp only [Subgroup.coe_mul, Subgroup.coe_inv]
    group
  obtain ⟨b, s, hs⟩ := mem_flagGroup_of_finite_orbit hH hG hE (hNS v) h3 (maxCyc_conj_of_maxCyc _ hz) hF'
  have h4 : z ∈ Cyc ((t * f * s) * G.y b * (t * f * s)⁻¹) := by
    rw [mem_cyc_conj_iff₂] at hs ⊢
    convert hs using 1
    group
  have h5 : ∀ y : π.ker, ConjCyc y (G.y b) → ∃ a : π.ker, z ∈ Cyc (a * y * a⁻¹) := by
    rintro y ⟨a, ha⟩
    rw [cyc_conj_eq_cyc_conj _ ha] at h4
    refine ⟨t * f * s * a, ?_⟩
    convert h4 using 2
    group
  have h6 : ∀ e : Fin k, ConjCyc (G.c e) (G.y b) → ∃ e : Fin k, ConjCyc (G.c e) z := fun e he => by
    obtain ⟨a, ha⟩ := h5 _ he
    exact ⟨e, a, le_antisymm (grp_le_of_mem ha) (hz.2 _ (grp_le_of_mem ha))⟩
  rcases b with ⟨e, _ | _⟩ | j
  · exact h6 e (conjCyc_symm₂ ⟨G.t e, (as_edge hG.1 e).symm⟩)
  · exact h6 e (conjCyc_refl₂ _)
  · exact j.elim0
end
end AbsoluteGrothendieck.ClosedProPSurfaceNodal
