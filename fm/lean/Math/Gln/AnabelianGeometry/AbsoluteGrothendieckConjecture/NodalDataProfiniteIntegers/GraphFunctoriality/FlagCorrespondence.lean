import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.GraphFunctoriality.RigidGraphFlags

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups mapsOntoConjugate flagsCorrespond mapsOntoConjugate_symm mapsOntoConjugate_mul cyc_inv_conj_eq_of_cyc_eq_conj exists_equiv_of_rel_total_unique flagsCorrespond_symm as_symm_cont Legs MapsVertexAndFlagGroups)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups NoInclusionsBetweenVertexGroups)
noncomputable section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] {k n k' n' : ℕ}

theorem st_R_uniq {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'} (hR : IsRigidProfiniteGraph G') {φ : F ≃* F'}
    {b : GraphFlag k n} {b₁ b₂ : GraphFlag k' n'} (h1 : flagsCorrespond G G' φ b b₁) (h2 : flagsCorrespond G G' φ b b₂) : b₁ = b₂ := by
  obtain ⟨g, hg, e1⟩ := h1
  obtain ⟨g', hg', e2⟩ := h2
  obtain ⟨hv, hs⟩ := st_V_uniq hR.1 hg' hg
  refine (st_flag hR hv (inv_mem hs) ?_).1.symm
  have h3 := conj_mem_cyc_conj_of_mem₂ (g'⁻¹ * g) (e1 ▸ grp_self _ : G'.y b₁ ∈ Cyc (g⁻¹ * φ (G.y b) * g))
  rwa [show g'⁻¹ * g * (g⁻¹ * φ (G.y b) * g) * (g'⁻¹ * g)⁻¹ = g'⁻¹ * φ (G.y b) * g' by group, e2,
    ← inv_inv (g'⁻¹ * g), inv_inv (g'⁻¹ * g)⁻¹] at h3

theorem st_in {D : Subgroup F'} (hD : IsClosed (D : Set F')) {a y t g : F'} (h1 : Cyc (t⁻¹ * a * t) = Cyc y)
    (h2 : g⁻¹ * a * g ∈ D) : (t⁻¹ * g)⁻¹ * y ^ 1 * (t⁻¹ * g) ∈ D := by
  have h3 := conj_mem_cyc_conj_of_mem₂ (t⁻¹ * g)⁻¹ (h1 ▸ grp_self _ : y ∈ Cyc (t⁻¹ * a * t))
  rw [inv_inv, show (t⁻¹ * g)⁻¹ * (t⁻¹ * a * t) * (t⁻¹ * g) = g⁻¹ * a * g by group] at h3
  rw [pow_one]
  exact Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 h2) hD h3

theorem st_R_leg {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'} {x' : Fin n' → F'} (hS : HasHyperbolicVertexGroups G' x') (hR : IsRigidProfiniteGraph G') {φ : F ≃* F'}
    {b : GraphFlag k n} {j : Fin n'} {w : Fin (G'.r + 1)} {g : F'} (hg : mapsOntoConjugate φ g (G.D (G.vx b)) (G'.D w))
    (h : ConjCyc (G'.y (Sum.inr j)) (φ (G.y b))) : flagsCorrespond G G' φ b (Sum.inr j) := by
  obtain ⟨t, ht⟩ := h
  have h1 := cyc_inv_conj_eq_of_cyc_eq_conj ht
  obtain ⟨rfl, hs⟩ := hR.2.2.2.1 j w _ 1 one_pos (st_in (hS.1 w).1 h1 ((hg _).1 (G.hy b)))
  have h3 := mapsOntoConjugate_mul hg (inv_mem hs)
  rw [show g * (t⁻¹ * g)⁻¹ = t by group] at h3
  exact ⟨t, h3, h1⟩

theorem st_R_edge {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'} {x' : Fin n' → F'} (hS : HasHyperbolicVertexGroups G' x') (hR : IsRigidProfiniteGraph G') {φ : F ≃* F'}
    {b : GraphFlag k n} {e : Fin k'} {w : Fin (G'.r + 1)} {g : F'}
    (hg : mapsOntoConjugate φ g (G.D (G.vx b)) (G'.D w)) (h : ConjCyc (G'.c e) (φ (G.y b))) :
    ∃ s : Bool, flagsCorrespond G G' φ b (Sum.inl (e, s)) := by
  obtain ⟨t, ht⟩ := h
  have h1 := cyc_inv_conj_eq_of_cyc_eq_conj ht
  rcases hR.2.1 e w _ 1 one_pos (st_in (hS.1 w).1 h1 ((hg _).1 (G.hy b))) with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · have h3 := mapsOntoConjugate_mul hg (inv_mem hs)
    rw [show g * (t⁻¹ * g)⁻¹ = t by group] at h3
    exact ⟨true, t, h3, h1⟩
  · have h3 := mapsOntoConjugate_mul hg (inv_mem hs)
    rw [show g * ((G'.t e)⁻¹ * (t⁻¹ * g))⁻¹ = t * G'.t e by group] at h3
    refine ⟨false, _, h3, ?_⟩
    rw [← cyc_inv_conj_eq_of_cyc_eq_conj (h1.trans (st_edge hS e).symm)]
    congr 1
    group

theorem st_cc_conj {a b : F} (h : IsConj a b) : ConjCyc a b := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact ⟨c, congrArg Cyc hc.symm⟩

theorem st_cc_leg [CompactSpace F] [T2Space F] [CompactSpace F'] [T2Space F'] {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n} {x : Fin n → F} {x' : Fin n → F'}
    {φ : F ≃* F'} {u : ProfiniteInt₂ˣ} (hS : HasHyperbolicVertexGroups G x) (hS' : HasHyperbolicVertexGroups G' x') (hφ : Continuous φ) (hMk : MkA x x' φ u) (j : Fin n) :
    ConjCyc (G'.y (Sum.inr j)) (φ (G.y (Sum.inr j))) := by
  obtain ⟨t, ht⟩ := hMk j
  have h1 : ConjCyc (φ (x j)) (x' j) := ⟨t⁻¹, by rw [inv_inv]; exact (procyclic_eq_of_profinitePow_unit ht).symm⟩
  have h2 : ConjCyc (φ (G.y (Sum.inr j))) (φ (x j)) :=
    ProPTreeDecomposition.DoubleActionExtension.conjCyc_map₂ (φ : F →* F') hφ (st_cc_conj (hS.2.2 j))
  exact conjCyc_trans (st_cc_conj (hS'.2.2 j)) (conjCyc_symm₂ (conjCyc_trans h2 h1))

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
