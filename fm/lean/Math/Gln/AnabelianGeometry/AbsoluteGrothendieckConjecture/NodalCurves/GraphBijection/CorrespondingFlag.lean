import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphBijection.CorrespondingVertices

namespace AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] {k n k' n' : ℕ}

theorem proP_of_continuous_mulEquiv₂ {φ : F ≃* F'} (hφ : Continuous φ) (hP : ProP p F) : ProP p F' := by
  intro N hN hn
  obtain ⟨m, hm⟩ := hP (N.comap (φ : F →* F')) (hN.preimage hφ) (hn.comap _)
  exact ⟨m, (N.index_comap_of_surjective (f := (φ : F →* F')) φ.surjective).symm.trans hm⟩

theorem cyc_inv_conj_eq_of_cyc_eq_conj {y z t : F'} (h : Cyc z = Cyc (t * y * t⁻¹)) : Cyc (t⁻¹ * z * t) = Cyc y := by
  have h1 := cyc_conj_eq_cyc_conj t⁻¹ h
  rwa [inv_inv, show t⁻¹ * (t * y * t⁻¹) * t = y by group] at h1

theorem inv_mul_map_mul_ne_one {φ : F ≃* F'} {y : F} (hy : y ≠ 1) (t : F') : t⁻¹ * φ y * t ≠ 1 := by
  intro h
  refine hy (φ.injective ?_)
  rw [map_one, show φ y = t * (t⁻¹ * φ y * t) * t⁻¹ by group, h]
  group

theorem flagsCorrespond_unique [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F'] (hp : p ≠ 2) (hP : ProP p F')
    {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'} {x' : Fin n' → F'} (hS : G'.Str p x') (hR : G'.Rig) {φ : F ≃* F'}
    {b : GraphFlag k n} {b₁ b₂ : GraphFlag k' n'} (h1 : flagsCorrespond G G' φ b b₁) (h2 : flagsCorrespond G G' φ b b₂) : b₁ = b₂ := by
  obtain ⟨g, hg, e1⟩ := h1
  obtain ⟨g', hg', e2⟩ := h2
  obtain ⟨hv, hs⟩ := mapsOntoConjugate_vertex_unique hR hg' hg
  refine as_flag hp hP hS hv hs ?_
  rw [← cyc_conj_eq_cyc_conj _ e1, ← e2]
  congr 1
  group

theorem R_leg {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'} (hR : G'.Rig) {φ : F ≃* F'} {b : GraphFlag k n} {j : Fin n'}
    (hy : G.y b ≠ 1) {w : Fin (G'.r + 1)} {g : F'} (hg : mapsOntoConjugate φ g (G.D (G.vx b)) (G'.D w))
    (h : ConjCyc (G'.y (Sum.inr j)) (φ (G.y b))) : flagsCorrespond G G' φ b (Sum.inr j) := by
  obtain ⟨t, ht⟩ := h
  have h1 := cyc_inv_conj_eq_of_cyc_eq_conj ht
  have h2 := (hg _).1 (G.hy b)
  rw [show g⁻¹ * φ (G.y b) * g = (t⁻¹ * g)⁻¹ * (t⁻¹ * φ (G.y b) * t) * (t⁻¹ * g) by group] at h2
  obtain ⟨rfl, hs⟩ := hR.2.2.2 j w _ _ (inv_mul_map_mul_ne_one hy t) (h1 ▸ grp_self _) h2
  have h3 := mapsOntoConjugate_mul hg (inv_mem hs)
  rw [show g * (t⁻¹ * g)⁻¹ = t by group] at h3
  exact ⟨t, h3, h1⟩

theorem R_edge [CompactSpace F'] [T2Space F'] [TotallyDisconnectedSpace F']
    {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'} {x' : Fin n' → F'} (hS : G'.Str p x') (hR : G'.Rig) {φ : F ≃* F'}
    {b : GraphFlag k n} {e : Fin k'} (hy : G.y b ≠ 1) {w : Fin (G'.r + 1)} {g : F'}
    (hg : mapsOntoConjugate φ g (G.D (G.vx b)) (G'.D w)) (h : ConjCyc (G'.c e) (φ (G.y b))) :
    ∃ s : Bool, flagsCorrespond G G' φ b (Sum.inl (e, s)) := by
  obtain ⟨t, ht⟩ := h
  have h1 := cyc_inv_conj_eq_of_cyc_eq_conj ht
  have h2 := (hg _).1 (G.hy b)
  rw [show g⁻¹ * φ (G.y b) * g = (t⁻¹ * g)⁻¹ * (t⁻¹ * φ (G.y b) * t) * (t⁻¹ * g) by group] at h2
  rcases hR.2.1 e w _ _ (inv_mul_map_mul_ne_one hy t) (h1 ▸ grp_self _) h2 with ⟨rfl, hs⟩ | ⟨rfl, hs⟩
  · have h3 := mapsOntoConjugate_mul hg (inv_mem hs)
    rw [show g * (t⁻¹ * g)⁻¹ = t by group] at h3
    exact ⟨true, t, h3, h1⟩
  · have h3 := mapsOntoConjugate_mul hg (inv_mem hs)
    rw [show g * ((G'.t e)⁻¹ * (t⁻¹ * g))⁻¹ = t * G'.t e by group] at h3
    refine ⟨false, _, h3, ?_⟩
    rw [← cyc_inv_conj_eq_of_cyc_eq_conj (h1.trans (as_edge hS e).symm)]
    congr 1
    group

theorem cc_edge [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {G : CuspidalGraphOfGroups F k n} {x : Fin n → F}
    (hS : G.Str p x) (e : Fin k) (s : Bool) : ConjCyc (G.c e) (G.y (Sum.inl (e, s))) := by
  cases s
  · exact conjCyc_symm₂ ⟨G.t e, (as_edge hS e).symm⟩
  · exact conjCyc_refl₂ _

end
end AbsoluteGrothendieck.MarkedGraphOfGroups
