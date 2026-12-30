import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.CyclotomicCharacter
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.IntermediateStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.GraphBijection.CorrespondingFlag
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CuspsOfOpenSubgroups.ProcyclicOrbits

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂ AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups mapsOntoConjugate flagsCorrespond mapsOntoConjugate_symm mapsOntoConjugate_mul cyc_inv_conj_eq_of_cyc_eq_conj as_cyc_inv)
open AbsoluteGrothendieck.ProfiniteNodalTheorem (HasHyperbolicVertexGroups NoInclusionsBetweenVertexGroups)
noncomputable section
variable {F F' : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] {k n k' n' : ℕ}

theorem st_le {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} (hS : HasHyperbolicVertexGroups G x) (b : GraphFlag k n) : Cyc (G.y b) ≤ G.D (G.vx b) :=
  Subgroup.topologicalClosure_minimal _ (Subgroup.zpowers_le.2 (G.hy b)) (hS.1 _).1

theorem st_edge {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} (hS : HasHyperbolicVertexGroups G x) (e : Fin k) :
    Cyc (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹) = Cyc (G.c e) := by
  rw [eq_inv_of_mul_eq_one_left (hS.2.1 e), Cyc, Subgroup.zpowers_inv]
  rfl

theorem st_cc_edge {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} (hS : HasHyperbolicVertexGroups G x) (e : Fin k) (s : Bool) :
    ConjCyc (G.c e) (G.y (Sum.inl (e, s))) := by
  cases s
  · exact conjCyc_symm₂ ⟨G.t e, (st_edge hS e).symm⟩
  · exact conjCyc_refl₂ _

theorem st_flag {G : CuspidalGraphOfGroups F k n} (hR : IsRigidProfiniteGraph G) {b b' : GraphFlag k n} (hv : G.vx b' = G.vx b) {d : F}
    (hd : d ∈ G.D (G.vx b)) (h : d⁻¹ * G.y b * d ∈ Cyc (G.y b')) : b' = b ∧ d ∈ Cyc (G.y b) :=
  hR.2.2.2.2.1 b b' 1 hv one_pos d hd (by rwa [pow_one])

theorem edge_eq_and_mem_of_conj_mem_procyclic {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} (hS : HasHyperbolicVertexGroups G x) (hR : IsRigidProfiniteGraph G) (e e' : Fin k) {f : F}
    (h : f⁻¹ * G.c e * f ∈ Cyc (G.c e')) : (e' = e ∧ f ∈ Cyc (G.c e)) := by
  have h4 : G.c e = (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right (hS.2.1 e)
  rcases hR.2.1 e (G.vt e') f 1 one_pos (by rw [pow_one]; exact st_le hS _ h) with ⟨h0, h1⟩ | ⟨h1, h2⟩
  · have h2 := st_flag hR (b := Sum.inl (e, true)) (b' := Sum.inl (e', true)) h0 (d := f)
      (by have h4 : G.vx (Sum.inl (e, true)) = G.vt e' := h0.symm; rwa [h4]) h
    exact ⟨by simpa using h2.1, h2.2⟩
  · have h5 : ((G.t e)⁻¹ * f)⁻¹ * G.y (Sum.inl (e, false)) * ((G.t e)⁻¹ * f) = (f⁻¹ * G.c e * f)⁻¹ := by
      rw [h4]; group
    have h3 := st_flag hR (b := Sum.inl (e, false)) (b' := Sum.inl (e', true)) h1 (d := (G.t e)⁻¹ * f)
      (by have h4 : G.vx (Sum.inl (e, false)) = G.vt e' := h1.symm; rwa [h4]) (h5 ▸ inv_mem h)
    simp at h3

theorem st_norm {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} (hS : HasHyperbolicVertexGroups G x) (hR : IsRigidProfiniteGraph G) (b : GraphFlag k n) {f : F}
    (h : f⁻¹ * G.y b * f ∈ Cyc (G.y b)) : f ∈ Cyc (G.y b) := by
  rcases b with ⟨e, _ | _⟩ | j
  · have h4 : G.c e = (G.t e * G.y (Sum.inl (e, false)) * (G.t e)⁻¹)⁻¹ := eq_inv_of_mul_eq_one_right (hS.2.1 e)
    have h1 := conj_mem_cyc_conj_of_mem₂ (G.t e) h
    rw [st_edge hS] at h1
    have h2 := (edge_eq_and_mem_of_conj_mem_procyclic hS hR e e (f := G.t e * f * (G.t e)⁻¹) (by
      have h5 : (G.t e * f * (G.t e)⁻¹)⁻¹ * G.c e * (G.t e * f * (G.t e)⁻¹) =
        (G.t e * (f⁻¹ * G.y (Sum.inl (e, false)) * f) * (G.t e)⁻¹)⁻¹ := by rw [h4]; group
      exact h5 ▸ inv_mem h1)).2
    rw [← st_edge hS] at h2
    have h3 := conj_mem_cyc_conj_of_mem₂ (G.t e)⁻¹ h2
    simpa [mul_assoc] using h3
  · exact (edge_eq_and_mem_of_conj_mem_procyclic hS hR e e h).2
  · exact (st_flag hR rfl (hR.2.2.2.1 j _ f 1 one_pos (by rw [pow_one]; exact st_le hS _ h)).2 h).2

theorem st_leg_edge {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} (hS : HasHyperbolicVertexGroups G x) (hR : IsRigidProfiniteGraph G) (j : Fin n) (e : Fin k) {f : F}
    (h : f⁻¹ * G.y (Sum.inr j) * f ∈ Cyc (G.c e)) : False := by
  obtain ⟨a1, a2⟩ := hR.2.2.2.1 j (G.vt e) f 1 one_pos (by rw [pow_one]; exact st_le hS _ h)
  have h2 := st_flag hR (b := Sum.inr j) (b' := Sum.inl (e, true)) a1 (d := f) (a1 ▸ a2) h
  simp at h2

theorem st_exp_uniq [T2Space F] {G : CuspidalGraphOfGroups F k n} {x : Fin n → F} (hS : HasHyperbolicVertexGroups G x) (hR : IsRigidProfiniteGraph G) {b : GraphFlag k n}
    {w s s' : F} {μ ν : ProfiniteInt₂} (hc : Cyc (s⁻¹ * w * s) = Cyc (G.y b)) (h : PwA (G.y b) μ (s⁻¹ * w * s))
    (h' : PwA (G.y b) ν (s'⁻¹ * w * s')) : μ = ν := by
  have e : s'⁻¹ * s * (s⁻¹ * w * s) * (s'⁻¹ * s)⁻¹ = s'⁻¹ * w * s' := by group
  have h0 := conj_mem_cyc_conj_of_mem₂ (s'⁻¹ * s) (hc ▸ grp_self _ : G.y b ∈ Cyc (s⁻¹ * w * s))
  rw [e] at h0
  have h1 : s'⁻¹ * s ∈ Cyc (G.y b) := inv_mem_iff.1 (st_norm hS hR b (by
    rw [inv_inv]; exact grp_le_of_mem (profinitePow_mem_procyclic h') h0))
  rw [CrossedProductTowers.CP.mul_comm_of_mem_cyc₃ _ h1 (profinitePow_mem_procyclic h), mul_inv_cancel_right] at e
  exact hR.2.2.2.2.2 b _ _ _ h (e ▸ h')

omit [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace F'] [IsTopologicalGroup F'] in
theorem st_V_uniq {G' : CuspidalGraphOfGroups F' k' n'} (hR : NoInclusionsBetweenVertexGroups G'.D) {φ : F ≃* F'} {g g' : F'} {A : Subgroup F}
    {w w' : Fin (G'.r + 1)} (h : mapsOntoConjugate φ g A (G'.D w)) (h' : mapsOntoConjugate φ g' A (G'.D w')) :
    w = w' ∧ g⁻¹ * g' ∈ G'.D w' := by
  refine hR w w' _ fun d hd => ?_
  have h1 := (h' _).1 ((mapsOntoConjugate_symm h d).1 hd)
  simp only [map_mul, map_inv, MulEquiv.apply_symm_apply] at h1
  rwa [show (g⁻¹ * g')⁻¹ * d * (g⁻¹ * g') = g'⁻¹ * (g⁻¹⁻¹ * d * g⁻¹) * g' by group]

omit [TopologicalSpace F] [IsTopologicalGroup F] [TopologicalSpace F'] [IsTopologicalGroup F'] in
theorem st_V_ex {G : CuspidalGraphOfGroups F k n} {G' : CuspidalGraphOfGroups F' k' n'} (hR : NoInclusionsBetweenVertexGroups G.D) {φ : F ≃* F'}
    (h1 : ∀ v : Fin (G.r + 1), ∃ (w : Fin (G'.r + 1)) (f : F'), ∀ d ∈ G.D v, f⁻¹ * φ d * f ∈ G'.D w)
    (h2 : ∀ w : Fin (G'.r + 1), ∃ (v : Fin (G.r + 1)) (f : F), ∀ d ∈ G'.D w, f⁻¹ * φ.symm d * f ∈ G.D v)
    (v : Fin (G.r + 1)) : ∃ (w : Fin (G'.r + 1)) (g : F'), mapsOntoConjugate φ g (G.D v) (G'.D w) := by
  obtain ⟨w, f, hf⟩ := h1 v
  obtain ⟨v', f', hf'⟩ := h2 w
  have key : ∀ d : F, f⁻¹ * φ d * f ∈ G'.D w → (φ.symm f * f')⁻¹ * d * (φ.symm f * f') ∈ G.D v' := by
    intro d hd
    have h3 := hf' _ hd
    simp only [map_mul, map_inv, MulEquiv.symm_apply_apply] at h3
    rwa [show (φ.symm f * f')⁻¹ * d * (φ.symm f * f') = f'⁻¹ * ((φ.symm f)⁻¹ * d * φ.symm f) * f' by group]
  obtain ⟨rfl, hs⟩ := hR v v' _ fun d hd => key d (hf d hd)
  refine ⟨w, f, fun d => ⟨hf d, fun hd => ?_⟩⟩
  have h3 := key d hd
  rwa [Subgroup.mul_mem_cancel_right _ hs, Subgroup.mul_mem_cancel_left _ (inv_mem hs)] at h3

end
end AbsoluteGrothendieck.NodalCurveGraphOfGroups
