import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalCurves.DoubleFunctoriality.DoubleRestrictions

namespace AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
noncomputable section

theorem vertex_hom_family_congr {D P : Type} [Group D] [Group P] {m : ℕ} {H : Fin m → Subgroup D} (φ : ∀ v, H v →* P)
    {v v' : Fin m} (h : v = v') {a a' : D} (ha : a ∈ H v) (ha' : a' ∈ H v') (e : a = a') :
    φ v ⟨a, ha⟩ = φ v' ⟨a', ha'⟩ := by
  subst h
  subst e
  rfl

section
variable {F D P : Type} [Group F] [Group D] [Group P] {k n : ℕ} (G : CuspidalGraphOfGroups F k n) (i i' : F →* D)
  (t : Fin n → D) (dj : Fin n → F) (φ : ∀ v, doubleVertexGroup G i i' v →* P) (s : Fin (k + k + n) → P)
  (hs : ∀ E, s E * φ _ ⟨doubleGraphOriginGenerator G i i' E, doubleGraphOriginGenerator_mem G i i' E⟩ * (s E)⁻¹ * φ _ ⟨doubleGraphTargetGenerator G i i' E, doubleGraphTargetGenerator_mem G i i' E⟩ = 1)
include hs

theorem doubleGraph_compatible_left (hw : ∀ a, ∀ d ∈ G.D a, i d ∈ doubleVertexGroup G i i' (Fin.castAdd (G.r + 1) a)) :
    G.Cmp (fn_res G i (Fin.castAdd (G.r + 1)) hw φ) (fun e => s (Fin.castAdd n (Fin.castAdd k e))) := by
  intro e
  have h := hs (Fin.castAdd n (Fin.castAdd k e))
  rw [vertex_hom_family_congr φ (v := doubleGraphEdgeOrigin G (Fin.castAdd n (Fin.castAdd k e))) (v' := Fin.castAdd (G.r + 1) (G.vo e))
      (by simp only [doubleGraphEdgeOrigin, Fin.append_left]) (doubleGraphOriginGenerator_mem G i i' _) (hw _ _ (G.hy (Sum.inl (e, false))))
      (by simp only [doubleGraphOriginGenerator, Fin.append_left]),
    vertex_hom_family_congr φ (v := doubleGraphEdgeTarget G (Fin.castAdd n (Fin.castAdd k e))) (v' := Fin.castAdd (G.r + 1) (G.vt e))
      (by simp only [doubleGraphEdgeTarget, Fin.append_left]) (doubleGraphTargetGenerator_mem G i i' _) (hw _ _ (G.hy (Sum.inl (e, true))))
      (by simp only [doubleGraphTargetGenerator, Fin.append_left, CuspidalGraphOfGroups.c])] at h
  exact h

theorem doubleGraph_compatible_right (hw : ∀ a, ∀ d ∈ G.D a, i' d ∈ doubleVertexGroup G i i' (Fin.natAdd (G.r + 1) a)) :
    G.Cmp (fn_res G i' (Fin.natAdd (G.r + 1)) hw φ) (fun e => s (Fin.castAdd n (Fin.natAdd k e))) := by
  intro e
  have h := hs (Fin.castAdd n (Fin.natAdd k e))
  rw [vertex_hom_family_congr φ (v := doubleGraphEdgeOrigin G (Fin.castAdd n (Fin.natAdd k e))) (v' := Fin.natAdd (G.r + 1) (G.vo e))
      (by simp only [doubleGraphEdgeOrigin, Fin.append_left, Fin.append_right]) (doubleGraphOriginGenerator_mem G i i' _)
      (hw _ _ (G.hy (Sum.inl (e, false)))) (by simp only [doubleGraphOriginGenerator, Fin.append_left, Fin.append_right]),
    vertex_hom_family_congr φ (v := doubleGraphEdgeTarget G (Fin.castAdd n (Fin.natAdd k e))) (v' := Fin.natAdd (G.r + 1) (G.vt e))
      (by simp only [doubleGraphEdgeTarget, Fin.append_left, Fin.append_right]) (doubleGraphTargetGenerator_mem G i i' _)
      (hw _ _ (G.hy (Sum.inl (e, true)))) (by simp only [doubleGraphTargetGenerator, Fin.append_left, Fin.append_right, CuspidalGraphOfGroups.c])] at h
  exact h

theorem doubleGraph_leg_relation (j : Fin n)
    (hL : i (G.y (Sum.inr j)) ∈ doubleVertexGroup G i i' (Fin.castAdd (G.r + 1) (G.vx (Sum.inr j))))
    (hR : i' (G.y (Sum.inr j)) ∈ doubleVertexGroup G i i' (Fin.natAdd (G.r + 1) (G.vx (Sum.inr j)))) :
    s (Fin.natAdd (k + k) j) * (φ _ ⟨_, hL⟩)⁻¹ * (s (Fin.natAdd (k + k) j))⁻¹ * φ _ ⟨_, hR⟩ = 1 := by
  have h := hs (Fin.natAdd (k + k) j)
  have e1 : φ _ ⟨doubleGraphOriginGenerator G i i' (Fin.natAdd (k + k) j), doubleGraphOriginGenerator_mem G i i' _⟩ = (φ _ ⟨_, hL⟩)⁻¹ := by
    rw [← map_inv]
    exact vertex_hom_family_congr φ (by simp only [doubleGraphEdgeOrigin, Fin.append_right]) _ (a' := (i (G.y (Sum.inr j)))⁻¹) (inv_mem hL)
      (by simp only [doubleGraphOriginGenerator, Fin.append_right])
  have e2 : φ _ ⟨doubleGraphTargetGenerator G i i' (Fin.natAdd (k + k) j), doubleGraphTargetGenerator_mem G i i' _⟩ = φ _ ⟨_, hR⟩ :=
    vertex_hom_family_congr φ (by simp only [doubleGraphEdgeTarget, Fin.append_right]) _ _ (by simp only [doubleGraphTargetGenerator, Fin.append_right])
  rw [e1, e2] at h
  exact h
end
end
end AbsoluteGrothendieck.MarkedGraphOfGroups.Fn
