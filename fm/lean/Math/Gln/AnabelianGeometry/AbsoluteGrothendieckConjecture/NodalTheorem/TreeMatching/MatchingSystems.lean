import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalTheorem.TreeMatching.ProcyclicSubgroups

namespace AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion
open AbsoluteGrothendieck.MarkedGraphOfGroups (GraphFlag flip CuspidalGraphOfGroups ExtensionNormaliser E1 VertexStabiliser₂ inc prj)
open AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal (PreAll FreeAll InAll IsCompatiblePrimitiveRootSystem₃ NuA IsGaloisTowerRamifiedAtCusps Mal IsOpenNormalInExtension Quo MkAll IsQuotE)
open AbsoluteGrothendieck.L0 (Qb)
noncomputable section

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {k n : ℕ} (G : CuspidalGraphOfGroups F k n)

def isUnitPowerOfCuspsAt (v : Fin (G.r + 1)) (u : GraphFlag k n → F) : Prop :=
  ∃ Y : Fin (G.nv v) → G.D v, Cyc Y = Cyc (G.z v : Fin (G.nv v) → G.D v) ∧
    ∀ j : Fin (G.nv v), (Y j : F) = u (G.ev v j).1

def edgePrescribedValue : GraphFlag k n → F → F
  | Sum.inl (e, true), a => (G.t e * a * (G.t e)⁻¹)⁻¹
  | Sum.inl (e, false), a => (G.t e)⁻¹ * a⁻¹ * G.t e
  | Sum.inr _, a => a

theorem flagGenerator_ev (v : Fin (G.r + 1)) (j : Fin (G.nv v)) : zb G (G.ev v j).1 = G.z v j := by
  have : ∀ (b : GraphFlag k n) (h : G.vx b = v), zb G b = G.z v ((G.ev v).symm ⟨b, h⟩) := by
    intro b h; subst h; rfl
  rw [this _ (G.ev v j).2]
  simp

theorem procyclic_coord_eq_of_eq (v : Fin (G.r + 1)) {Y Z : Fin (G.nv v) → G.D v} (h : Cyc Y = Cyc Z) (j : Fin (G.nv v)) :
    Cyc (Y j : F) = Cyc (Z j : F) :=
  procyclic_map_eq_of_eq ((G.D v).subtype.comp (Pi.evalMonoidHom (fun _ : Fin (G.nv v) => G.D v) j))
    (continuous_subtype_val.comp (continuous_apply j)) h

variable {G}
theorem good_cyc {u : GraphFlag k n → F} (h : ∀ v : Fin (G.r + 1), isUnitPowerOfCuspsAt G v u) (b : GraphFlag k n) :
    Cyc (u b) = Cyc (zb G b) := by
  obtain ⟨Y, h1, h2⟩ := h (G.vx b)
  have := procyclic_coord_eq_of_eq G _ h1 ((G.ev (G.vx b)).symm ⟨b, rfl⟩)
  rwa [h2, Equiv.apply_symm_apply] at this

theorem mem_vertexGroup_of_isUnitPowerOfCuspsAt {u : GraphFlag k n → F} (h : ∀ v : Fin (G.r + 1), isUnitPowerOfCuspsAt G v u) (b : GraphFlag k n) :
    u b ∈ G.D (G.vx b) := by
  obtain ⟨Y, -, h2⟩ := h (G.vx b)
  have := (Y ((G.ev (G.vx b)).symm ⟨b, rfl⟩)).2
  rwa [h2, Equiv.apply_symm_apply] at this

theorem W_cyc (he : ∀ e : Fin k, Cyc (zb G (Sum.inl (e, true))) =
    Cyc (G.t e * zb G (Sum.inl (e, false)) * (G.t e)⁻¹)) (b : GraphFlag k n) {a : F}
    (ha : Cyc a = Cyc (zb G (flip b))) : Cyc (edgePrescribedValue G b a) = Cyc (zb G b) := by
  rcases b with ⟨e, _ | _⟩ | j
  · have h1 := procyclic_conj_eq_of_eq (G.t e)⁻¹ (((procyclic_inv₂ a).trans ha).trans (he e))
    rw [inv_inv, show (G.t e)⁻¹ * (G.t e * zb G (Sum.inl (e, false)) * (G.t e)⁻¹) * G.t e =
      zb G (Sum.inl (e, false)) by group] at h1
    exact h1
  · exact (procyclic_inv₂ _).trans ((procyclic_conj_eq_of_eq (G.t e) ha).trans (he e).symm)
  · exact ha

variable [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
theorem exists_unitPowerOfCusps_with_value (hL : Lift_Cut) (v : Fin (G.r + 1)) (hD : IsClosed (G.D v : Set F)) (b : GraphFlag k n) (hb : G.vx b = v)
    {w : F} (hw : Cyc w = Cyc (zb G b)) : ∃ u : GraphFlag k n → F, isUnitPowerOfCuspsAt G v u ∧ u b = w := by
  subst hb
  haveI : CompactSpace (G.D (G.vx b)) := isCompact_iff_compactSpace.1 hD.isCompact
  obtain ⟨Y, h1, h2⟩ := hL (Fin (G.nv (G.vx b)) → G.D (G.vx b)) F
    ((G.D (G.vx b)).subtype.comp (Pi.evalMonoidHom (fun _ : Fin (G.nv (G.vx b)) => G.D (G.vx b))
      ((G.ev (G.vx b)).symm ⟨b, rfl⟩))) (G.z (G.vx b)) w (continuous_subtype_val.comp (continuous_apply _)) hw
  refine ⟨fun c => if h : G.vx c = G.vx b then (Y ((G.ev (G.vx b)).symm ⟨c, h⟩) : F) else 1, ⟨Y, h1, fun j => ?_⟩, ?_⟩
  · simp only [dif_pos (G.ev (G.vx b) j).2]
    simp
  · simp only [dif_pos]
    exact h2

theorem exists_system_matching_along_tree (hL : Lift_Cut) (hD : ∀ v : Fin (G.r + 1), IsClosed (G.D v : Set F))
    (he : ∀ e : Fin k, Cyc (zb G (Sum.inl (e, true))) = Cyc (G.t e * zb G (Sum.inl (e, false)) * (G.t e)⁻¹))
    {j0 : Fin n} {b0 : Fin (G.r + 1) → GraphFlag k n} {ht : Fin (G.r + 1) → ℕ} (hR : Root G j0 b0 ht) {w : F}
    (hw : Cyc w = Cyc (zb G (Sum.inr j0))) :
    ∃ u : GraphFlag k n → F, (∀ v : Fin (G.r + 1), isUnitPowerOfCuspsAt G v u) ∧ u (Sum.inr j0) = w ∧ ∀ e : Fin k, IsTreeEdge G b0 e →
      G.t e * u (Sum.inl (e, false)) * (G.t e)⁻¹ * u (Sum.inl (e, true)) = 1 := by
  obtain ⟨h1, h2, h3⟩ := hR
  obtain ⟨u, hu, hv⟩ := exists_values_by_height_recursion G.vx ht b0 h1 (isUnitPowerOfCuspsAt G)
    (fun v u => if v = G.vx (Sum.inr j0) then w else edgePrescribedValue G (b0 v) (u (flip (b0 v))))
    (fun v u u' h ⟨Y, y1, y2⟩ => ⟨Y, y1, fun j => (y2 j).trans (h _ (G.ev v j).2)⟩)
    (fun v u u' h => by
      by_cases hv : v = G.vx (Sum.inr j0)
      · simp only [if_pos hv]
      · simp only [if_neg hv]
        rw [h _ (h3 v hv)])
    (zb G) (fun v => ⟨G.z v, rfl, fun j => (flagGenerator_ev G v j).symm⟩)
    (fun v u hu => exists_unitPowerOfCusps_with_value hL v (hD v) (b0 v) (h1 v) (by
      by_cases hv : v = G.vx (Sum.inr j0)
      · simp only [if_pos hv]
        rw [hv, h2]; exact hw
      · simp only [if_neg hv]
        exact W_cyc he _ (good_cyc hu _)))
  refine ⟨u, hu, ?_, ?_⟩
  · have := hv (G.vx (Sum.inr j0))
    rwa [if_pos rfl, h2] at this
  · rintro e ⟨v, s, hs⟩
    have hne : v ≠ G.vx (Sum.inr j0) := by
      rintro rfl
      rw [h2] at hs
      cases hs
    have := hv v
    rw [if_neg hne, hs] at this
    cases s
    · have h4 : u (Sum.inl (e, false)) = (G.t e)⁻¹ * (u (Sum.inl (e, true)))⁻¹ * G.t e := this
      rw [h4]; group
    · have h4 : u (Sum.inl (e, true)) = (G.t e * u (Sum.inl (e, false)) * (G.t e)⁻¹)⁻¹ := this
      rw [h4]; group
end

end
end AbsoluteGrothendieck.ProfiniteNodalTheorem.TreeMatching
