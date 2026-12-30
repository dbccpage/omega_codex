import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.QuadraticWordNormalForm.BoundarySplitting

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
variable {G : Type} [Group G]

def commutatorListProd (ab : List (G × G)) : G := (ab.map fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod
def isConjInSubgroup (H : Subgroup G) (y u : G) : Prop := ∃ c ∈ H, y = c * u * c⁻¹
def isSurfaceSystem (H : Subgroup G) (g : ℕ) (w : G) (v : List G) : Prop :=
  ∃ (ab : List (G × G)) (Y : List G), ab.length = g ∧ commutatorListProd ab * Y.prod = w ∧ List.Forall₂ (isConjInSubgroup H) Y v ∧
    ∀ K : Subgroup G, H ≤ K ↔ (∀ p ∈ ab, p.1 ∈ K ∧ p.2 ∈ K) ∧ ∀ y ∈ Y, y ∈ K

theorem commutatorListProd_mem {K : Subgroup G} {ab : List (G × G)} (h : ∀ p ∈ ab, p.1 ∈ K ∧ p.2 ∈ K) : commutatorListProd ab ∈ K := by
  refine K.list_prod_mem fun y hy => ?_
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hy
  exact K.mul_mem (K.mul_mem (K.mul_mem (h p hp).1 (h p hp).2) (K.inv_mem (h p hp).1)) (K.inv_mem (h p hp).2)

theorem P_app (l l' : List (G × G)) : commutatorListProd (l ++ l') = commutatorListProd l * commutatorListProd l' := by simp [commutatorListProd]

theorem commutatorListProd_map {G' : Type} [Group G'] (f : G →* G') (l : List (G × G)) :
    commutatorListProd (l.map (Prod.map f f)) = f (commutatorListProd l) := by
  simp [commutatorListProd, map_list_prod, Function.comp_def]

theorem exists_list_prod_eq_forall2_same_closure (H : Subgroup G) {v v' : List G} (h : v.Perm v') : ∀ Y : List G, List.Forall₂ (isConjInSubgroup H) Y v →
    (∀ y ∈ Y, y ∈ H) → ∃ Y' : List G, Y'.prod = Y.prod ∧ List.Forall₂ (isConjInSubgroup H) Y' v' ∧
      ∀ K : Subgroup G, (∀ y ∈ Y, y ∈ K) ↔ ∀ y ∈ Y', y ∈ K := by
  induction h with
  | nil => exact fun Y h _ => ⟨Y, rfl, h, fun _ => Iff.rfl⟩
  | cons x _ ih =>
    intro Y h hY
    cases h with
    | cons h1 h2 =>
      obtain ⟨Y', k1, k2, k3⟩ := ih _ h2 fun y hy => hY y (List.mem_cons_of_mem _ hy)
      exact ⟨_ :: Y', by simp [k1], .cons h1 k2, fun K => by simp only [List.forall_mem_cons, k3 K]⟩
  | swap x y l =>
    intro Y h hY
    cases h with
    | cons h1 h2 =>
    cases h2 with
    | cons h2 h3 =>
      rename_i y1 y2 Z
      obtain ⟨c, hc, e⟩ := h2
      have m1 : y1 ∈ H := hY _ (by simp)
      refine ⟨(y1 * y2 * y1⁻¹) :: y1 :: Z, by simp [mul_assoc], .cons ⟨y1 * c, H.mul_mem m1 hc, by rw [e]; group⟩
        (.cons h1 h3), fun K => ?_⟩
      simp only [List.forall_mem_cons]
      exact ⟨fun ⟨a, b, c⟩ => ⟨(CurveGroupType.QuadraticWordNormalForm₂.nf_conj_iff a).2 b, a, c⟩, fun ⟨b, a, c⟩ => ⟨a, (CurveGroupType.QuadraticWordNormalForm₂.nf_conj_iff a).1 b, c⟩⟩
  | trans _ _ i1 i2 =>
    intro Y h hY
    obtain ⟨Y1, k1, k2, k3⟩ := i1 Y h hY
    obtain ⟨Y2, l1, l2, l3⟩ := i2 Y1 k2 ((k3 H).1 hY)
    exact ⟨Y2, l1.trans k1, l2, fun K => (k3 K).trans (l3 K)⟩

theorem isSurfaceSystem_perm {H : Subgroup G} {g : ℕ} {w : G} {v v' : List G} (h : isSurfaceSystem H g w v) (hp : v.Perm v') :
    isSurfaceSystem H g w v' := by
  obtain ⟨ab, Y, h1, h2, h3, h4⟩ := h
  obtain ⟨Y', k1, k2, k3⟩ := exists_list_prod_eq_forall2_same_closure H hp Y h3 ((h4 H).1 le_rfl).2
  exact ⟨ab, Y', h1, k1 ▸ h2, k2, fun K => by rw [h4, k3]⟩

theorem isSurfaceSystem_map {G' : Type} [Group G'] (f : G →* G') {H : Subgroup G} {g : ℕ} {w : G} {v : List G}
    (h : isSurfaceSystem H g w v) : isSurfaceSystem (H.map f) g (f w) (v.map f) := by
  obtain ⟨ab, Y, h1, h2, h3, h4⟩ := h
  refine ⟨ab.map (Prod.map f f), Y.map f, by simpa using h1, by rw [commutatorListProd_map, ← map_list_prod, ← map_mul, h2], ?_,
    fun K => ?_⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact h3.imp fun _ _ ⟨c, hc, e⟩ => ⟨f c, ⟨c, hc, rfl⟩, by simp [e]⟩
  · rw [Subgroup.map_le_iff_le_comap, h4]
    simp only [List.forall_mem_map, Subgroup.mem_comap, Prod.map_fst, Prod.map_snd]

theorem isSurfaceSystem_boundary_mem {H : Subgroup G} {g : ℕ} {w : G} {v : List G} (h : isSurfaceSystem H g w v) : ∀ u ∈ v, u ∈ H := by
  obtain ⟨ab, Y, -, -, h3, h4⟩ := h
  have h5 := ((h4 H).1 le_rfl).2
  clear h4
  induction h3 with
  | nil => simp
  | cons h1 _ ih =>
    obtain ⟨c, hc, rfl⟩ := h1
    simp only [List.forall_mem_cons] at h5 ⊢
    exact ⟨(CurveGroupType.QuadraticWordNormalForm₂.nf_conj_iff hc).1 h5.1, ih h5.2⟩

end AbsoluteGrothendieck.NodalCurveGraphOfGroups
