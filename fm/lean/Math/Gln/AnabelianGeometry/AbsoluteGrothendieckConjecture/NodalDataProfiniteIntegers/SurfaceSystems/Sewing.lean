import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataProfiniteIntegers.SurfaceSystems.Basic

namespace AbsoluteGrothendieck.NodalCurveGraphOfGroups
open AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂ (nf_conj_iff)
variable {G : Type} [Group G]

theorem forall2_isConjInSubgroup_mono {H H' : Subgroup G} (h : H' ≤ H) {Y v : List G} (hY : List.Forall₂ (isConjInSubgroup H') Y v) :
    List.Forall₂ (isConjInSubgroup H) Y v := hY.imp fun _ _ ⟨c, hc, e⟩ => ⟨c, h hc, e⟩

theorem isSurfaceSystem_conj {H : Subgroup G} {g : ℕ} {w d : G} {v : List G} (h : isSurfaceSystem H g w v) (hd : d ∈ H) :
    isSurfaceSystem H g (d * w * d⁻¹) v := by
  obtain ⟨ab, Y, h1, h2, h3, h4⟩ := h
  let f : G →* G := (MulAut.conj d).toMonoidHom
  have hf : ∀ y : G, f y = d * y * d⁻¹ := fun _ => rfl
  refine ⟨ab.map (Prod.map f f), Y.map f, by simpa using h1, by rw [commutatorListProd_map, ← map_list_prod, ← map_mul, h2, hf], ?_,
    fun K => ?_⟩
  · rw [List.forall₂_map_left_iff]
    exact h3.imp fun _ _ ⟨c, hc, e⟩ => ⟨d * c, H.mul_mem hd hc, by rw [hf, e]; group⟩
  · have e : ((∀ p ∈ ab.map (Prod.map f f), p.1 ∈ K ∧ p.2 ∈ K) ∧ ∀ y ∈ Y.map f, y ∈ K) ↔ H ≤ K.comap f := by
      rw [h4]
      simp only [List.forall_mem_map, Subgroup.mem_comap, Prod.map_fst, Prod.map_snd]
    rw [e]
    refine ⟨fun hK x hx => (nf_conj_iff (hK hd)).2 (hK hx), fun hK x hx => ?_⟩
    have := hK ((nf_conj_iff (H.inv_mem hd)).2 hx)
    rw [Subgroup.mem_comap, hf] at this
    simpa [mul_assoc] using this

theorem isSurfaceSystem_of_cons {H : Subgroup G} {g : ℕ} {u : G} {v : List G} (h : isSurfaceSystem H g 1 (u :: v)) : isSurfaceSystem H g u⁻¹ v := by
  obtain ⟨ab, Y, h1, h2, h3, h4⟩ := h
  cases h3 with
  | cons k1 k2 =>
  rename_i y Z
  obtain ⟨c, hc, rfl⟩ := k1
  simp only [List.forall_mem_cons, List.prod_cons] at h2 h4
  have hZ : Z.prod ∈ H := H.list_prod_mem ((h4 H).1 le_rfl).2.2
  have e : c * u * c⁻¹ = (commutatorListProd ab)⁻¹ * Z.prod⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left h2]; group
  have h5 : isSurfaceSystem H g (commutatorListProd ab * Z.prod) v := ⟨ab, Z, h1, rfl, k2, fun K => by
    rw [h4, e]
    exact ⟨fun ⟨a, _, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ =>
      ⟨a, K.mul_mem (K.inv_mem (commutatorListProd_mem a)) (K.inv_mem (K.list_prod_mem b)), b⟩⟩⟩
  have h6 := isSurfaceSystem_conj h5 (H.mul_mem (H.inv_mem hc) hZ)
  convert h6 using 1
  rw [eq_inv_of_mul_eq_one_left h2]; group

theorem isSurfaceSystem_append {H H' : Subgroup G} {g g' : ℕ} {w w' : G} {v v' : List G} (h : isSurfaceSystem H g w v) (h' : isSurfaceSystem H' g' w' v') :
    isSurfaceSystem (H ⊔ H') (g + g') (w * w') (v ++ v') := by
  obtain ⟨ab, Y, h1, h2, h3, h4⟩ := h
  obtain ⟨ab', Y', h1', h2', h3', h4'⟩ := h'
  let f : G →* G := (MulAut.conj Y.prod).toMonoidHom
  have hf : ∀ y : G, f y = Y.prod * y * Y.prod⁻¹ := fun _ => rfl
  refine ⟨ab ++ ab'.map (Prod.map f f), Y ++ Y', by simp [h1, h1'], ?_,
    List.rel_append (forall2_isConjInSubgroup_mono le_sup_left h3) (forall2_isConjInSubgroup_mono le_sup_right h3'), fun K => ?_⟩
  · rw [P_app, commutatorListProd_map, hf, List.prod_append, ← h2, ← h2']; group
  · rw [sup_le_iff, h4, h4']
    simp only [List.forall_mem_append, List.forall_mem_map, Prod.map_fst, Prod.map_snd, hf]
    constructor
    · rintro ⟨⟨a, b⟩, c, d⟩
      have := K.list_prod_mem b
      exact ⟨⟨a, fun p hp => ⟨(nf_conj_iff this).2 (c p hp).1, (nf_conj_iff this).2 (c p hp).2⟩⟩, b, d⟩
    · rintro ⟨⟨a, c⟩, b, d⟩
      have := K.list_prod_mem b
      exact ⟨⟨a, b⟩, fun p hp => ⟨(nf_conj_iff this).1 (c p hp).1, (nf_conj_iff this).1 (c p hp).2⟩, d⟩

theorem isSurfaceSystem_add_handle {H : Subgroup G} {g : ℕ} {u t : G} {v : List G} (h : isSurfaceSystem H g 1 (u :: t * u⁻¹ * t⁻¹ :: v)) :
    isSurfaceSystem (H ⊔ Subgroup.zpowers t) (g + 1) 1 v := by
  obtain ⟨ab, Y, h1, h2, h3, h4⟩ := h
  cases h3 with
  | cons k1 k2 =>
  cases k2 with
  | cons k2 k3 =>
  rename_i y y' Z
  obtain ⟨c, hc, rfl⟩ := k1
  obtain ⟨c', hc', rfl⟩ := k2
  simp only [List.forall_mem_cons, List.prod_cons] at h2 h4
  have e : c' * (t * u⁻¹ * t⁻¹) * c'⁻¹ = (c' * t * c⁻¹) * (c * u * c⁻¹)⁻¹ * (c' * t * c⁻¹)⁻¹ := by group
  refine ⟨ab ++ [(c * u * c⁻¹, c' * t * c⁻¹)], Z, by simp [h1], ?_, forall2_isConjInSubgroup_mono le_sup_left k3, fun K => ?_⟩
  · rw [← h2, P_app]
    simp only [commutatorListProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    group
  · rw [sup_le_iff, Subgroup.zpowers_le]
    simp only [List.forall_mem_append, List.forall_mem_singleton]
    have key : H ≤ K → (c' * t * c⁻¹ ∈ K ↔ t ∈ K) := fun hK => by
      rw [K.mul_mem_cancel_right (K.inv_mem (hK hc)), K.mul_mem_cancel_left (hK hc')]
    constructor
    · rintro ⟨hK, ht⟩
      obtain ⟨a, b, -, d⟩ := (h4 K).1 hK
      exact ⟨⟨a, b, (key hK).2 ht⟩, d⟩
    · rintro ⟨⟨a, b, b'⟩, d⟩
      have hK := (h4 K).2 ⟨a, b, e ▸ (nf_conj_iff b').2 (K.inv_mem b), d⟩
      exact ⟨hK, (key hK).1 b'⟩

theorem surfaceSystem_sew_sup {H H' : Subgroup G} {g g' : ℕ} {u : G} {v v' : List G} (h : isSurfaceSystem H g 1 (u :: v))
    (h' : isSurfaceSystem H' g' 1 (u⁻¹ :: v')) : isSurfaceSystem (H ⊔ H') (g + g') 1 (v ++ v') := by
  simpa using isSurfaceSystem_append (isSurfaceSystem_of_cons h) (isSurfaceSystem_of_cons h')

end AbsoluteGrothendieck.NodalCurveGraphOfGroups
