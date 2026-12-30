import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.QuadraticWordNormalForm.FamilyNormalForms

namespace AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
variable {G : Type} [Group G]

theorem nf_split {β γ : Type} {R : β → γ → Prop} (L1 L2 : List γ) (Y : List β) (h : List.Forall₂ R Y (L1 ++ L2)) :
    ∃ Y1 Y2 : List β, Y = Y1 ++ Y2 ∧ List.Forall₂ R Y1 L1 ∧ List.Forall₂ R Y2 L2 := by
  induction L1 generalizing Y with
  | nil => exact ⟨[], Y, rfl, .nil, h⟩
  | cons u L ih =>
    cases h with
    | cons h1 h2 =>
      obtain ⟨Y1, Y2, rfl, k1, k2⟩ := ih _ h2
      exact ⟨_ :: Y1, Y2, rfl, .cons h1 k1, k2⟩

theorem normalForm_succ_of_boundary_split {H H' : Subgroup G} {n : ℕ} {A1 A2 B1 B2 t : G} {L1 L2 : List G}
    (h : nf_N H' n (A2 * A1 * B2 * B1 :: (L1 ++ L2)))
    (hA1 : A1 ∈ H') (hA2 : A2 ∈ H') (hB1 : B1 ∈ H')
    (hH : ∀ K : Subgroup G, H ≤ K ↔ H' ≤ K ∧ t ∈ K) :
    nf_N H (n + 1) (A1 * t * A2 :: (L1 ++ B1 * t⁻¹ * B2 :: L2)) := by
  obtain ⟨ab, Y, Z, h1, h2, h3, h4⟩ := h
  obtain ⟨hle, -⟩ := (hH H).1 le_rfl
  cases h3 with
  | cons hy hn =>
  obtain ⟨c, hc, rfl⟩ := hy
  obtain ⟨Y1, Y2, rfl, f1, f2⟩ := nf_split _ _ _ hn
  simp only [List.forall_mem_append, List.forall_mem_cons] at h4
  have hR : Y1.prod ∈ H' := H'.list_prod_mem ((h4 H').1 le_rfl).2.1.2.1
  have e1 : (c * A2) * (A1 * t * A2) * (c * A2)⁻¹ = c * (A2 * A1 * t) * c⁻¹ := by group
  have e2 : Y1.prod⁻¹ * c * B1⁻¹ * (B1 * t⁻¹ * B2) * (Y1.prod⁻¹ * c * B1⁻¹)⁻¹ =
      Y1.prod⁻¹ * ((c * (A2 * A1 * t) * c⁻¹)⁻¹ * (c * (A2 * A1 * B2 * B1) * c⁻¹)) * Y1.prod⁻¹⁻¹ := by group
  refine ⟨ab, (c * A2) * (A1 * t * A2) * (c * A2)⁻¹ :: (Y1 ++
    Y1.prod⁻¹ * c * B1⁻¹ * (B1 * t⁻¹ * B2) * (Y1.prod⁻¹ * c * B1⁻¹)⁻¹ :: Y2), Z,
    by simp at h1 ⊢; omega, ?_, ?_, fun K => ?_⟩
  · rw [← h2]
    simp only [List.prod_append, List.prod_cons]
    group
  · exact .cons ⟨_, hle (H'.mul_mem hc hA2), rfl⟩ (List.rel_append (nf_mono hle f1)
      (.cons ⟨_, hle (H'.mul_mem (H'.mul_mem (H'.inv_mem hR) hc) (H'.inv_mem hB1)), rfl⟩ (nf_mono hle f2)))
  · rw [hH, e1, e2]
    simp only [List.forall_mem_append, List.forall_mem_cons]
    have key : H' ≤ K → (c * (A2 * A1 * t) * c⁻¹ ∈ K ↔ t ∈ K) := fun hK => by
      rw [nf_conj_iff (hK hc), K.mul_mem_cancel_left (K.mul_mem (hK hA2) (hK hA1))]
    constructor
    · rintro ⟨hK, ht⟩
      obtain ⟨k1, ⟨k2, k3, k4⟩, k5⟩ := (h4 K).1 hK
      have k6 := (key hK).2 ht
      exact ⟨k1, ⟨k6, k3, (nf_conj_iff (K.inv_mem (hK hR))).2 (K.mul_mem (K.inv_mem k6) k2), k4⟩, k5⟩
    · rintro ⟨k1, ⟨k6, k3, k2, k4⟩, k5⟩
      rw [nf_conj_iff (K.inv_mem (K.list_prod_mem k3)), K.mul_mem_cancel_left (K.inv_mem k6)] at k2
      have hK := (h4 K).2 ⟨k1, ⟨k2, k3, k4⟩, k5⟩
      exact ⟨hK, (key hK).1 k6⟩

end AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
