import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveGroupPresentation.Statement

namespace AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
variable {G : Type} [Group G]

def nf_N (H : Subgroup G) (n : ℕ) (v : List G) : Prop :=
  ∃ (ab : List (G × G)) (Y Z : List G), 2 * ab.length + v.length + Z.length = n + 1 ∧
    (ab.map fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹).prod * Y.prod = 1 ∧
    List.Forall₂ (fun y u : G => ∃ c ∈ H, y = c * u * c⁻¹) Y v ∧
    ∀ K : Subgroup G, H ≤ K ↔ (∀ p ∈ ab, p.1 ∈ K ∧ p.2 ∈ K) ∧ (∀ y ∈ Y, y ∈ K) ∧ ∀ z ∈ Z, z ∈ K

theorem nf_nil (H : Subgroup G) (Z : List G) (h : ∀ K : Subgroup G, H ≤ K ↔ ∀ z ∈ Z, z ∈ K) :
    nf_N H Z.length [1] := by
  refine ⟨[], [1], Z, by simp; omega, by simp, ?_, fun K => ?_⟩
  · exact .cons ⟨1, H.one_mem, by simp⟩ .nil
  · simp [h K, K.one_mem]

theorem nf_mono {H H' : Subgroup G} (h : H' ≤ H) {Y v : List G}
    (hY : List.Forall₂ (fun y u : G => ∃ c ∈ H', y = c * u * c⁻¹) Y v) :
    List.Forall₂ (fun y u : G => ∃ c ∈ H, y = c * u * c⁻¹) Y v :=
  hY.imp fun _ _ ⟨c, hc, e⟩ => ⟨c, h hc, e⟩

theorem nf_free {H H' : Subgroup G} {n : ℕ} {v : List G} {t : G} (h : nf_N H' n v)
    (hH : ∀ K : Subgroup G, H ≤ K ↔ H' ≤ K ∧ t ∈ K) : nf_N H (n + 1) v := by
  obtain ⟨ab, Y, Z, h1, h2, h3, h4⟩ := h
  refine ⟨ab, Y, t :: Z, by simp; omega, h2, nf_mono ((hH H).1 le_rfl).1 h3, fun K => ?_⟩
  rw [hH, h4]
  simp only [List.forall_mem_cons]
  tauto

theorem nf_conj_iff {K : Subgroup G} {c x : G} (hc : c ∈ K) : c * x * c⁻¹ ∈ K ↔ x ∈ K := by
  rw [K.mul_mem_cancel_right (K.inv_mem hc), K.mul_mem_cancel_left hc]

theorem normalForm_add_handle {H H' : Subgroup G} {n : ℕ} {S P Q T U a b : G} (h : nf_N H' n [P * U * S * T * Q])
    (hS : S ∈ H') (hP : P ∈ H') (hQ : Q ∈ H') (hT : T ∈ H')
    (hH : ∀ K : Subgroup G, H ≤ K ↔ (H' ≤ K ∧ b ∈ K) ∧ a ∈ K) :
    nf_N H (n + 2) [S * a * P * b * Q * a⁻¹ * T * b⁻¹ * U] := by
  obtain ⟨ab, Y, Z, h1, h2, h3, h4⟩ := h
  obtain ⟨⟨hle, -⟩, -⟩ := (hH H).1 le_rfl
  cases h3 with
  | cons hy hn =>
  cases hn
  obtain ⟨c, hc, rfl⟩ := hy
  have key : ∀ K : Subgroup G, H' ≤ K →
      ((c * (P * b * Q) * c⁻¹ ∈ K ∧ c * ((T * Q)⁻¹ * a) * c⁻¹ ∈ K) ↔ b ∈ K ∧ a ∈ K) := fun K hK => by
    rw [nf_conj_iff (hK hc), nf_conj_iff (hK hc), K.mul_mem_cancel_right (hK hQ), K.mul_mem_cancel_left (hK hP),
      K.mul_mem_cancel_left (K.inv_mem (K.mul_mem (hK hT) (hK hQ)))]
  refine ⟨ab ++ [(c * (P * b * Q) * c⁻¹, c * ((T * Q)⁻¹ * a) * c⁻¹)],
    [(c * (S * T * Q)⁻¹) * (S * a * P * b * Q * a⁻¹ * T * b⁻¹ * U) * (c * (S * T * Q)⁻¹)⁻¹], Z,
    by simp at h1 ⊢; omega, ?_, ?_, fun K => ?_⟩
  · rw [← h2]
    simp only [List.map_append, List.prod_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil]
    group
  · exact .cons ⟨_, hle (H'.mul_mem hc (H'.inv_mem (H'.mul_mem (H'.mul_mem hS hT) hQ))), rfl⟩ .nil
  · have e : (c * (S * T * Q)⁻¹) * (S * a * P * b * Q * a⁻¹ * T * b⁻¹ * U) * (c * (S * T * Q)⁻¹)⁻¹ =
        (c * ((T * Q)⁻¹ * a) * c⁻¹) * (c * (P * b * Q) * c⁻¹) * (c * ((T * Q)⁻¹ * a) * c⁻¹)⁻¹ *
          (c * (P * b * Q) * c⁻¹)⁻¹ * (c * (P * U * S * T * Q) * c⁻¹) := by group
    rw [hH, e]
    simp only [List.forall_mem_append, List.forall_mem_singleton] at h4 ⊢
    constructor
    · rintro ⟨⟨hK, hb⟩, ha⟩
      obtain ⟨k1, k2, k3⟩ := (h4 K).1 hK
      obtain ⟨k4, k5⟩ := (key K hK).2 ⟨hb, ha⟩
      exact ⟨⟨k1, k4, k5⟩, K.mul_mem (K.mul_mem (K.mul_mem (K.mul_mem k5 k4) (K.inv_mem k5)) (K.inv_mem k4)) k2, k3⟩
    · rintro ⟨⟨k1, k4, k5⟩, k2, k3⟩
      rw [K.mul_mem_cancel_left (K.mul_mem (K.mul_mem (K.mul_mem k5 k4) (K.inv_mem k5)) (K.inv_mem k4))] at k2
      have hK := (h4 K).2 ⟨k1, k2, k3⟩
      obtain ⟨hb, ha⟩ := (key K hK).1 ⟨k4, k5⟩
      exact ⟨⟨hK, hb⟩, ha⟩

end AbsoluteGrothendieck.CurveGroupType.QuadraticWordNormalForm₂
