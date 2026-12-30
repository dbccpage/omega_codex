import Mathlib

open scoped Classical

namespace GeneralLinearForms.Proofs₂.HeckeDoubleCosetCommutation

section pure
variable {G : Type} [Group G] (K : Subgroup G)

abbrev O (t : G) : Set (G ⧸ K) := MulAction.orbit K (t : G ⧸ K)

theorem mem_O (t x : G) : (x : G ⧸ K) ∈ O K t ↔ ∃ k ∈ K, ∃ k' ∈ K, x = k * t * k' := by
  constructor
  · rintro ⟨k, hk⟩
    have h : (((k : G) * t : G) : G ⧸ K) = (x : G ⧸ K) := hk
    rw [QuotientGroup.eq] at h
    exact ⟨k, k.2, _, h, by group⟩
  · rintro ⟨k, hk, k', hk', rfl⟩
    refine ⟨⟨k, hk⟩, ?_⟩
    show (((k : G) * t : G) : G ⧸ K) = _
    exact (QuotientGroup.mk_mul_of_mem _ hk').symm

theorem O_mul {t x : G} (h : (x : G ⧸ K) ∈ O K t) {k k' : G} (hk : k ∈ K) (hk' : k' ∈ K) :
    ((k * x * k' : G) : G ⧸ K) ∈ O K t := by
  obtain ⟨a, ha, b, hb, rfl⟩ := (mem_O K t x).1 h
  exact (mem_O K t _).2 ⟨k * a, K.mul_mem hk ha, b * k', K.mul_mem hb hk', by group⟩

theorem smul_out (x : G) (c : G ⧸ K) : x • c = ((x * c.out : G) : G ⧸ K) := by
  conv_lhs => rw [← QuotientGroup.out_eq' c]
  rfl

noncomputable def P (s t : G) (hs : (O K s).Finite) (ht : (O K t).Finite) : Finset ((G ⧸ K) × (G ⧸ K)) :=
  (hs.toFinset ×ˢ ht.toFinset).image fun p => (p.1, p.1.out • p.2)

theorem mem_P (s t : G) (hs : (O K s).Finite) (ht : (O K t).Finite) (a c : G ⧸ K) :
    (a, c) ∈ P K s t hs ht ↔ a ∈ O K s ∧ ((a.out⁻¹ * c.out : G) : G ⧸ K) ∈ O K t := by
  simp only [P, Finset.mem_image, Finset.mem_product, Set.Finite.mem_toFinset, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨a', b, ⟨h1, h2⟩, rfl, rfl⟩
    refine ⟨h1, ?_⟩
    rw [← smul_out, inv_smul_smul]; exact h2
  · rintro ⟨h1, h2⟩
    refine ⟨a, _, ⟨h1, h2⟩, rfl, ?_⟩
    rw [← smul_out, smul_inv_smul]

theorem sum_P (s t : G) (hs : (O K s).Finite) (ht : (O K t).Finite) (ψ : G → ℂ) (hψ : ∀ g, ∀ k ∈ K, ψ (g * k) = ψ g) :
    ∑ᶠ a ∈ O K s, ∑ᶠ b ∈ O K t, ψ (a.out * b.out) = ∑ p ∈ P K s t hs ht, ψ p.2.out := by
  rw [finsum_mem_eq_finite_toFinset_sum _ hs]
  simp only [finsum_mem_eq_finite_toFinset_sum _ ht]
  rw [← Finset.sum_product', P, Finset.sum_image]
  · refine Finset.sum_congr rfl fun p _ => ?_
    rw [smul_out]
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (p.1.out * p.2.out)
    rw [hk, hψ _ _ k.2]
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    obtain ⟨rfl, h2⟩ := Prod.mk.inj h
    exact Prod.ext rfl (smul_left_cancel _ h2)

theorem comm_pure (τ : G →* G) (hi : ∀ x, τ (τ x) = x) (hK : ∀ k ∈ K, τ k ∈ K)
    (hc : ∀ z, ∃ a ∈ K, ∃ b ∈ K, τ z = a * z⁻¹ * b) (s t : G) (hs : (O K s).Finite) (ht : (O K t).Finite)
    (ψ : G → ℂ) (hψ : ∀ g, ∀ k ∈ K, ψ (g * k) = ψ g) :
    ∑ᶠ a ∈ O K s, ∑ᶠ b ∈ O K t, ψ (a.out * b.out) = ∑ᶠ a ∈ O K t, ∑ᶠ b ∈ O K s, ψ (a.out * b.out) := by
  rw [sum_P K s t hs ht ψ hψ, sum_P K t s ht hs ψ hψ]
  have hc' : ∀ z, ∃ b ∈ K, ∃ a ∈ K, τ z⁻¹ = a * z * b := fun z => by
    obtain ⟨a, ha, b, hb, e⟩ := hc z⁻¹
    exact ⟨b, hb, a, ha, by rw [e, inv_inv]⟩
  choose β hβ hβ' using hc'
  let F : (G ⧸ K) × (G ⧸ K) → (G ⧸ K) × (G ⧸ K) := fun p => (((p.2.out * β p.2.out * τ p.1.out : G) : G ⧸ K), p.2)
  have hinj : Function.Injective F := by
    rintro ⟨a, c⟩ ⟨a', c'⟩ h
    obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    rw [QuotientGroup.eq] at h1
    have h2 : τ (a.out⁻¹ * a'.out) ∈ K := by
      rw [map_mul, map_inv]; convert h1 using 1; group
    have h3 := hK _ h2
    rw [hi, ← QuotientGroup.eq, QuotientGroup.out_eq', QuotientGroup.out_eq'] at h3
    rw [h3]
  have hmap : ∀ s t hs ht, ∀ p ∈ P K s t hs ht, F p ∈ P K t s ht hs := by
    rintro s t hs ht ⟨a, c⟩ hp
    obtain ⟨h1, h2⟩ := (mem_P K s t hs ht a c).1 hp
    rw [← QuotientGroup.out_eq' a] at h1
    refine (mem_P K t s ht hs _ _).2 ⟨?_, ?_⟩
    · obtain ⟨a0, ha0, e0⟩ := hβ' c.out
      obtain ⟨a1, ha1, b1, hb1, e1⟩ := hc (c.out⁻¹ * a.out)
      have : c.out * β c.out * τ a.out = (a0⁻¹ * a1) * (a.out⁻¹ * c.out) * b1 := by
        have : c.out * β c.out = a0⁻¹ * τ c.out⁻¹ := by rw [e0]; group
        rw [this, mul_assoc, ← map_mul, e1]; group
      rw [this]
      exact O_mul K h2 (K.mul_mem (K.inv_mem ha0) ha1) hb1
    · obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (c.out * β c.out * τ a.out)
      obtain ⟨a2, ha2, b2, hb2, e2⟩ := hc a.out⁻¹
      rw [inv_inv] at e2
      have : (Quotient.out ((c.out * β c.out * τ a.out : G) : G ⧸ K))⁻¹ * c.out
          = ((k : G)⁻¹ * a2) * a.out * (b2 * (β c.out)⁻¹) := by
        rw [hk]
        have : (τ a.out)⁻¹ = a2 * a.out * b2 := by rw [← map_inv, e2]
        simp only [mul_inv_rev, this]; group
      show (((Quotient.out ((c.out * β c.out * τ a.out : G) : G ⧸ K))⁻¹ * c.out : G) : G ⧸ K) ∈ _
      rw [this]
      exact O_mul K h1 (K.mul_mem (K.inv_mem k.2) ha2) (K.mul_mem hb2 (K.inv_mem (hβ _)))
  have hle : ∀ s t hs ht, (P K s t hs ht).card ≤ (P K t s ht hs).card := fun s t hs ht =>
    Finset.card_le_card_of_injOn F (hmap s t hs ht) hinj.injOn
  have himg : (P K s t hs ht).image F = P K t s ht hs := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨p', hp', rfl⟩ := Finset.mem_image.1 hp
      exact hmap _ _ _ _ _ hp'
    · rw [Finset.card_image_of_injective _ hinj]; exact hle _ _ _ _
  rw [← himg, Finset.sum_image hinj.injOn]

theorem inv_pure (t : G) (ψ : G → ℂ) (hψ : ∀ g, ∀ k ∈ K, ψ (g * k) = ψ g) (x : G) (hx : x ∈ K) :
    ∑ᶠ a ∈ O K t, ψ (x * a.out) = ∑ᶠ a ∈ O K t, ψ a.out := by
  have hb : Set.BijOn (fun a : G ⧸ K => x • a) (O K t) (O K t) := by
    refine ⟨?_, (MulAction.injective x).injOn, ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact ⟨⟨x, hx⟩ * k, mul_smul _ _ _⟩
    · rintro _ ⟨k, rfl⟩
      refine ⟨(⟨x, hx⟩ : K)⁻¹ • k • (t : G ⧸ K), ⟨(⟨x, hx⟩ : K)⁻¹ * k, mul_smul _ _ _⟩, ?_⟩
      exact smul_inv_smul (⟨x, hx⟩ : K) (k • (t : G ⧸ K))
  refine finsum_mem_eq_of_bijOn _ hb fun a _ => ?_
  show _ = ψ (Quotient.out (x • a))
  rw [smul_out]
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul K (x * a.out)
  rw [hk, hψ _ _ k.2]

end pure
end GeneralLinearForms.Proofs₂.HeckeDoubleCosetCommutation
