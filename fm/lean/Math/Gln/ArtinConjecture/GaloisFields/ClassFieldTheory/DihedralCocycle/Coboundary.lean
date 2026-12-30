import Mathlib
set_option autoImplicit false

namespace ArtinGaloisProofs.DihedralFieldConstruction

variable {G : Type} [Group G] {p : ℕ} [Fact p.Prime]

noncomputable def ext (ω : G → ℤ) (s : G) (ξ : G → ZMod p) (g : G) : ZMod p :=
  if ω g = 1 then ξ g else ξ (g * s⁻¹)

theorem two_ne (hp : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h
  have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
  rw [ZMod.natCast_eq_zero_iff] at this
  exact hp ((Nat.prime_dvd_prime_iff_eq (Fact.out : p.Prime) Nat.prime_two).1 this)

theorem ext_cocycle (hp : p ≠ 2) (H : Subgroup G) (ω : G → ℤ) (s : G) (ξ : G → ZMod p)
    (hω : ∀ a ∈ H, ∀ b ∈ H, ω (a * b) = ω a * ω b) (hv : ∀ a ∈ H, ω a = 1 ∨ ω a = -1)
    (hs : s ∈ H) (hs1 : ω s = -1)
    (hξ : ∀ a ∈ H, ∀ b ∈ H, ω a = 1 → ω b = 1 → ξ (a * b) = ξ a + ξ b)
    (he : ∀ h ∈ H, ω h = 1 → ξ (s * h * s⁻¹) = -ξ h) :
    ∀ a ∈ H, ∀ b ∈ H, ext ω s ξ (a * b) = ext ω s ξ a + ((ω a : ℤ) : ZMod p) * ext ω s ξ b := by
  have hsi : s⁻¹ ∈ H := inv_mem hs
  have hωsi : ω s⁻¹ = -1 := by
    have h1 := hω s hs s⁻¹ hsi
    rw [mul_inv_cancel] at h1
    have h0 : ω 1 = 1 := by
      have := hω 1 (one_mem _) 1 (one_mem _)
      rw [one_mul] at this
      rcases hv 1 (one_mem _) with h | h
      · exact h
      · rw [h] at this; norm_num at this
    rw [h0, hs1] at h1; omega
  have hss : ω (s * s) = 1 := by rw [hω s hs s hs, hs1]; norm_num
  have hξss : ξ (s * s) = 0 := by
    have h1 := he (s * s) (mul_mem hs hs) hss
    have h2 : s * (s * s) * s⁻¹ = s * s := by group
    rw [h2] at h1
    have h3 : (2 : ZMod p) * ξ (s * s) = 0 := by linear_combination h1
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (two_ne hp)
    · exact h
  intro a ha b hb
  have hab := hω a ha b hb
  unfold ext
  rcases hv a ha with h1 | h1 <;> rcases hv b hb with h2 | h2
  · rw [if_pos h1, if_pos h2, if_pos (by rw [hab, h1, h2]; norm_num), h1]
    simp [hξ a ha b hb h1 h2]
  · have hb' : ω (b * s⁻¹) = 1 := by rw [hω b hb _ hsi, h2, hωsi]; norm_num
    rw [if_neg (by rw [hab, h1, h2]; norm_num), if_pos h1, if_neg (by rw [h2]; norm_num), h1, mul_assoc]
    simp [hξ a ha _ (mul_mem hb hsi) h1 hb']
  · have ha' : ω (a * s⁻¹) = 1 := by rw [hω a ha _ hsi, h1, hωsi]; norm_num
    have hc : ω (s * b * s⁻¹) = 1 := by
      rw [hω _ (mul_mem hs hb) _ hsi, hω s hs b hb, hs1, h2, hωsi]; norm_num
    rw [if_neg (by rw [hab, h1, h2]; norm_num), if_neg (by rw [h1]; norm_num), if_pos h2, h1]
    have e : a * b * s⁻¹ = (a * s⁻¹) * (s * b * s⁻¹) := by group
    rw [e, hξ _ (mul_mem ha hsi) _ (mul_mem (mul_mem hs hb) hsi) ha' hc, he b hb h2]
    push_cast; ring
  · have ha' : ω (a * s⁻¹) = 1 := by rw [hω a ha _ hsi, h1, hωsi]; norm_num
    have hb' : ω (b * s⁻¹) = 1 := by rw [hω b hb _ hsi, h2, hωsi]; norm_num
    have hc : ω (s * (b * s⁻¹) * s⁻¹) = 1 := by
      rw [hω _ (mul_mem hs (mul_mem hb hsi)) _ hsi, hω s hs _ (mul_mem hb hsi), hs1, hb', hωsi]; norm_num
    rw [if_pos (by rw [hab, h1, h2]; norm_num), if_neg (by rw [h1]; norm_num), if_neg (by rw [h2]; norm_num), h1]
    have e : a * b = (a * s⁻¹) * ((s * (b * s⁻¹) * s⁻¹) * (s * s)) := by group
    have m1 : s * (b * s⁻¹) * s⁻¹ ∈ H := mul_mem (mul_mem hs (mul_mem hb hsi)) hsi
    rw [e, hξ _ (mul_mem ha hsi) _ (mul_mem m1 (mul_mem hs hs)) ha' (by rw [hω _ m1 _ (mul_mem hs hs), hc, hss]; norm_num),
      hξ _ m1 _ (mul_mem hs hs) hc hss, he _ (mul_mem hb hsi) hb', hξss]
    push_cast; ring

theorem ext_of (ω : G → ℤ) (s : G) (ξ : G → ZMod p) (g : G) (h : ω g = 1) : ext ω s ξ g = ξ g := by
  simp [ext, h]

theorem ext_mul_eq_add_mul (hp : p ≠ 2) (H : Subgroup G) (ω : G → ℤ) (s : G) (ξ : G → ZMod p)
    (hω : ∀ a ∈ H, ∀ b ∈ H, ω (a * b) = ω a * ω b) (hv : ∀ a ∈ H, ω a = 1 ∨ ω a = -1)
    (hs : s ∈ H) (hs1 : ω s = -1 ∨ ∀ a ∈ H, ω a = 1)
    (hξ : ∀ a ∈ H, ∀ b ∈ H, ω a = 1 → ω b = 1 → ξ (a * b) = ξ a + ξ b)
    (he : ∀ h ∈ H, ω h = 1 → ξ (s * h * s⁻¹) = ((ω s : ℤ) : ZMod p) * ξ h) :
    ∀ a ∈ H, ∀ b ∈ H, ext ω s ξ (a * b) = ext ω s ξ a + ((ω a : ℤ) : ZMod p) * ext ω s ξ b := by
  rcases hs1 with h | h
  · refine ext_cocycle hp H ω s ξ hω hv hs h hξ fun x hx hx1 => ?_
    rw [he x hx hx1, h]; push_cast; ring
  · intro a ha b hb
    rw [ext_of ω s ξ _ (h _ (mul_mem ha hb)), ext_of ω s ξ _ (h a ha), ext_of ω s ξ _ (h b hb), h a ha,
      hξ a ha b hb (h a ha) (h b hb)]
    push_cast; ring

theorem cocycle_conj₅ (H : Subgroup G) (ω : G → ℤ) (c : G → ZMod p)
    (hω : ∀ a ∈ H, ∀ b ∈ H, ω (a * b) = ω a * ω b) (hv : ∀ a ∈ H, ω a = 1 ∨ ω a = -1)
    (hc : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + ((ω a : ℤ) : ZMod p) * c b)
    {t h : G} (ht : t ∈ H) (hh : h ∈ H) (hh1 : ω h = 1) :
    c (t * h * t⁻¹) = ((ω t : ℤ) : ZMod p) * c h := by
  have h1 : c 1 = 0 := by
    have := hc 1 (one_mem _) 1 (one_mem _)
    have h0 : ω 1 = 1 := by
      have := hω 1 (one_mem _) 1 (one_mem _)
      rw [one_mul] at this
      rcases hv 1 (one_mem _) with e | e
      · exact e
      · rw [e] at this; norm_num at this
    rw [one_mul, h0] at this; simpa using this
  have h2 := hc t ht t⁻¹ (inv_mem ht)
  rw [mul_inv_cancel, h1] at h2
  have h3 := hc t ht (h * t⁻¹) (mul_mem hh (inv_mem ht))
  have h4 := hc h hh t⁻¹ (inv_mem ht)
  rw [← mul_assoc] at h3
  rw [h3, h4, hh1]; push_cast; linear_combination -h2

theorem cob (hp : p ≠ 2) (H D : Subgroup G) (ω : G → ℤ) (c : G → ZMod p)
    (hω : ∀ a ∈ H, ∀ b ∈ H, ω (a * b) = ω a * ω b) (hv : ∀ a ∈ H, ω a = 1 ∨ ω a = -1)
    (hc : ∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + ((ω a : ℤ) : ZMod p) * c b)
    (hz : ∀ g ∈ D ⊓ H, ω g = 1 → c g = 0) :
    ∃ m : ZMod p, ∀ g ∈ D ⊓ H, c g = ((ω g : ℤ) : ZMod p) * m - m := by
  by_cases hall : ∀ g ∈ D ⊓ H, ω g = 1
  · exact ⟨0, fun g hg => by rw [hz g hg (hall g hg)]; simp⟩
  · push_neg at hall
    obtain ⟨g₁, hg₁, hne⟩ := hall
    have h1 : ω g₁ = -1 := (hv g₁ hg₁.2).resolve_left hne
    have h2 := two_ne hp (p := p)
    refine ⟨-(c g₁) / 2, fun g hg => ?_⟩
    rcases hv g hg.2 with e | e
    · rw [hz g hg e, e]; simp
    · have hm : g₁⁻¹ * g ∈ D ⊓ H := mul_mem (inv_mem hg₁) hg
      have he : ω (g₁⁻¹ * g) = 1 := by
        have a1 := hω g₁ hg₁.2 (g₁⁻¹ * g) hm.2
        rw [mul_inv_cancel_left, e, h1] at a1
        linarith
      have := hc g₁ hg₁.2 (g₁⁻¹ * g) hm.2
      rw [mul_inv_cancel_left, hz _ hm he, mul_zero, add_zero] at this
      rw [this, e]; push_cast; field_simp; ring

end ArtinGaloisProofs.DihedralFieldConstruction
