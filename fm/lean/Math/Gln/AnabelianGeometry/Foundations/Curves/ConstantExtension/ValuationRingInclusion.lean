import Mathlib

noncomputable section

namespace PadicSections
namespace G

section
variable {F : Type} [Field F]

def MemLocalizationUnder (V : ValuationSubring F) (B : Subring F) (f : F) : Prop :=
  ∃ s ∈ B, ¬ V.valuation s < 1 ∧ f * s ∈ B

variable {V W : ValuationSubring F} {B : Subring F}

theorem ne_zero_of_not_valuation_lt_one {s : F} (h : ¬ V.valuation s < 1) : s ≠ 0 := by
  rintro rfl; simp at h

theorem inv_mem_of_not_valuation_lt_one {s : F} (hs : s ∈ V) (h : ¬ V.valuation s < 1) : s⁻¹ ∈ V := by
  have h1 : V.valuation s = 1 := le_antisymm ((V.valuation_le_one_iff _).2 hs) (not_lt.1 h)
  rw [← V.valuation_le_one_iff, map_inv₀, h1, inv_one]

theorem memLocalizationUnder_of_mem {b : F} (hb : b ∈ B) : MemLocalizationUnder V B b :=
  ⟨1, B.one_mem, by simp, by simpa using hb⟩

theorem memLocalizationUnder_mul {f g : F} (hf : MemLocalizationUnder V B f) (hg : MemLocalizationUnder V B g) :
    MemLocalizationUnder V B (f * g) := by
  obtain ⟨s, hs, hsv, hfs⟩ := hf
  obtain ⟨s', hs', hsv', hgs⟩ := hg
  refine ⟨s * s', B.mul_mem hs hs', ?_, ?_⟩
  · rw [map_mul, not_lt]
    exact one_le_mul (not_lt.1 hsv) (not_lt.1 hsv')
  · have : f * g * (s * s') = (f * s) * (g * s') := by ring
    rw [this]; exact B.mul_mem hfs hgs

theorem memLocalizationUnder_pow {f : F} (hf : MemLocalizationUnder V B f) (n : ℕ) : MemLocalizationUnder V B (f ^ n) := by
  induction n with
  | zero => simpa using memLocalizationUnder_of_mem (V := V) B.one_mem
  | succ n ih => rw [pow_succ]; exact memLocalizationUnder_mul ih hf

theorem mem_of_memLocalizationUnder_of_dominates (hBW : ∀ b ∈ B, b ∈ W)
    (hVW : ∀ b ∈ B, W.valuation b < 1 → V.valuation b < 1) {f : F} (hf : MemLocalizationUnder V B f) :
    f ∈ W := by
  obtain ⟨s, hs, hsv, hfs⟩ := hf
  have hsw : ¬ W.valuation s < 1 := fun h => hsv (hVW s hs h)
  have : f = (f * s) * s⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (ne_zero_of_not_valuation_lt_one hsw), mul_one]
  rw [this]
  exact W.mul_mem _ _ (hBW _ hfs) (inv_mem_of_not_valuation_lt_one (hBW s hs) hsw)

end

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {F : Type} [Field F] {V W : ValuationSubring F} {B : Subring F}

theorem exists_eq_pow_mul_unit_localizationUnder (hBV : ∀ b ∈ B, b ∈ V) {u : F} (hu1 : V.valuation u < 1)
    (hprin : ∀ b ∈ B, V.valuation b < 1 → ∃ s ∈ B, ¬ V.valuation s < 1 ∧ ∃ a ∈ B, s * b = u * a)
    {π : F} (hπ1 : V.valuation π < 1) (hπ0 : V.valuation π ≠ 0)
    (hdisc : ∀ f : F, f ≠ 0 → ∃ n : ℤ, V.valuation f = V.valuation π ^ n) :
    ∀ (n : ℕ) (f : F), MemLocalizationUnder V B f → f ≠ 0 → V.valuation f = V.valuation π ^ (n : ℤ) →
      ∃ k : ℕ, ∃ e, MemLocalizationUnder V B e ∧ MemLocalizationUnder V B e⁻¹ ∧ f = u ^ k * e := by
  have hsa := zpow_right_strictAnti₀ (zero_lt_iff.2 hπ0) hπ1
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro f hf hf0 hfv
  obtain ⟨s, hs, hsv, hfs⟩ := hf
  have hs0 := ne_zero_of_not_valuation_lt_one hsv
  by_cases ha : V.valuation (f * s) < 1
  · obtain ⟨s', hs', hs'v, a', ha', heq⟩ := hprin _ hfs ha
    have hs'0 := ne_zero_of_not_valuation_lt_one hs'v
    by_cases hu0 : u = 0
    · rw [hu0, zero_mul] at heq
      exact absurd heq (mul_ne_zero hs'0 (mul_ne_zero hf0 hs0))
    set f' := a' * (s * s')⁻¹ with hf'd
    have hff : f = u * f' := by
      rw [hf'd, ← mul_assoc, ← heq]; field_simp
    have hf'0 : f' ≠ 0 := by
      intro h; rw [h, mul_zero] at hff; exact hf0 hff
    have hf'l : MemLocalizationUnder V B f' := ⟨s * s', B.mul_mem hs hs', by
      rw [map_mul, not_lt]; exact one_le_mul (not_lt.1 hsv) (not_lt.1 hs'v), by
      rw [hf'd, mul_assoc, inv_mul_cancel₀ (mul_ne_zero hs0 hs'0), mul_one]; exact ha'⟩
    obtain ⟨m, hm⟩ := hdisc u hu0
    obtain ⟨n', hn'⟩ := hdisc f' hf'0
    have hsum : (n : ℤ) = m + n' := by
      apply hsa.injective
      show V.valuation π ^ (n : ℤ) = V.valuation π ^ (m + n')
      rw [← hfv, hff, map_mul, hm, hn', zpow_add₀ hπ0]
    have hm1 : 0 < m := by
      have : V.valuation π ^ m < V.valuation π ^ (0 : ℤ) := by rw [← hm, zpow_zero]; exact hu1
      exact hsa.lt_iff_gt.1 this
    have hf'V : f' ∈ V := by
      obtain ⟨t, ht, htv, hft⟩ := hf'l
      have : f' = (f' * t) * t⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (ne_zero_of_not_valuation_lt_one htv), mul_one]
      rw [this]; exact V.mul_mem _ _ (hBV _ hft) (inv_mem_of_not_valuation_lt_one (hBV t ht) htv)
    have hn0 : 0 ≤ n' := by
      have : V.valuation π ^ n' ≤ V.valuation π ^ (0 : ℤ) := by
        rw [← hn', zpow_zero]; exact (V.valuation_le_one_iff _).2 hf'V
      exact hsa.le_iff_ge.1 this
    obtain ⟨k, e, he, he', hfe⟩ := ih n'.toNat (by omega) f' hf'l hf'0
      (by rw [hn', Int.toNat_of_nonneg hn0])
    exact ⟨k + 1, e, he, he', by rw [hff, hfe, pow_succ]; ring⟩
  · refine ⟨0, f, ⟨s, hs, hsv, hfs⟩, ⟨f * s, hfs, ha, ?_⟩, by simp⟩
    rw [← mul_assoc, inv_mul_cancel₀ hf0, one_mul]; exact hs

end

end G
end PadicSections

namespace PadicSections
namespace G

section
variable {F : Type} [Field F] {V W : ValuationSubring F} {B : Subring F}

theorem mem_of_memLocalizationUnder (hBV : ∀ b ∈ B, b ∈ V) {f : F} (hf : MemLocalizationUnder V B f) : f ∈ V := by
  obtain ⟨t, ht, htv, hft⟩ := hf
  have : f = (f * t) * t⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ (ne_zero_of_not_valuation_lt_one htv), mul_one]
  rw [this]; exact V.mul_mem _ _ (hBV _ hft) (inv_mem_of_not_valuation_lt_one (hBV t ht) htv)

theorem valuationSubring_subset_of_discrete (hBV : ∀ b ∈ B, b ∈ V) (hBW : ∀ b ∈ B, b ∈ W)
    (hVW : ∀ b ∈ B, W.valuation b < 1 → V.valuation b < 1)
    (hfrac : ∀ f : F, ∃ a ∈ B, ∃ s ∈ B, s ≠ 0 ∧ f * s = a)
    {u : F} (hu : u ∈ B) (hu1 : V.valuation u < 1)
    (hprin : ∀ b ∈ B, V.valuation b < 1 → ∃ s ∈ B, ¬ V.valuation s < 1 ∧ ∃ a ∈ B, s * b = u * a)
    {π : F} (hπ1 : V.valuation π < 1) (hπ0 : V.valuation π ≠ 0)
    (hdisc : ∀ f : F, f ≠ 0 → ∃ n : ℤ, V.valuation f = V.valuation π ^ n) :
    ∀ f ∈ V, f ∈ W := by
  have hsa := zpow_right_strictAnti₀ (zero_lt_iff.2 hπ0) hπ1
  have dec : ∀ b ∈ B, b ≠ 0 → ∃ k : ℕ, ∃ e, MemLocalizationUnder V B e ∧ MemLocalizationUnder V B e⁻¹ ∧
      b = u ^ k * e := by
    intro b hb hb0
    obtain ⟨n, hn⟩ := hdisc b hb0
    have hn0 : 0 ≤ n := by
      have : V.valuation π ^ n ≤ V.valuation π ^ (0 : ℤ) := by
        rw [← hn, zpow_zero]; exact (V.valuation_le_one_iff _).2 (hBV b hb)
      exact hsa.le_iff_ge.1 this
    exact exists_eq_pow_mul_unit_localizationUnder hBV hu1 hprin hπ1 hπ0 hdisc n.toNat b (memLocalizationUnder_of_mem hb) hb0
      (by rw [hn, Int.toNat_of_nonneg hn0])
  have hunit : ∀ e, MemLocalizationUnder V B e → MemLocalizationUnder V B e⁻¹ → e ≠ 0 → V.valuation e = 1 := by
    intro e he he' he0
    apply le_antisymm ((V.valuation_le_one_iff _).2 (mem_of_memLocalizationUnder hBV he))
    have h2 := (V.valuation_le_one_iff _).2 (mem_of_memLocalizationUnder hBV he')
    rw [map_inv₀] at h2
    exact (inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 he0))).1 h2
  intro f hfV
  by_cases hf0 : f = 0
  · rw [hf0]; exact W.zero_mem
  obtain ⟨a, ha, s, hs, hs0, hfs⟩ := hfrac f
  have ha0 : a ≠ 0 := by rw [← hfs]; exact mul_ne_zero hf0 hs0
  obtain ⟨k1, e1, he1, he1', hae⟩ := dec a ha ha0
  obtain ⟨k2, e2, he2, he2', hse⟩ := dec s hs hs0
  have he10 : e1 ≠ 0 := by rintro rfl; simp at hae; exact ha0 hae
  have he20 : e2 ≠ 0 := by rintro rfl; simp at hse; exact hs0 hse
  have hfe : f = a * s⁻¹ := by rw [← hfs, mul_assoc, mul_inv_cancel₀ hs0, mul_one]
  apply mem_of_memLocalizationUnder_of_dominates hBW hVW
  by_cases hu0 : u = 0
  · have hk1 : k1 = 0 := by
      by_contra h; rw [hu0, zero_pow h, zero_mul] at hae; exact ha0 hae
    have hk2 : k2 = 0 := by
      by_contra h; rw [hu0, zero_pow h, zero_mul] at hse; exact hs0 hse
    rw [hfe, hae, hse, hk1, hk2, pow_zero, one_mul, one_mul]
    exact memLocalizationUnder_mul he1 he2'
  have hv0 : 0 < V.valuation u := zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hu0)
  have hk : k2 ≤ k1 := by
    have h1 : V.valuation a ≤ V.valuation s := by
      rw [← hfs, map_mul]
      exact mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 hfV)
    rw [hae, hse, map_mul, map_mul, hunit e1 he1 he1' he10, hunit e2 he2 he2' he20, mul_one,
      mul_one, map_pow, map_pow] at h1
    exact (pow_right_strictAnti₀ hv0 hu1).le_iff_ge.1 h1
  have : f = u ^ (k1 - k2) * (e1 * e2⁻¹) := by
    rw [hfe, hae, hse, ← pow_sub_mul_pow u hk]
    field_simp
  rw [this]
  exact memLocalizationUnder_mul (memLocalizationUnder_pow (memLocalizationUnder_of_mem hu) _) (memLocalizationUnder_mul he1 he2')

end

end G
end PadicSections
