import Mathlib

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.PadicSection.Covers.Lift
open IsLocalRing

variable {p : ℕ} [hp : Fact p.Prime] {L : Type} [Field L] {v : AbsoluteValue L ℝ} {π a b : L} {ε : ℝ}

section Ultrametric
variable (hv : IsNonarchimedean v)
include hv

theorem val_add_le (ha : v a ≤ ε) (hb : v b ≤ ε) : v (a + b) ≤ ε := (hv a b).trans (max_le ha hb)

theorem val_sub_le (ha : v a ≤ ε) (hb : v b ≤ ε) : v (a - b) ≤ ε :=
  sub_eq_add_neg a b ▸ val_add_le hv ha (by simpa)

theorem val_sum_le {ι : Type} {s : Finset ι} {f : ι → L} (hε : 0 ≤ ε) (h : ∀ i ∈ s, v (f i) ≤ ε) :
    v (∑ i ∈ s, f i) ≤ ε :=
  Finset.sum_induction f (v · ≤ ε) (fun _ _ => val_add_le hv) (by simpa) h

theorem val_natCast_le (n : ℕ) : v n ≤ 1 := by
  simpa using val_sum_le hv (s := Finset.range n) (f := fun _ => 1) zero_le_one (by simp)

omit hv in
theorem val_mul_le (ha : v a ≤ 1) (hb : v b ≤ ε) : v (a * b) ≤ ε :=
  (v.map_mul a b).trans_le ((mul_le_of_le_one_left (v.nonneg b) ha).trans hb)

omit hv in
theorem val_pow_le (ha : v a ≤ 1) (n : ℕ) : v (a ^ n) ≤ 1 :=
  (v.map_pow a n).trans_le (pow_le_one₀ (v.nonneg a) ha)

theorem val_add_pow_le (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v ((a + b) ^ p - a ^ p - p * a ^ (p - 1) * b - b ^ p) ≤ v (p * b ^ 2) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hp.1.two_le
  have : (a + b) ^ (n + 2) - a ^ (n + 2) - (n + 2 : ℕ) * a ^ (n + 2 - 1) * b - b ^ (n + 2) =
      ∑ i ∈ Finset.range n, b ^ (i + 2) * a ^ (n - i) * (n + 2).choose (i + 2) := by
    rw [add_comm a, add_pow, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ']
    simp
    ring
  rw [this]
  refine val_sum_le hv (v.nonneg _) fun i hi => ?_
  obtain ⟨m, hm⟩ := hp.1.dvd_choose_self (k := i + 2) (by omega) (by simpa using hi)
  convert val_mul_le (val_natCast_le hv m) (val_mul_le (val_pow_le ha (n - i))
    (val_mul_le (val_pow_le hb i) (le_refl (v ((n + 2 : ℕ) * b ^ 2))))) using 2
  rw [hm, Nat.cast_mul]
  ring

end Ultrametric

variable (p v π) in
structure IsDworkRoot : Prop where
  isNonarchimedean : IsNonarchimedean v
  ne_zero : π ≠ 0
  lt_one : v π < 1
  pow_eq : π ^ p = -(p * π)

variable (p π) in
def isogeny (h : L) : L := ((1 + π * h) ^ p - 1) / π ^ p

namespace IsDworkRoot
variable (H : IsDworkRoot p v π)
include H

omit hp in
theorem isogeny_eq_iff : isogeny p π a = b ↔ (1 + π * a) ^ p = 1 + π ^ p * b := by
  rw [isogeny, div_eq_iff (pow_ne_zero _ H.ne_zero), sub_eq_iff_eq_add', mul_comm b]

theorem val_pow_le_self : v (π ^ p) ≤ v π :=
  (v.map_pow π p).trans_le (pow_le_of_le_one (v.nonneg _) H.lt_one.le hp.1.ne_zero)

theorem val_isogeny_taylor (ha : v (1 + π * a) ≤ 1) (hb : v (π * b) ≤ 1) :
    v (isogeny p π (a + b) - isogeny p π a + (1 + π * a) ^ (p - 1) * b - b ^ p) ≤ v (π * b * b) := by
  refine le_of_mul_le_mul_left ?_ (v.pos (pow_ne_zero p H.ne_zero))
  rw [← v.map_mul, ← v.map_mul]
  refine Eq.trans_le ?_ ((val_add_pow_le (p := p) H.isNonarchimedean ha hb).trans_eq (.symm ?_))
  · have h1 := (H.isogeny_eq_iff (a := a + b)).1 rfl
    have h2 := (H.isogeny_eq_iff (a := a)).1 rfl
    rw [add_assoc 1, ← mul_add, h1, h2]
    congr 1
    linear_combination (1 + π * a) ^ (p - 1) * b * H.pow_eq
  · rw [← v.map_neg, H.pow_eq]
    congr 1
    ring

theorem val_isogeny_add (ha : v a ≤ 1) (hb : v b ≤ 1) :
    v (isogeny p π (a + b) - isogeny p π a - (b ^ p - b)) ≤ v (π * b) := by
  have hv := H.isNonarchimedean
  have h1 : v (1 + π * a) ≤ 1 := val_add_le hv v.map_one.le (val_mul_le H.lt_one.le ha)
  have h2 := H.val_isogeny_taylor h1 (val_mul_le H.lt_one.le hb)
  rw [mul_comm (π * b)] at h2
  convert val_sub_le hv (h2.trans (val_mul_le hb le_rfl)) (val_mul_le
    (val_sum_le hv (s := Finset.range (p - 1)) zero_le_one fun i _ => val_pow_le h1 i)
    (val_mul_le ha le_rfl)) using 2
  linear_combination b * geom_sum_mul (1 + π * a) (p - 1)

theorem val_isogeny_sub (ha : v a ≤ 1) : v (isogeny p π a - (a ^ p - a)) < 1 := by
  have := H.val_isogeny_add (a := 0) (by simp) ha
  rw [mul_comm] at this
  simpa [isogeny] using (this.trans (val_mul_le ha le_rfl)).trans_lt H.lt_one

theorem val_isogeny_add_small (ha : v a ≤ 1) (hε : ε ≤ 1) (hπ : v π ≤ ε) (hb : v b ≤ ε) :
    v (isogeny p π (a + b) - isogeny p π a + b) ≤ ε * v b := by
  have h1 : v (π * b) ≤ ε * v b := by rw [v.map_mul]; gcongr
  have h2 : v (b ^ p) ≤ ε * v b := calc
    _ ≤ v b ^ 2 := v.map_pow b p ▸ pow_le_pow_of_le_one (v.nonneg _) (hb.trans hε) hp.1.two_le
    _ ≤ _ := by rw [sq]; gcongr
  convert val_add_le H.isNonarchimedean ((H.val_isogeny_add ha (hb.trans hε)).trans h1) h2 using 2
  ring

theorem eq_zero_of_isogeny (h : isogeny p π a = 0) (ha : v a < 1) : a = 0 := by
  have hε := max_lt H.lt_one ha
  have := H.val_isogeny_add_small (a := 0) (by simp) hε.le (le_max_left _ _) (le_max_right _ _)
  rw [zero_add, h] at this
  by_contra h0
  simpa [isogeny] using this.trans_lt (mul_lt_of_lt_one_left (v.pos h0) hε)

theorem val_le_of_isogeny (h : v (isogeny p π a) ≤ 1) : v a ≤ 1 := by
  have hv := H.isNonarchimedean
  have h1 : v (1 + π * a) ≤ 1 := by
    rw [← pow_le_one_iff_of_nonneg (v.nonneg _) hp.1.ne_zero, ← v.map_pow, H.isogeny_eq_iff.1 rfl]
    exact val_add_le hv v.map_one.le (val_mul_le (val_pow_le H.lt_one.le _) h)
  have h2 : v (π * a) ≤ 1 := by simpa using val_sub_le hv h1 v.map_one.le
  by_contra! ha
  refine (lt_self_pow₀ ha hp.1.one_lt).not_ge ?_
  simpa [isogeny] using val_sub_le hv (val_add_le hv (h.trans ha.le) le_rfl)
    ((H.val_isogeny_taylor (a := 0) (by simp) h2).trans (val_mul_le h2 le_rfl))

theorem exists_character {O : ValuationSubring L} (hO : ∀ f, f ∈ O ↔ v f ≤ 1)
    (hm : ∀ f, f ∈ O.nonunits ↔ v f < 1) [CharP (ResidueField O) p] (G : Type) [Group G]
    [MulSemiringAction G L] {y : L} (hy : v y ≤ 1) (hπ : ∀ σ : G, σ • π = π)
    (hζ : ∀ (σ : G) (ζ : L), ζ ^ p = 1 → σ • ζ = ζ)
    (hu : ∀ σ : G, σ • (1 + π * y) ^ p = (1 + π * y) ^ p) :
    ∃ χ : G →* Multiplicative (ZMod p), ∀ σ, σ • y - y - (χ σ).toAdd.val ∈ O.nonunits ∧
      (χ σ = 1 → σ • y = y) ∧ (σ • y - y ∈ O.nonunits → χ σ = 1) := by
  have res (f : O) : residue O f = 0 ↔ v f < 1 := by
    rw [residue_eq_zero_iff, ← O.coe_mem_nonunits_iff, hm]
  lift π to O using (hO _).2 H.lt_one.le
  lift y to O using (hO _).2 hy
  have hπ0 := (res π).2 H.lt_one
  have hs : (1 + π * y : L) ≠ 0 := fun h => by
    simpa [hπ0] using congrArg (residue O) (Subtype.ext h : 1 + π * y = 0)
  have (σ : G) : ∃ (t : O) (n : ZMod p), isogeny p (π : L) t = 0 ∧
      σ • (y : L) = y + t * (1 + π * y) ∧ ZMod.castHom dvd_rfl _ n = residue O t := by
    obtain ⟨t, ht⟩ : ∃ t : L, σ • (y : L) = y + t * (1 + π * y) :=
      ⟨(σ • (y : L) - y) / (1 + π * y), by rw [div_mul_cancel₀ _ hs, add_sub_cancel]⟩
    have h0 : isogeny p (π : L) t = 0 := H.isogeny_eq_iff.2 <| mul_right_cancel₀ (pow_ne_zero p hs) <| by
      rw [← mul_pow, mul_zero, add_zero, one_mul, ← hu σ, smul_pow', smul_add, smul_one, smul_mul', hπ, ht]
      congr 1
      ring
    have h1 : v t ≤ 1 := H.val_le_of_isogeny (by simp [h0])
    lift t to O using (hO _).2 h1
    have h2 := H.val_isogeny_sub h1
    rw [h0, zero_sub, v.map_neg] at h2
    have h3 := (res (t ^ p - t)).2 h2
    rw [map_sub, map_pow, sub_eq_zero, ← Subfield.mem_bot_iff_pow_eq_self _ p,
      ← ZMod.fieldRange_castHom_eq_bot p] at h3
    exact h3.elim fun n hn => ⟨t, n, h0, ht, hn⟩
  choose t n h0 ht hn using this
  have inj := (ZMod.castHom (dvd_refl p) (ResidueField O)).injective
  have hmul (σ τ : G) : n (σ * τ) = n σ + n τ := by
    have h1 : σ • (t τ : L) = t τ := by
      simpa [hπ, H.ne_zero] using hζ σ (1 + π * t τ) (by simpa using H.isogeny_eq_iff.1 (h0 τ))
    have h2 := ht (σ * τ)
    simp only [mul_smul, ht τ, smul_add, smul_mul', smul_one, hπ, h1, ht σ] at h2
    have h3 : t (σ * τ) = t σ + t τ + π * t σ * t τ := Subtype.ext <| mul_right_cancel₀ hs <| by
      push_cast
      linear_combination -h2
    apply inj
    rw [map_add, hn, hn, hn, h3]
    simp [hπ0]
  refine ⟨.mk' (fun σ => .ofAdd (n σ)) hmul, fun σ => ⟨?_, fun h : n σ = 0 => ?_, fun h => ?_⟩⟩
  · rw [ht, add_sub_cancel_left, hm]
    refine (res (t σ * (1 + π * y) - (n σ).val)).1 ?_
    rw [map_sub, map_natCast]
    simp [hπ0, ← hn]
  · rw [ht, H.eq_zero_of_isogeny (h0 σ) ((res _).1 (by rw [← hn, h, map_zero])), zero_mul, add_zero]
  · rw [ht, add_sub_cancel_left, hm] at h
    refine (inj ?_ : n σ = 0)
    rw [hn]
    simpa [hπ0] using (res (t σ * (1 + π * y))).2 h

end IsDworkRoot
end MainClauses.AnabelianReciprocity.PadicSection.Covers.Lift
