import Mathlib

set_option autoImplicit false
set_option linter.unusedVariables false

noncomputable section
namespace ArtinGaloisProofs.B3axis

variable {p : ℕ} [hp : Fact p.Prime] {Γ : Type} [Group Γ] [TopologicalSpace Γ]

structure Good (p : ℕ) [Fact p.Prime] (H : Subgroup Γ) (c : Γ) (Z : Set Γ) (l : Γ → ℤ_[p]) : Prop where
  hom : ∀ x ∈ H, ∀ y ∈ H, l (x * y) = l x + l y
  cont : ContinuousOn l H
  inv : ∀ h ∈ H, l (c * h * c⁻¹) = -l h
  zero : ∀ z ∈ Z, l z = 0

def Off (H : Subgroup Γ) (c : Γ) (l : Γ → ℤ_[p]) : Prop :=
  ∀ h, h ∉ H → (∀ g ∈ H, h ≠ c * g * c⁻¹) → l h = 0

def Lam (p : ℕ) [Fact p.Prime] (H : Subgroup Γ) (c : Γ) (Z : Set Γ) : Submodule ℤ_[p] (Γ → ℤ_[p]) where
  carrier := {l | Good p H c Z l ∧ Off H c l}
  add_mem' := by
    intro l l' hl hl'
    refine ⟨⟨fun x hx y hy => ?_, hl.1.cont.add hl'.1.cont, fun h hh => ?_, fun z hz => ?_⟩, fun h h1 h2 => ?_⟩
    · simp only [Pi.add_apply, hl.1.hom x hx y hy, hl'.1.hom x hx y hy]; abel
    · simp only [Pi.add_apply, hl.1.inv h hh, hl'.1.inv h hh]; abel
    · simp only [Pi.add_apply, hl.1.zero z hz, hl'.1.zero z hz, add_zero]
    · simp only [Pi.add_apply, hl.2 h h1 h2, hl'.2 h h1 h2, add_zero]
  zero_mem' := ⟨⟨fun _ _ _ _ => by simp, continuousOn_const, fun _ _ => by simp, fun _ _ => rfl⟩, fun _ _ _ => rfl⟩
  smul_mem' := by
    intro r l hl
    refine ⟨⟨fun x hx y hy => ?_, hl.1.cont.const_smul r, fun h hh => ?_, fun z hz => ?_⟩, fun h h1 h2 => ?_⟩
    · simp only [Pi.smul_apply, hl.1.hom x hx y hy, smul_add]
    · simp only [Pi.smul_apply, hl.1.inv h hh, smul_neg]
    · simp only [Pi.smul_apply, hl.1.zero z hz, smul_zero]
    · simp only [Pi.smul_apply, hl.2 h h1 h2, smul_zero]

variable {H : Subgroup Γ} {c : Γ} {Z : Set Γ}

theorem mem_Lam {l : Γ → ℤ_[p]} : l ∈ Lam p H c Z ↔ Good p H c Z l ∧ Off H c l := Iff.rfl

theorem Good.one {l : Γ → ℤ_[p]} (hl : Good p H c Z l) : l 1 = 0 := by
  have := hl.hom 1 (one_mem _) 1 (one_mem _)
  simpa using this

theorem Good.npow {l : Γ → ℤ_[p]} (hl : Good p H c Z l) {h : Γ} (hh : h ∈ H) (n : ℕ) :
    l (h ^ n) = n • l h := by
  induction n with
  | zero => simp [hl.one]
  | succ n ih => rw [pow_succ, hl.hom _ (pow_mem hh n) _ hh, ih, succ_nsmul]

theorem trunc {l : Γ → ℤ_[p]} (hl : Good p H c Z l) : ∃ l' ∈ Lam p H c Z, ∀ h ∈ H, l' h = l h := by
  classical
  refine ⟨fun h => if h ∈ H ∨ ∃ g ∈ H, h = c * g * c⁻¹ then l h else 0, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro x hx y hy
    rw [if_pos (Or.inl (mul_mem hx hy)), if_pos (Or.inl hx), if_pos (Or.inl hy), hl.hom x hx y hy]
  · exact hl.cont.congr fun h hh => if_pos (Or.inl hh)
  · intro h hh
    rw [if_pos (Or.inr ⟨h, hh, rfl⟩), if_pos (Or.inl hh), hl.inv h hh]
  · intro z hz
    split_ifs <;> simp [hl.zero z hz]
  · intro h h1 h2
    beta_reduce
    rw [if_neg]
    rintro (h3 | ⟨g, hg, rfl⟩)
    · exact h1 h3
    · exact h2 g hg rfl
  · intro h hh
    beta_reduce
    rw [if_pos (Or.inl hh)]

theorem ext_H {l l' : Γ → ℤ_[p]} (hl : l ∈ Lam p H c Z) (hl' : l' ∈ Lam p H c Z)
    (h : ∀ x ∈ H, l x = l' x) : l = l' := by
  funext x
  by_cases hx : x ∈ H
  · exact h x hx
  by_cases hc : ∃ g ∈ H, x = c * g * c⁻¹
  · obtain ⟨g, hg, rfl⟩ := hc
    rw [hl.1.inv g hg, hl'.1.inv g hg, h g hg]
  · push Not at hc
    rw [hl.2 x hx hc, hl'.2 x hx hc]

theorem toZMod_eq_zero_iff (x : ℤ_[p]) : PadicInt.toZMod x = 0 ↔ (p : ℤ_[p]) ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits,
    PadicInt.norm_lt_one_iff_dvd]

theorem p_ne_zero : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero

theorem eq_zero_of_dvd_all {x : ℤ_[p]} (h : ∀ k : ℕ, (p : ℤ_[p]) ^ k ∣ x) : x = 0 := by
  have hb : ∀ k : ℕ, ‖x‖ ≤ ((p : ℝ)⁻¹) ^ k := by
    intro k
    obtain ⟨y, hy⟩ := h k
    rw [hy, norm_mul, norm_pow, PadicInt.norm_p]
    exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one y)
  have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hlt
  have : ‖x‖ ≤ 0 := ge_of_tendsto' ht hb
  exact norm_le_zero_iff.1 this

theorem divp {l : Γ → ℤ_[p]} (hl : l ∈ Lam p H c Z) (hd : ∀ h ∈ H, (p : ℤ_[p]) ∣ l h) :
    ∃ ν ∈ Lam p H c Z, l = (p : ℤ_[p]) • ν := by
  have hall : ∀ x, (p : ℤ_[p]) ∣ l x := by
    intro x
    by_cases hx : x ∈ H
    · exact hd x hx
    by_cases hc : ∃ g ∈ H, x = c * g * c⁻¹
    · obtain ⟨g, hg, rfl⟩ := hc
      rw [hl.1.inv g hg]
      exact (hd g hg).neg_right
    · push Not at hc
      rw [hl.2 x hx hc]
      exact dvd_zero _
  choose ν hν using hall
  have canc : ∀ {a b : ℤ_[p]}, (p : ℤ_[p]) * a = p * b → a = b := fun h => mul_left_cancel₀ p_ne_zero h
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hp.out.ne_zero
  refine ⟨ν, ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩, funext fun x => by simp [hν x]⟩
  · intro x hx y hy
    apply canc
    rw [mul_add, ← hν, ← hν, ← hν, hl.1.hom x hx y hy]
  · intro x hx
    have h1 := hl.1.cont x hx
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero] at h1 ⊢
    have e : ∀ y, ‖ν y - ν x‖ = p * ‖l y - l x‖ := by
      intro y
      rw [hν y, hν x, ← mul_sub, norm_mul, PadicInt.norm_p, ← mul_assoc, mul_inv_cancel₀ hpR, one_mul]
    simp_rw [e]
    simpa using h1.const_mul (p : ℝ)
  · intro h hh
    apply canc
    rw [← hν, hl.1.inv h hh, hν h, mul_neg]
  · intro z hz
    apply canc
    rw [← hν, hl.1.zero z hz, mul_zero]
  · intro h h1 h2
    apply canc
    rw [← hν, hl.2 h h1 h2, mul_zero]

end ArtinGaloisProofs.B3axis
