import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Parts.Rows

open Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.R
variable {L : Type} [Field L]
abbrev V (L : Type) := Fin 2 → L
def dt (x y : V L) : L := x 0 * y 1 - x 1 * y 0
inductive IsBihomogeneousForm₂ : ℕ → ℕ → (V L → V L → L) → Prop
  | cst (c : L) : IsBihomogeneousForm₂ 0 0 fun _ _ => c
  | zero (a b : ℕ) : IsBihomogeneousForm₂ a b fun _ _ => 0
  | add {a b F H} : IsBihomogeneousForm₂ a b F → IsBihomogeneousForm₂ a b H → IsBihomogeneousForm₂ a b fun x y => F x y + H x y
  | lx {a b F} (φ : V L) : IsBihomogeneousForm₂ a b F → IsBihomogeneousForm₂ (a + 1) b fun x y => (φ ⬝ᵥ x) * F x y
  | ly {a b F} (φ : V L) : IsBihomogeneousForm₂ a b F → IsBihomogeneousForm₂ a (b + 1) fun x y => (φ ⬝ᵥ y) * F x y
variable {a b c d : ℕ} {F H : V L → V L → L}

theorem IsBihomogeneousForm₂.of (h : IsBihomogeneousForm₂ a b F) (e : ∀ x y, H x y = F x y) (ha : a = c := by omega) (hb : b = d := by omega) : IsBihomogeneousForm₂ c d H := by
  obtain rfl : H = F := funext₂ e
  exact ha ▸ hb ▸ h
theorem IsBihomogeneousForm₂.smul (h : IsBihomogeneousForm₂ a b F) (r : L) : IsBihomogeneousForm₂ a b fun x y => r * F x y := by
  induction h with
  | cst c => exact .cst _
  | zero a b => exact (IsBihomogeneousForm₂.zero a b).of fun _ _ => mul_zero _
  | add _ _ i j => exact (i.add j).of fun _ _ => mul_add _ _ _
  | lx φ _ i => exact (i.lx φ).of fun _ _ => mul_left_comm _ _ _
  | ly φ _ i => exact (i.ly φ).of fun _ _ => mul_left_comm _ _ _
theorem IsBihomogeneousForm₂.mul (h : IsBihomogeneousForm₂ a b F) (k : IsBihomogeneousForm₂ c d H) : IsBihomogeneousForm₂ (a + c) (b + d) fun x y => F x y * H x y := by
  induction k with
  | cst c => exact (h.smul c).of fun _ _ => mul_comm _ _
  | zero c d => exact (IsBihomogeneousForm₂.zero (a + c) (b + d)).of fun _ _ => mul_zero _
  | add _ _ i j => exact (i.add j).of fun _ _ => mul_add _ _ _
  | lx φ _ i => exact (i.lx φ).of fun _ _ => mul_left_comm _ _ _
  | ly φ _ i => exact (i.ly φ).of fun _ _ => mul_left_comm _ _ _
theorem IsBihomogeneousForm₂.comp (h : IsBihomogeneousForm₂ a b F) (M : M2 L) : IsBihomogeneousForm₂ a b fun x y => F (M *ᵥ x) (M *ᵥ y) := by
  induction h with
  | cst c => exact .cst _
  | zero a b => exact .zero _ _
  | add _ _ i j => exact i.add j
  | lx φ _ i => exact (i.lx (φ ᵥ* M)).of fun _ _ => by simp only [dotProduct_mulVec]
  | ly φ _ i => exact (i.ly (φ ᵥ* M)).of fun _ _ => by simp only [dotProduct_mulVec]
theorem IsBihomogeneousForm₂.diag (h : IsBihomogeneousForm₂ a b F) : IsBihomogeneousForm₂ (a + b) 0 fun x _ => F x x := by
  induction h with
  | cst c => exact .cst _
  | zero a b => exact .zero _ _
  | add _ _ i j => exact i.add j
  | lx φ _ i => exact (i.lx φ).of fun _ _ => rfl
  | ly φ _ i => exact (i.lx φ).of fun _ _ => rfl
theorem IsBihomogeneousForm₂.hom (h : IsBihomogeneousForm₂ a b F) (s t : L) (x y) : F (s • x) (t • y) = s ^ a * t ^ b * F x y := by
  induction h with
  | cst c => simp
  | zero a b => simp
  | add _ _ i j => simp only [i, j, mul_add]
  | lx φ _ i => simp only [i, dotProduct_smul, smul_eq_mul]; ring
  | ly φ _ i => simp only [i, dotProduct_smul, smul_eq_mul]; ring
theorem IsBihomogeneousForm₂.pow (h : IsBihomogeneousForm₂ a b F) (φ : V L) (n : ℕ) : IsBihomogeneousForm₂ (a + n) b fun x y => (φ ⬝ᵥ x) ^ n * F x y := by
  induction n with
  | zero => exact h.of fun _ _ => by simp
  | succ n i => exact (i.lx φ).of fun _ _ => by ring

theorem key (φ ψ x y : V L) : (φ ⬝ᵥ x) * (ψ ⬝ᵥ y) = (φ ⬝ᵥ y) * (ψ ⬝ᵥ x) + dt x y * dt φ ψ := by
  simp only [dotProduct, Fin.sum_univ_two, dt]; ring

theorem IsBihomogeneousForm₂.div2 (h : IsBihomogeneousForm₂ a b F) (φ : V L) : ∃ H : V L → V L → L, (b = 0 → ∀ x y, H x y = 0) ∧ (∀ b', b = b' + 1 → IsBihomogeneousForm₂ (a + b') b' H) ∧
    ∀ x y, (φ ⬝ᵥ x) ^ b * F x y = (φ ⬝ᵥ y) ^ b * F x x + dt x y * H x y := by
  induction h with
  | cst c => exact ⟨_, fun _ _ _ => rfl, fun _ _ => .zero _ _, by simp⟩
  | zero a b => exact ⟨_, fun _ _ _ => rfl, fun _ _ => .zero _ _, by simp⟩
  | add _ _ i j =>
    obtain ⟨H, z, d, e⟩ := i
    obtain ⟨H', z', d', e'⟩ := j
    exact ⟨_, fun h x y => by rw [z h, z' h, add_zero], fun b h => (d b h).add (d' b h), fun x y => by linear_combination e x y + e' x y⟩
  | lx ψ _ i =>
    obtain ⟨H, z, d, e⟩ := i
    exact ⟨fun x y => (ψ ⬝ᵥ x) * H x y, fun h x y => by simp only [z h, mul_zero], fun b h => ((d b h).lx ψ).of fun _ _ => rfl,
      fun x y => by linear_combination (ψ ⬝ᵥ x) * e x y⟩
  | @ly a b F ψ h i =>
    obtain ⟨H, z, d, e⟩ := i
    refine ⟨fun x y => (φ ⬝ᵥ y) * ((ψ ⬝ᵥ x) * H x y) + dt φ ψ * ((φ ⬝ᵥ x) ^ b * F x y), fun h => by omega, fun b' hb => ?_,
      fun x y => by linear_combination (φ ⬝ᵥ y) * (ψ ⬝ᵥ x) * e x y + (φ ⬝ᵥ x) ^ b * F x y * key φ ψ x y⟩
    obtain rfl : b = b' := by omega
    refine .add ?_ ((h.pow φ b).smul _)
    rcases b with _ | b
    · exact (IsBihomogeneousForm₂.zero a 0).of fun _ _ => by simp [z rfl]
    · exact (((d b rfl).lx ψ).ly φ).of fun _ _ => rfl

theorem IsBihomogeneousForm₂.div1 (h : IsBihomogeneousForm₂ a b F) (φ p : V L) : ∃ H : V L → V L → L, (a = 0 → ∀ x y, H x y = 0) ∧ (∀ a', a = a' + 1 → IsBihomogeneousForm₂ a' b H) ∧
    ∀ x y, (φ ⬝ᵥ p) ^ a * F x y = (φ ⬝ᵥ x) ^ a * F p y + dt p x * H x y := by
  induction h with
  | cst c => exact ⟨_, fun _ _ _ => rfl, fun _ _ => .zero _ _, by simp⟩
  | zero a b => exact ⟨_, fun _ _ _ => rfl, fun _ _ => .zero _ _, by simp⟩
  | add _ _ i j =>
    obtain ⟨H, z, d, e⟩ := i
    obtain ⟨H', z', d', e'⟩ := j
    exact ⟨_, fun h x y => by rw [z h, z' h, add_zero], fun b h => (d b h).add (d' b h), fun x y => by linear_combination e x y + e' x y⟩
  | ly ψ _ i =>
    obtain ⟨H, z, d, e⟩ := i
    exact ⟨fun x y => (ψ ⬝ᵥ y) * H x y, fun h x y => by simp only [z h, mul_zero], fun b h => (d b h).ly ψ,
      fun x y => by linear_combination (ψ ⬝ᵥ y) * e x y⟩
  | @lx a b F ψ h i =>
    obtain ⟨H, z, d, e⟩ := i
    refine ⟨fun x y => (φ ⬝ᵥ x) * ((ψ ⬝ᵥ p) * H x y) + (dt φ ψ * (φ ⬝ᵥ p) ^ a) * F x y, fun h => by omega, fun b' hb => ?_,
      fun x y => by linear_combination (φ ⬝ᵥ x) * (ψ ⬝ᵥ p) * e x y + (φ ⬝ᵥ p) ^ a * F x y * key φ ψ p x⟩
    obtain rfl : a = b' := by omega
    refine .add ?_ (h.smul _)
    rcases a with _ | a
    · exact (IsBihomogeneousForm₂.zero 0 b).of fun _ _ => by simp [z rfl]
    · exact ((d a rfl).smul _).lx φ

open Polynomial in
theorem IsBihomogeneousForm₂.poly (h : IsBihomogeneousForm₂ a b F) : ∃ f : L[X], f.natDegree ≤ a + b ∧ f.coeff (a + b) = F ![0, 1] ![0, 1] ∧ ∀ t, f.eval t = F ![1, t] ![1, t] := by
  have k : ∀ (φ : V L) n (f : L[X]), f.natDegree ≤ n → ∃ f' : L[X], f'.natDegree ≤ n + 1 ∧ f'.coeff (n + 1) = (φ ⬝ᵥ ![0, 1]) * f.coeff n ∧
      ∀ t, f'.eval t = (φ ⬝ᵥ ![1, t]) * f.eval t := fun φ n f h => by
    refine ⟨f * (C (φ 1) * X + C (φ 0)), natDegree_mul_le.trans (add_le_add h natDegree_linear_le), ?_, fun t => ?_⟩
    · rw [coeff_mul_add_eq_of_natDegree_le h natDegree_linear_le, mul_comm]
      simp [dotProduct, Fin.sum_univ_two, coeff_C]
    · simp [dotProduct, Fin.sum_univ_two]; ring
  induction h with
  | cst c => exact ⟨C c, by simp, by simp, by simp⟩
  | zero a b => exact ⟨0, by simp, by simp, by simp⟩
  | add _ _ i j =>
    obtain ⟨f, z, d, e⟩ := i
    obtain ⟨f', z', d', e'⟩ := j
    exact ⟨f + f', (natDegree_add_le _ _).trans (max_le z z'), by rw [coeff_add, d, d'], fun t => by rw [eval_add, e, e']⟩
  | lx φ _ i =>
    obtain ⟨f, z, d, e⟩ := i
    simpa only [d, e, add_right_comm _ 1] using k φ _ f z
  | ly φ _ i =>
    obtain ⟨f, z, d, e⟩ := i
    simpa only [d, e, add_assoc] using k φ _ f z

theorem IsBihomogeneousForm₂.root [IsAlgClosed L] (h : IsBihomogeneousForm₂ a b F) (p : 0 < a + b) : ∃ x ≠ 0, F x x = 0 := by
  obtain ⟨f, -, d, e⟩ := h.poly
  by_cases c : F ![0, 1] ![0, 1] = 0
  · exact ⟨_, by simp, c⟩
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_root f (Polynomial.natDegree_pos_iff_degree_pos.1 (p.trans_le (Polynomial.le_natDegree_of_ne_zero (d ▸ c)))).ne'
  exact ⟨_, by simp, (e t).symm.trans ht⟩

theorem shape (x : V L) : x = x 1 • ![0, 1] ∨ x 0 ≠ 0 ∧ x = x 0 • ![1, x 1 / x 0] := by
  by_cases c : x 0 = 0
  · left; ext i; fin_cases i <;> simp [c]
  · refine .inr ⟨c, ?_⟩; ext i; fin_cases i <;> simp [mul_div_cancel₀ _ c]

theorem IsBihomogeneousForm₂.fin (h : IsBihomogeneousForm₂ a b F) {z} (hz : F z z ≠ 0) : ((fun x => Submodule.span L {x}) '' {x | x ≠ 0 ∧ F x x = 0}).Finite := by
  obtain ⟨f, -, d, e⟩ := h.poly
  have f0 : f ≠ 0 := by
    rintro rfl
    rcases shape z with c | ⟨-, c⟩
    · exact hz (by rw [c, h.hom, ← d]; simp)
    · exact hz (by rw [c, h.hom, ← e]; simp)
  refine (((Polynomial.finite_setOf_isRoot f0).image fun t => Submodule.span L {(![1, t] : V L)}).insert (Submodule.span L {![0, 1]})).subset ?_
  rintro _ ⟨x, ⟨x0, hx⟩, rfl⟩
  rcases shape x with c | ⟨c0, c⟩
  · left
    exact (congrArg (fun x => Submodule.span L {x}) c).trans (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ fun k => x0 (by rw [c, k, zero_smul])) _)
  · refine .inr ⟨x 1 / x 0, ?_, ?_⟩
    · rw [c, h.hom, ← e] at hx
      simpa [c0] using hx
    · exact (Submodule.span_singleton_smul_eq (IsUnit.mk0 _ c0) _).symm.trans (by rw [← c])
end MumfordTateTateForms.LG.LevelRing.R
