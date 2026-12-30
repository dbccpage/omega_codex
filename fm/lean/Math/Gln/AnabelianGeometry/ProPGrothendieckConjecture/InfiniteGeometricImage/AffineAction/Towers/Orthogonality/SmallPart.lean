import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Towers.Orthogonality.Kernel

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Polynomial
variable {𝕜 F : Type} [Field 𝕜] [CharZero 𝕜] [AddCommGroup F] [Module 𝕜 F] [FiniteDimensional 𝕜 F]
variable {ω : F →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {N B : End 𝕜 F} {L : 𝕜} {k : ℕ} {R : Set F} (D : SymplecticSkewOperator ω N B L k R)
omit [CharZero 𝕜] [AddCommGroup F] [Module 𝕜 F] [FiniteDimensional 𝕜 F] in
theorem isCoprime_X_sub_C_of_ne {a b : 𝕜} (h : a ≠ b) : IsCoprime (X - C a) (X - C b) := isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.2 h).isUnit
include D
omit [FiniteDimensional 𝕜 F] in
theorem add_two_mul_weight_ne : ((k : 𝕜) + 2) * L ≠ 0 ∧ ((k : 𝕜) + 2) * L ≠ L ∧ ((k : 𝕜) + 2) * L - L ≠ 0 ∧ ((k : 𝕜) + 2) * L - L ≠ L := by
  have k0 : (k : 𝕜) ≠ 0 := Nat.cast_ne_zero.2 D.k0
  have k1 : (k : 𝕜) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have k2 : (k : 𝕜) + 2 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (k + 1)
  refine ⟨mul_ne_zero k2 D.L0, fun e => mul_ne_zero k1 D.L0 (by linear_combination e), fun e => mul_ne_zero k1 D.L0 (by linear_combination e), fun e => mul_ne_zero k0 D.L0 (by linear_combination e)⟩
omit [CharZero 𝕜] [FiniteDimensional 𝕜 F] D in
theorem aeval_X_sub_C_eq_sub_smul_one (B : End 𝕜 F) (β : 𝕜) : aeval B (X - C β) = B - β • 1 := by rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one]
theorem form_eq_zero_of_mem_kernel_orthogonal {a κ : F} (ha : a ∈ laP ω N B R) (hκ : κ ∈ laP ω N B R) : ω κ a = 0 := by
  obtain ⟨d, hd⟩ := exists_pow_apply_mem_range_pow B
  obtain ⟨n1, n2, n3, n4⟩ := add_two_mul_weight_ne D
  obtain ⟨c₀, h0⟩ : ∃ c₀, ((k : 𝕜) + 2) * L = c₀ := ⟨_, rfl⟩
  obtain ⟨c₁, h1⟩ : ∃ c₁, c₀ - L = c₁ := ⟨_, rfl⟩
  rw [h0] at n1 n2 n3 n4
  rw [h1] at n3 n4
  obtain ⟨α, β, e⟩ : IsCoprime ((X - C c₀) ^ d * (X - C c₁)) ((X - C (0 : 𝕜)) ^ d * (X - C L)) :=
    IsCoprime.mul_left (IsCoprime.mul_right (isCoprime_X_sub_C_of_ne n1).pow (isCoprime_X_sub_C_of_ne n2).pow_left) (IsCoprime.mul_right (isCoprime_X_sub_C_of_ne n3).pow_right (isCoprime_X_sub_C_of_ne n4))
  rw [mul_comm α, mul_comm β] at e
  have e' := congrArg (fun f => aeval B f κ) e
  simp only [map_add, map_mul, map_pow, aeval_X_sub_C_eq_sub_smul_one, map_one, LinearMap.add_apply, End.mul_apply, End.one_apply] at e'
  have za := aeval_apply_mem_of_invariant _ (fun x hx => apply_mem_laP D hx) α κ hκ
  have zb := aeval_apply_mem_of_invariant _ (fun x hx => apply_mem_laP D hx) β κ hκ
  rw [← e', map_add, LinearMap.add_apply, form_sub_smul_one_pow_adjoint D, form_sub_smul_one_adjoint D, h0, sub_self, ← h1, sub_sub_cancel, D.sk, (mem_kernel_orthogonal_iff.1 za).2 _ (mem_closedRootOrthogonalSet_of_ker D hd (mem_kernel_orthogonal_iff.1 ha).1).1,
    (mem_kernel_orthogonal_iff.1 ha).2 _ (mem_closedRootOrthogonalSet_of_ker D hd (mem_kernel_orthogonal_iff.1 zb).1).2]
  simp
theorem mem_range_pow_of_mem_kernel_orthogonal {a : F} (ha : a ∈ laP ω N B R) (m : ℕ) : ∃ l', a = (B ^ m) l' := by
  obtain ⟨d, hd⟩ := exists_pow_apply_mem_range_pow B
  obtain ⟨n1, n2, n3, n4⟩ := add_two_mul_weight_ne D
  obtain ⟨c₀, h0⟩ : ∃ c₀, ((k : 𝕜) + 2) * L = c₀ := ⟨_, rfl⟩
  obtain ⟨c₁, h1⟩ : ∃ c₁, c₀ - L = c₁ := ⟨_, rfl⟩
  rw [h0] at n1 n2 n3 n4
  rw [h1] at n3 n4
  obtain ⟨a', ea⟩ : ∃ a', a' = ((B - c₀ • 1) ^ d) ((B - c₁ • 1) a) := ⟨_, rfl⟩
  have aP : a' ∈ laP ω N B R := ea ▸ sub_smul_pow_apply_mem_laP D _ d (sub_smul_one_mem_kernel_orthogonal D _ ha)
  have s1 : ∀ x, N x = 0 → ω a' x = 0 := fun x hx => by
    rw [ea, form_sub_smul_one_pow_adjoint D, form_sub_smul_one_adjoint D, h0, sub_self, ← h1, sub_sub_cancel, D.sk, (mem_kernel_orthogonal_iff.1 ha).2 _ (mem_closedRootOrthogonalSet_of_ker D hd hx).1]
    simp
  have s3 : ∀ z, (N ^ k) z = 0 → ω a' z = 0 := fun z hz => by
    obtain ⟨z₁, e₁⟩ := D.h4 z hz
    have t : ω a' (N z₁) = 0 := by
      have := D.nN a' z₁
      rw [(mem_kernel_orthogonal_iff.1 aP).1, map_zero, LinearMap.zero_apply] at this
      exact neg_eq_zero.1 this.symm
    rw [show z = (z - N z₁) + N z₁ by abel, map_add, t, s1 _ (by rw [map_sub, e₁, sub_self]), add_zero]
  have s4 : ((B - L • 1) ^ finrank 𝕜 F) a' = 0 := D.nd _ fun y => by
    rw [form_sub_smul_one_pow_adjoint D, s3 _ (by
      rw [pow_apply_sub_smul_one_pow_shift D, show ((k : 𝕜) + 2) * L - L - k * L = L by ring]
      obtain ⟨μ, h⟩ := D.h2 y
      exact End.ker_pow_le_ker_pow_finrank _ μ h), mul_zero]
  obtain ⟨α, β, e⟩ : IsCoprime ((X - C (0 : 𝕜)) ^ m) ((X - C L) ^ finrank 𝕜 F * ((X - C c₀) ^ d * (X - C c₁))) :=
    IsCoprime.mul_right (isCoprime_X_sub_C_of_ne D.L0.symm).pow (IsCoprime.mul_right (isCoprime_X_sub_C_of_ne n1.symm).pow (isCoprime_X_sub_C_of_ne n3.symm).pow_left)
  rw [mul_comm α] at e
  have e' := congrArg (fun f => aeval B f a) e
  simp only [map_add, map_mul, map_pow, aeval_X_sub_C_eq_sub_smul_one, map_one, LinearMap.add_apply, End.mul_apply, End.one_apply] at e'
  rw [← ea, s4, map_zero, add_zero, zero_smul, sub_zero] at e'
  exact ⟨_, e'.symm⟩
variable {R' : Set F} (h7 : ∀ l, N l = 0 → (∀ r ∈ R', ω l r = 0) → ∀ r ∈ R, ω l r = 0) {Hh A : Submodule 𝕜 F} (hN : ∀ x ∈ Hh, N x ∈ Hh) (aN : ∀ x ∈ A, N x ∈ A)
  (h10 : ∀ r ∈ R', ∃ (n₀ : 𝕜) (ζ : F), n₀ ≠ 0 ∧ ζ ∈ Hh ∧ (N ^ k) ζ = 0 ∧ ∀ x ∈ Hh, x ∈ A → n₀ * ω x r = ω x ζ)
include h7 hN aN h10
omit [CharZero 𝕜] [FiniteDimensional 𝕜 F] in
theorem pow_apply_eq_zero_of_le_add {a : F} (ha : a ∈ Hh) (hA : a ∈ A) : ∀ c j : ℕ, 1 ≤ j → k + 1 ≤ j + c → (N ^ j) a = 0 := by
  have pw : ∀ (S : Submodule 𝕜 F), (∀ x ∈ S, N x ∈ S) → a ∈ S → ∀ n : ℕ, (N ^ n) a ∈ S := fun S h m n => by
    induction n with
    | zero => simpa using m
    | succ n i => rw [pow_succ', End.mul_apply]; exact h _ i
  intro c
  induction c with
  | zero => intro j _ h; rw [pow_eq_zero_of_le (show k + 1 ≤ j from h) D.h1, LinearMap.zero_apply]
  | succ c ih =>
    intro j j1 h
    by_cases t : k + 1 ≤ j
    · rw [pow_eq_zero_of_le t D.h1, LinearMap.zero_apply]
    have n1 : N ((N ^ j) a) = 0 := by rw [← End.mul_apply, ← pow_succ']; exact ih (j + 1) (by omega) (by omega)
    obtain ⟨a', e⟩ := exists_pow_apply_eq_top_pow_of_ker D (k - j) j a j1 (by omega) n1
    rw [e]
    apply D.h3
    rw [← e]
    refine h7 _ n1 fun r hr => ?_
    obtain ⟨n₀, ζ, n0, -, zk, q⟩ := h10 r hr
    obtain ⟨ζ₁, e₁⟩ := D.h4 ζ zk
    have q' := q _ (pw Hh hN ha j) (pw A aN hA j)
    have t1 : ω ((N ^ j) a) (N ζ₁) = 0 := by
      have := D.nN ((N ^ j) a) ζ₁
      rw [n1, map_zero, LinearMap.zero_apply] at this
      exact neg_eq_zero.1 this.symm
    have t2 : ω ((N ^ j) a) (ζ - N ζ₁) = 0 := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
      rw [pow_succ', End.mul_apply, D.nN, map_sub, e₁, sub_self, map_zero, neg_zero]
    rw [show ζ = (ζ - N ζ₁) + N ζ₁ by abel, map_add, t1, t2, add_zero] at q'
    exact (mul_eq_zero.1 q').resolve_left n0
theorem orthogonal_all_of_orthogonal_smallPart (h8 : ∀ l ∈ closedRootOrthogonalSet ω N B R, ∀ y ∈ Hh, ω l y = 0) {a : F} (ha : a ∈ Hh) (hA : a ∈ A) : ∀ y ∈ Hh, ω a y = 0 := by
  have Na : N a = 0 := by simpa using pow_apply_eq_zero_of_le_add D h7 hN aN h10 ha hA k 1 le_rfl (by omega)
  have aP : a ∈ laP ω N B R := mem_kernel_orthogonal_iff.2 ⟨Na, fun l hl => h8 l hl a ha⟩
  have aR : ∀ r ∈ R', ω a r = 0 := fun r hr => by
    obtain ⟨n₀, ζ, n0, hζ, zk, q⟩ := h10 r hr
    obtain ⟨ζ₁, e₁⟩ := D.h4 ζ zk
    have nz : ∀ l, N l = 0 → ω l (N ζ₁) = 0 := fun l hl => by
      have := D.nN l ζ₁
      rw [hl, map_zero, LinearMap.zero_apply] at this
      exact neg_eq_zero.1 this.symm
    have κP : ζ - N ζ₁ ∈ laP ω N B R := mem_kernel_orthogonal_iff.2 ⟨by rw [map_sub, e₁, sub_self], fun l hl => by rw [map_sub, h8 l hl ζ hζ, nz l hl.1, sub_zero]⟩
    have q' := q a ha hA
    rw [show ζ = (ζ - N ζ₁) + N ζ₁ by abel, map_add, nz a Na, add_zero, form_eq_zero_of_mem_kernel_orthogonal D κP aP] at q'
    exact (mul_eq_zero.1 q').resolve_left n0
  exact h8 a ⟨Na, h7 a Na aR, mem_range_pow_of_mem_kernel_orthogonal D aP⟩
end ProPGrothendieck.SO.A.B
