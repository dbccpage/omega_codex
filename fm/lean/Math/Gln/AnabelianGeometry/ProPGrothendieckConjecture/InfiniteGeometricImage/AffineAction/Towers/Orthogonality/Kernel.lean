import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.RootMultiplicityStatements

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Polynomial
variable {𝕜 F : Type} [Field 𝕜] [CharZero 𝕜] [AddCommGroup F] [Module 𝕜 F] [FiniteDimensional 𝕜 F]
structure SymplecticSkewOperator (ω : F →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (N B : End 𝕜 F) (L : 𝕜) (k : ℕ) (R : Set F) : Prop where
  sk : ∀ x y, ω x y = -ω y x
  nd : ∀ x, (∀ y, ω x y = 0) → x = 0
  nN : ∀ x y, ω (N x) y = -ω x (N y)
  nB : ∀ x y, ω (B x) y + ω x (B y) = ((k : 𝕜) + 2) * L * ω x y
  L0 : L ≠ 0
  k0 : k ≠ 0
  h1 : N ^ (k + 1) = 0
  h2 : ∀ l, ∃ μ : ℕ, ((B - L • 1) ^ μ) ((N ^ k) l) = 0
  h3 : ∀ l, (∀ r ∈ R, ω ((N ^ k) l) r = 0) → (N ^ k) l = 0
  h4 : ∀ l, (N ^ k) l = 0 → ∃ l', N l = N (N l')
  h5 : ∀ x, N (B x) - B (N x) = L • N x
  h6 : ∀ l, N l = 0 → ∀ r ∈ R, ω (B l) r = L * ω l r
def closedRootOrthogonalSet (ω : F →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (N B : End 𝕜 F) (R : Set F) : Set F := {l | N l = 0 ∧ (∀ r ∈ R, ω l r = 0) ∧ ∀ m : ℕ, ∃ l', l = (B ^ m) l'}
def laP (ω : F →ₗ[𝕜] F →ₗ[𝕜] 𝕜) (N B : End 𝕜 F) (R : Set F) : Submodule 𝕜 F := LinearMap.ker N ⊓ ⨅ l ∈ closedRootOrthogonalSet ω N B R, LinearMap.ker (ω l)
omit [CharZero 𝕜] [FiniteDimensional 𝕜 F] in
theorem mem_kernel_orthogonal_iff {ω : F →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {N B : End 𝕜 F} {R : Set F} {y : F} : y ∈ laP ω N B R ↔ N y = 0 ∧ ∀ l ∈ closedRootOrthogonalSet ω N B R, ω l y = 0 := by simp [laP, Submodule.mem_iInf]
omit [CharZero 𝕜] [FiniteDimensional 𝕜 F] in
theorem aeval_apply_mem_of_invariant {B : End 𝕜 F} (S : Submodule 𝕜 F) (h : ∀ x ∈ S, B x ∈ S) (f : 𝕜[X]) : ∀ x ∈ S, aeval B f x ∈ S := by
  have pw : ∀ (n : ℕ), ∀ x ∈ S, (B ^ n) x ∈ S := fun n => by
    induction n with
    | zero => intro x hx; simpa using hx
    | succ n i => intro x hx; rw [pow_succ', End.mul_apply]; exact h _ (i x hx)
  induction f using Polynomial.induction_on' with
  | add f g a b => intro x hx; rw [map_add, LinearMap.add_apply]; exact add_mem (a x hx) (b x hx)
  | monomial n c => intro x hx; rw [aeval_monomial, End.mul_apply, Module.algebraMap_end_apply]; exact S.smul_mem _ (pw n x hx)
omit [CharZero 𝕜] in
theorem exists_pow_apply_mem_range_pow (B : End 𝕜 F) : ∃ d : ℕ, ∀ z m, ∃ l', (B ^ d) z = (B ^ m) l' := by
  obtain ⟨d, h⟩ := (LinearMap.eventually_iInf_range_pow_eq B).exists
  exact ⟨d, fun z m => by
    have t : (B ^ d) z ∈ ⨅ m, LinearMap.range (B ^ m) := h ▸ LinearMap.mem_range_self _ z
    obtain ⟨l', e⟩ := (Submodule.mem_iInf _).1 t m
    exact ⟨l', e.symm⟩⟩
variable {ω : F →ₗ[𝕜] F →ₗ[𝕜] 𝕜} {N B : End 𝕜 F} {L : 𝕜} {k : ℕ} {R : Set F} (D : SymplecticSkewOperator ω N B L k R)
include D
omit [CharZero 𝕜] [FiniteDimensional 𝕜 F]
theorem exists_pow_apply_eq_top_pow_of_ker : ∀ (c j : ℕ) (x : F), 1 ≤ j → j + c = k → N ((N ^ j) x) = 0 → ∃ x', (N ^ j) x = (N ^ k) x' := by
  intro c
  induction c with
  | zero => intro j x _ e _; exact ⟨x, by rw [← e, add_zero]⟩
  | succ c ih =>
    intro j x j1 e h
    have z : (N ^ k) x = 0 := by rw [show k = c + (j + 1) by omega, pow_add, End.mul_apply, pow_succ', End.mul_apply, h, map_zero]
    obtain ⟨x₁, e₁⟩ := D.h4 x z
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    have t : (N ^ (i + 1)) x = (N ^ (i + 1 + 1)) x₁ := by
      rw [pow_succ, End.mul_apply, e₁, pow_succ N (i + 1), End.mul_apply, pow_succ N i, End.mul_apply]
    obtain ⟨x', e'⟩ := ih (i + 1 + 1) x₁ (by omega) (by omega) (by rw [← t]; exact h)
    exact ⟨x', t.trans e'⟩
theorem apply_apply_eq_zero_of_apply_eq_zero {x : F} (h : N x = 0) : N (B x) = 0 := by
  have := D.h5 x
  rwa [h, map_zero, sub_zero, smul_zero] at this
theorem apply_mem_closedRootOrthogonalSet {l : F} (h : l ∈ closedRootOrthogonalSet ω N B R) : B l ∈ closedRootOrthogonalSet ω N B R :=
  ⟨apply_apply_eq_zero_of_apply_eq_zero D h.1, fun r hr => by rw [D.h6 l h.1 r hr, h.2.1 r hr, mul_zero], fun m => by
    obtain ⟨l', e⟩ := h.2.2 m
    exact ⟨B l', by rw [e, ← End.mul_apply, ← End.mul_apply, ← pow_succ', ← pow_succ]⟩⟩
theorem apply_sub_smul_one_shift (β : 𝕜) (x : F) : N ((B - β • 1) x) = (B - (β - L) • 1) (N x) := by
  have := D.h5 x
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul, sub_smul]
  rw [eq_add_of_sub_eq this]
  abel
theorem pow_apply_sub_smul_shift (β : 𝕜) (j : ℕ) (x : F) : (N ^ j) ((B - β • 1) x) = (B - (β - j * L) • 1) ((N ^ j) x) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', End.mul_apply, End.mul_apply, ih, apply_sub_smul_one_shift D, show β - (j : 𝕜) * L - L = β - ((j + 1 : ℕ) : 𝕜) * L by push_cast; ring]
theorem pow_apply_sub_smul_one_pow_shift (β : 𝕜) (μ : ℕ) : ∀ x : F, (N ^ k) (((B - β • 1) ^ μ) x) = ((B - (β - k * L) • 1) ^ μ) ((N ^ k) x) := by
  induction μ with
  | zero => intro x; simp
  | succ μ ih => intro x; rw [pow_succ, End.mul_apply, ih, pow_apply_sub_smul_shift D, pow_succ, End.mul_apply]
theorem form_sub_smul_one_adjoint (β : 𝕜) (x y : F) : ω ((B - β • 1) x) y = -ω x ((B - (((k : 𝕜) + 2) * L - β) • 1) y) := by
  have := D.nB x y
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul, smul_eq_mul]
  linear_combination this
theorem form_sub_smul_one_pow_adjoint (β : 𝕜) (μ : ℕ) : ∀ x y : F, ω (((B - β • 1) ^ μ) x) y = (-1) ^ μ * ω x (((B - (((k : 𝕜) + 2) * L - β) • 1) ^ μ) y) := by
  induction μ with
  | zero => intro x y; simp
  | succ μ ih => intro x y; rw [pow_succ', End.mul_apply, form_sub_smul_one_adjoint D, ih, pow_succ (B - _), End.mul_apply]; ring
theorem apply_mem_laP {y : F} (h : y ∈ laP ω N B R) : B y ∈ laP ω N B R := by
  rw [mem_kernel_orthogonal_iff] at h ⊢
  refine ⟨apply_apply_eq_zero_of_apply_eq_zero D h.1, fun l hl => ?_⟩
  have := D.nB l y
  rw [h.2 _ (apply_mem_closedRootOrthogonalSet D hl), h.2 l hl, zero_add, mul_zero] at this
  exact this
theorem sub_smul_one_mem_kernel_orthogonal (β : 𝕜) {y : F} (h : y ∈ laP ω N B R) : (B - β • 1) y ∈ laP ω N B R := sub_mem (apply_mem_laP D h) (Submodule.smul_mem _ _ h)
theorem sub_smul_pow_apply_mem_laP (β : 𝕜) (n : ℕ) : ∀ {y : F}, y ∈ laP ω N B R → ((B - β • 1) ^ n) y ∈ laP ω N B R := by
  induction n with
  | zero => intro y h; simpa using h
  | succ n i => intro y h; rw [pow_succ', End.mul_apply]; exact sub_smul_one_mem_kernel_orthogonal D β (i h)
theorem mem_closedRootOrthogonalSet_of_ker {d : ℕ} (hd : ∀ z m, ∃ l', (B ^ d) z = (B ^ m) l') {x : F} (h : N x = 0) : (B - L • 1) (((B - (0 : 𝕜) • 1) ^ d) x) ∈ closedRootOrthogonalSet ω N B R ∧ ((B - (0 : 𝕜) • 1) ^ d) ((B - L • 1) x) ∈ closedRootOrthogonalSet ω N B R := by
  have cm : ∀ z, (B ^ d) ((B - L • 1) z) = (B - L • 1) ((B ^ d) z) := fun z => by
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, End.one_apply, map_sub, map_smul]
    rw [← End.mul_apply, ← End.mul_apply, ← pow_succ, ← pow_succ']
  have kn : ∀ n : ℕ, N ((B ^ n) x) = 0 := fun n => by
    induction n with
    | zero => simpa using h
    | succ n i => rw [pow_succ', End.mul_apply]; exact apply_apply_eq_zero_of_apply_eq_zero D i
  have a : (B - L • 1) ((B ^ d) x) ∈ closedRootOrthogonalSet ω N B R := ⟨by rw [apply_sub_smul_one_shift D, kn, map_zero], fun r hr => by
    rw [LinearMap.sub_apply, map_sub, LinearMap.sub_apply, D.h6 _ (kn d) r hr]
    simp, fun m => by rw [← cm]; exact hd _ m⟩
  rw [zero_smul, sub_zero, cm]
  exact ⟨a, a⟩
end ProPGrothendieck.SO.A.B
