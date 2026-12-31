import Mathlib

noncomputable section
namespace ProPGrothendieck.SO.A.B
open Module Polynomial Filter
section
variable {F H ι : Type*} [Field F] [AddCommGroup H] [Module F H] {S N : End F H} {L : F} {k : ℕ} {ρ : ι → H →ₗ[F] F}
def weightList (L : F) (a j : ℕ) : List F := (List.range' a j).map fun i : ℕ => (i : F) * L
theorem apply_apply_eq_sub_of_commutator (a : N * S - S * N = L • N) (x : H) : S (N x) = N (S x) - L • N x := by
  have := LinearMap.congr_fun a x
  simp only [LinearMap.sub_apply, End.mul_apply, LinearMap.smul_apply] at this
  rw [← this]; abel
theorem apply_pow_sub_smul_of_commutator (a : N * S - S * N = L • N) (j : ℕ) (c : F) : ∀ x : H, S ((N ^ j) x) - c • (N ^ j) x = (N ^ j) (S x - ((j : F) * L + c) • x) := by
  induction j with
  | zero => intro x; simp
  | succ j ih =>
    intro x
    rw [pow_succ, End.mul_apply, ih, End.mul_apply, apply_apply_eq_sub_of_commutator a, map_sub N, map_smul N]
    congr 1
    rw [sub_sub, ← add_smul]
    congr 2
    push_cast; ring
variable (a : N * S - S * N = L • N) (b : N ^ (k + 1) = 0) (c : ∀ l, (∀ i, ρ i ((N ^ k) l) = 0) → (N ^ k) l = 0) (d : ∀ l, (N ^ k) l = 0 → ∃ l', N l = N (N l')) (e : ∀ i l, N l = 0 → ρ i (S l) = L * ρ i l)
include a in
theorem apply_sub_smul_eq_zero_of_ker {x : H} (h : N x = 0) (z : F) : N (S x - z • x) = 0 := by
  have := apply_apply_eq_sub_of_commutator a x
  rw [h, map_zero, smul_zero, sub_zero] at this
  rw [map_sub, map_smul, h, smul_zero, sub_zero, ← this]
include a b c e in
theorem pow_apply_sub_topWeight_eq_zero (x : H) : (N ^ k) (S x - ((k : F) * L + L) • x) = 0 := c _ fun i => by
  rw [← apply_pow_sub_smul_of_commutator a, map_sub, map_smul, e i _ (by rw [← End.mul_apply, ← pow_succ', b]; rfl), smul_eq_mul, sub_self]
include a b c d e in
theorem weightList_foldr_eq_ker_add_pow : ∀ j m : ℕ, m + j = k + 2 → ∀ l, ∃ x y, N x = 0 ∧ (weightList L m j).foldr (fun β f => S f - β • f) l = x + (N ^ j) y := by
  intro j
  induction j with
  | zero => exact fun m _ l => ⟨0, l, map_zero _, by simp [weightList]⟩
  | succ j ih =>
    intro m h l
    obtain ⟨x, y, hx, q⟩ := ih (m + 1) (by omega) l
    obtain ⟨z, hz⟩ := d _ (pow_apply_sub_topWeight_eq_zero a b c e y)
    have hm : (j : F) * L + (m : F) * L = (k : F) * L + L := by
      have : (m : F) + ((j : F) + 1) = (k : F) + 2 := by exact_mod_cast congrArg (Nat.cast : ℕ → F) h
      linear_combination L * this
    refine ⟨S x - ((m : F) * L) • x + (N ^ j) (S y - ((k : F) * L + L) • y - N z), z, ?_, ?_⟩
    · rw [map_add, apply_sub_smul_eq_zero_of_ker a hx, zero_add, ← End.mul_apply, ← pow_succ', pow_succ, End.mul_apply, map_sub, hz, sub_self, map_zero]
    · rw [weightList, List.range'_succ, List.map_cons, List.foldr_cons, ← weightList, q, map_add, smul_add, add_sub_add_comm, apply_pow_sub_smul_of_commutator a, hm, add_assoc, pow_succ (n := j), End.mul_apply, ← map_add, sub_add_cancel]
include a b c d e in
theorem weightList_foldr_mem_ker (l : H) : N ((weightList L 1 (k + 1)).foldr (fun β f => S f - β • f) l) = 0 ∧ ∀ i, ρ i ((weightList L 1 (k + 1)).foldr (fun β f => S f - β • f) l) = 0 := by
  obtain ⟨x, y, hx, q⟩ := weightList_foldr_eq_ker_add_pow a b c d e k 2 (by omega) l
  have : (weightList L 1 (k + 1)).foldr (fun β f => S f - β • f) l = S x - L • x := by
    rw [weightList, List.range'_succ, List.map_cons, List.foldr_cons, ← weightList, q, map_add, smul_add, add_sub_add_comm, apply_pow_sub_smul_of_commutator a, Nat.cast_one, one_mul, pow_apply_sub_topWeight_eq_zero a b c e, add_zero]
  rw [this]
  exact ⟨apply_sub_smul_eq_zero_of_ker a hx L, fun i => by rw [map_sub, map_smul, e i x hx, smul_eq_mul, sub_self]⟩
end
section
variable {F H : Type*} [Field F] [AddCommGroup H] [Module F H] {S γ : End F H} {M : F} {ω : H → H → F} {P : F[X]} {E : H → Prop}
theorem foldr_sub_smul_eq_aeval_prod (B : List F) (l : H) : B.foldr (fun β f => S f - β • f) l = aeval S (B.map fun β => X - C β).prod l := by
  induction B with
  | nil => simp
  | cons β B ih => rw [List.foldr_cons, ih, List.map_cons, List.prod_cons, map_mul, End.mul_apply]; simp [Algebra.algebraMap_eq_smul_one]
theorem eval_prod_X_sub_C_ne_zero₂ (B : List F) (h : ∀ β ∈ B, M ≠ β) : ((B.map fun β => X - C β).prod).eval M ≠ 0 := by
  induction B with
  | nil => simp
  | cons β B ih =>
    rw [List.map_cons, List.prod_cons, eval_mul]
    exact mul_ne_zero (by simpa [sub_eq_zero] using h β (by simp)) (ih fun β' m => h β' (by simp [m]))
theorem form_pow_adjoint (ad : ∀ x y, ω (S x) y = ω x (M • y - S y)) (n : ℕ) : ∀ x y, ω ((S ^ n) x) y = ω x (((M • (1 : End F H) - S) ^ n) y) := by
  induction n with
  | zero => intro x y; rfl
  | succ n ih => intro x y; rw [pow_succ', End.mul_apply, ad, ih, pow_succ, End.mul_apply]; rfl
theorem isCoprime_X_pow_mul_C_sub_X_pow (M0 : M ≠ 0) (PM : P.eval M ≠ 0) (m n : ℕ) : IsCoprime (X ^ m * P) ((C M - X) ^ n) := by
  have h1 : IsCoprime (X : F[X]) (C M - X) := ⟨C M⁻¹, C M⁻¹, by rw [← mul_add, add_sub_cancel, ← C_mul, inv_mul_cancel₀ M0, C_1]⟩
  have h2 : IsCoprime P (C M - X) := by
    rw [← neg_sub, IsCoprime.neg_right_iff, isCoprime_comm, (irreducible_X_sub_C M).coprime_iff_not_dvd, dvd_iff_isRoot]
    exact PM
  exact ((h1.pow_left).mul_left h2).pow_right
theorem exists_eq_aeval_of_isCoprime {P Q : F[X]} (h : IsCoprime P Q) {a : H} (z : aeval S Q a = 0) : ∃ a', a = aeval S P a' := by
  obtain ⟨A, B, e⟩ := h
  refine ⟨aeval S A a, ?_⟩
  have := congrArg (fun R => aeval S R a) e
  simp only [map_add, map_mul, map_one, LinearMap.add_apply, End.mul_apply, End.one_apply, z, map_zero, add_zero] at this
  rw [← End.mul_apply, ← map_mul, mul_comm, map_mul, End.mul_apply]
  exact this.symm
theorem fixed_of_fixed_off_weight_zero [FiniteDimensional F H] (cm : Commute γ S) (ad : ∀ x y, ω (S x) y = ω x (M • y - S y)) (iv : ∀ x y, ω (γ x) (γ y) = ω x y) (nd : ∀ x, (∀ y, ω x y = 0) → x = 0) (wa : ∀ x y z, ω x (y + z) = ω x y + ω x z)
    (ws : ∀ x y z, ω (x - y) z = ω x z - ω y z) (M0 : M ≠ 0) (PM : P.eval M ≠ 0) (ES : ∀ x, E x → E (S x)) (EP : ∀ x, E (aeval S P x)) (fx : ∀ x, E x → (∀ m, ∃ y, x = (S ^ m) y) → γ x = x) {e : H} (he : E e) : γ e = e := by
  obtain ⟨n, h1, h2⟩ := ((LinearMap.eventually_iInf_range_pow_eq S).and (LinearMap.eventually_isCompl_ker_pow_range_pow (M • (1 : End F H) - S))).exists
  have En : ∀ j, E ((S ^ j) e) := fun j => by
    induction j with
    | zero => exact he
    | succ j ih => rw [pow_succ', End.mul_apply]; exact ES _ ih
  have f1 : γ ((S ^ n) e) = (S ^ n) e := fx _ (En n) fun m => by
    have : (S ^ n) e ∈ ⨅ m, LinearMap.range (S ^ m) := h1 ▸ LinearMap.mem_range_self _ e
    obtain ⟨y, hy⟩ := (Submodule.mem_iInf _).1 this m
    exact ⟨y, hy.symm⟩
  have f2 : ∀ a, ((M • (1 : End F H) - S) ^ n) a = 0 → γ a = a := fun a z => by
    have z' : aeval S ((C M - X) ^ n) a = 0 := by simpa [Algebra.algebraMap_eq_smul_one] using z
    refine fx a ?_ fun m => ?_
    · obtain ⟨a', h⟩ := exists_eq_aeval_of_isCoprime (isCoprime_X_pow_mul_C_sub_X_pow M0 PM 0 n) z'
      rw [h]; simpa using EP a'
    · obtain ⟨a', h⟩ := exists_eq_aeval_of_isCoprime (isCoprime_X_pow_mul_C_sub_X_pow M0 PM m n) z'
      exact ⟨aeval S P a', by rw [h]; simp⟩
  have f3 : (S ^ n) (γ e - e) = 0 := by rw [map_sub, ← End.mul_apply, ← (cm.pow_right n).eq, End.mul_apply, f1, sub_self]
  refine sub_eq_zero.1 (nd _ fun y => ?_)
  obtain ⟨a, ha, b', hb, rfl⟩ := Submodule.mem_sup.1 (h2.sup_eq_top.ge (Submodule.mem_top (x := y)))
  obtain ⟨b, rfl⟩ := hb
  have w0 : ω 0 b = 0 := by simpa using ws 0 0 b
  have w1 : ω (γ e) a = ω e a := by
    conv_lhs => rw [← f2 a (LinearMap.mem_ker.1 ha)]
    exact iv e a
  rw [wa, ← form_pow_adjoint ad, f3, w0, add_zero, ws, w1, sub_self]
end
end ProPGrothendieck.SO.A.B
