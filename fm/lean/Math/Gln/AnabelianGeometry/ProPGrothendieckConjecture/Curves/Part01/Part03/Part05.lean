import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Statements.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter Matrix
section
variable {p : ℕ} [hp : Fact p.Prime] {R : Type} [Ring R] [Algebra ℤ_[p] R]
variable (p) in
theorem g2_pow (a : R) (n : ℕ) : ∃ c, (1 + a) ^ n = 1 + (n : ℤ_[p]) • a + a * a * c := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n h =>
    obtain ⟨c, h⟩ := h
    refine ⟨c + (n : ℤ_[p]) • 1 + a * c, ?_⟩
    rw [pow_succ', h]
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, mul_assoc, Nat.cast_succ]
    module
variable (p) in
def leadingTermSubmodule (H : Submonoid R) (e k : ℕ) : Submodule ℤ_[p] R where
  carrier := {X | ∃ Y, 1 + (p : ℤ_[p]) ^ (e + k) • (X + (p : ℤ_[p]) ^ e • Y) ∈ H}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun {X X'} ⟨Y, a⟩ ⟨Y', b⟩ => ⟨Y + Y' + (p : ℤ_[p]) ^ k • ((X + (p : ℤ_[p]) ^ e • Y) * (X' + (p : ℤ_[p]) ^ e • Y')), by
    convert mul_mem a b using 1
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    module⟩
  smul_mem' := fun c X ⟨Y, a⟩ => by
    obtain ⟨t, o⟩ := Ideal.mem_span_singleton'.1 (PadicInt.appr_spec e c)
    obtain ⟨w, h⟩ := g2_pow p ((p : ℤ_[p]) ^ (e + k) • (X + (p : ℤ_[p]) ^ e • Y)) (c.appr e)
    refine ⟨(c.appr e : ℤ_[p]) • Y - t • X + (p : ℤ_[p]) ^ k • ((X + (p : ℤ_[p]) ^ e • Y) * (X + (p : ℤ_[p]) ^ e • Y) * w), ?_⟩
    convert pow_mem a (c.appr e) using 1
    rw [h, smul_mul_smul_comm, smul_mul_assoc]
    generalize (c.appr e : ℤ_[p]) = n at o
    obtain rfl := eq_sub_iff_add_eq.1 o
    module
variable {H : Submonoid R} {e k k' : ℕ}
theorem g2_up {X : R} (h : X ∈ leadingTermSubmodule p H e (k + 1)) (m : ℕ) : X ∈ leadingTermSubmodule p H e (k + m + 1) := by
  induction m with
  | zero => exact h
  | succ m h =>
    obtain ⟨Y, a⟩ := h
    obtain ⟨w, h⟩ := g2_pow p ((p : ℤ_[p]) ^ (e + (k + m + 1)) • (X + (p : ℤ_[p]) ^ e • Y)) p
    refine ⟨Y + (p : ℤ_[p]) ^ (k + m) • ((X + (p : ℤ_[p]) ^ e • Y) * (X + (p : ℤ_[p]) ^ e • Y) * w), ?_⟩
    convert pow_mem a p using 1
    rw [h, smul_mul_smul_comm, smul_mul_assoc]
    module
theorem g2_inv {a : R} (h : 1 + (p : ℤ_[p]) • a ∈ H) (m : ℕ) : ∃ u ∈ H, ∃ b, (1 + (p : ℤ_[p]) • a) * u = 1 + (p : ℤ_[p]) ^ (m + 1) • b := by
  induction m with
  | zero => exact ⟨1, H.one_mem, a, by simp⟩
  | succ m i =>
    obtain ⟨u, o, b, i⟩ := i
    obtain ⟨w, t⟩ := g2_pow p ((p : ℤ_[p]) ^ (m + 1) • b) p
    refine ⟨u * (_ * u) ^ (p - 1), mul_mem o (pow_mem (mul_mem h o) _), b + (p : ℤ_[p]) ^ m • (b * b * w), ?_⟩
    rw [← mul_assoc, mul_pow_sub_one hp.1.ne_zero, i, t, smul_mul_smul_comm, smul_mul_assoc]
    module
theorem commutator_mem_leadingTermSubmodule {X X' : R} (h : X ∈ leadingTermSubmodule p H e (k + 1)) (h' : X' ∈ leadingTermSubmodule p H e (k + 1)) : X * X' - X' * X ∈ leadingTermSubmodule p H e (e + 2 * k + 1 + 1) := by
  obtain ⟨Y, a⟩ := h
  obtain ⟨Y', a'⟩ := h'
  obtain ⟨T, t⟩ : ∃ T, (X + (p : ℤ_[p]) ^ e • Y) * (X' + (p : ℤ_[p]) ^ e • Y') - (X' + (p : ℤ_[p]) ^ e • Y') * (X + (p : ℤ_[p]) ^ e • Y) = X * X' - X' * X + (p : ℤ_[p]) ^ e • T :=
    ⟨X * Y' + Y * X' - X' * Y - Y' * X + (p : ℤ_[p]) ^ e • (Y * Y' - Y' * Y), by
      simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc]
      module⟩
  generalize X + _ = x at a t
  generalize X' + _ = y at a' t
  rw [← sub_eq_iff_eq_add.2 t]
  obtain ⟨w, s⟩ : ∃ w, (1 + (p : ℤ_[p]) ^ (e + (k + 1)) • y) * (1 + (p : ℤ_[p]) ^ (e + (k + 1)) • x) = 1 + (p : ℤ_[p]) • (p : ℤ_[p]) ^ e • w :=
    ⟨(p : ℤ_[p]) ^ k • (x + y + (p : ℤ_[p]) ^ (e + (k + 1)) • (y * x)), by
      simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
      module⟩
  obtain ⟨u, o, b, i⟩ := g2_inv (s ▸ mul_mem a' a) (3 * e + 2 * k + 1)
  have j := congrArg ((x * y - y * x) * ·) i
  rw [← s] at i
  refine ⟨T + b + (p : ℤ_[p]) ^ (2 * e + 2 * k + 2) • ((x * y - y * x) * b) - (p : ℤ_[p]) • ((x * y - y * x) * (w * u)), ?_⟩
  convert mul_mem (mul_mem a a') o using 1
  simp only [mul_add, add_mul, sub_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc] at i j ⊢
  linear_combination (norm := module) -i - (p : ℤ_[p]) ^ (2 * e + 2 * k + 2) • j
theorem g2_ap (h : ∀ X, X ∈ leadingTermSubmodule p H 1 (k + 1)) (Z : R) (m : ℕ) : ∃ W, 1 + (p : ℤ_[p]) ^ (k + 2) • Z + (p : ℤ_[p]) ^ m • (p : ℤ_[p]) ^ (k + 2) • W ∈ H := by
  induction m with
  | zero => exact ⟨-Z, by simp⟩
  | succ m i =>
    obtain ⟨W, i⟩ := i
    obtain ⟨Y, a⟩ := g2_up (h (-W)) m
    refine ⟨Y + (p : ℤ_[p]) ^ (k + 1) • ((Z + (p : ℤ_[p]) ^ m • W) * (-W + (p : ℤ_[p]) ^ 1 • Y)), ?_⟩
    convert mul_mem i a using 1
    simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc]
    module
end
theorem g2_sd {i j k l : ℕ} (n : i ≠ j) (h : 2 ^ i + 2 ^ l = 2 ^ k + 2 ^ j) : k = i ∧ l = j := by
  have t : ∀ a b : ℕ, 0 < 2 ^ a ∧ (a = b ∧ 2 ^ a = 2 ^ b ∨ 2 ^ a * 2 ≤ 2 ^ b ∨ 2 ^ b * 2 ≤ 2 ^ a) := fun a b => ⟨Nat.two_pow_pos a, (lt_trichotomy a b).elim (fun o => .inr (.inl (Nat.pow_le_pow_right two_pos o)))
    fun o => o.imp (fun o => ⟨o, by rw [o]⟩) fun o => .inr (Nat.pow_le_pow_right two_pos o)⟩
  have := t i k
  have := t k l
  have := t l j
  have := t j i
  generalize 2 ^ i = x, 2 ^ j = y, 2 ^ k = z, 2 ^ l = w at *
  omega
theorem g2_sat {S : Type} [CommRing S] [IsDomain S] [CharZero S] {d : ℕ} (V : Submodule S (Matrix (Fin d) (Fin d) S)) (a : diagonal (fun i => 2 ^ i.1) ∈ V) (b : of (fun _ _ => 1) ∈ V)
    (c : ∀ X ∈ V, ∀ Y ∈ V, X * Y - Y * X ∈ V) (s : ∀ t : S, t ≠ 0 → ∀ X, t • X ∈ V → X ∈ V) (i j : Fin d) : single i j 1 ∈ V := by
  have u : ∀ T : Finset (Fin d × Fin d), of (fun i j => ∏ t ∈ T, ((2 : S) ^ i.1 - 2 ^ j.1 - (2 ^ t.1.1 - 2 ^ t.2.1))) ∈ V := fun T => by
    induction T using Finset.induction_on with
    | empty => simpa using b
    | insert t T n h =>
      convert sub_mem (c _ a _ h) (V.smul_mem (2 ^ t.1.1 - 2 ^ t.2.1) h) using 1
      ext i j
      simp only [of_apply, Finset.prod_insert n, Matrix.sub_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
      ring
  have v : ∀ i j, i ≠ j → single i j 1 ∈ V := fun i j n => s (∏ t ∈ Finset.univ.erase (i, j), ((2 : S) ^ i.1 - 2 ^ j.1 - (2 ^ t.1.1 - 2 ^ t.2.1))) (Finset.prod_ne_zero_iff.2 fun t m o => by
    have := g2_sd (Fin.val_injective.ne n) (k := t.1) (l := t.2) (Nat.cast_injective (R := S) (by push_cast; linear_combination o))
    exact (Finset.mem_erase.1 m).1 (Prod.ext (Fin.ext this.1) (Fin.ext this.2))) _ (by
      convert u (Finset.univ.erase (i, j)) using 1
      ext x y
      by_cases o : i = x ∧ j = y
      · obtain ⟨rfl, rfl⟩ := o
        simp
      · rw [Matrix.smul_apply, single_apply_of_ne _ _ _ _ _ o, smul_zero]
        exact (Finset.prod_eq_zero (i := (x, y)) (by simpa [eq_comm] using o) (sub_self _)).symm)
  obtain rfl | n := eq_or_ne i j
  swap
  · exact v i j n
  have w : ∀ x y, (if x = y then single i i 1 else 0) - single x y 1 ∈ V := fun x y => by
    split_ifs with o
    · obtain rfl := o
      obtain rfl | n := eq_or_ne i x
      · simp
      · simpa using c _ (v i x n) _ (v x i n.symm)
    · simpa using v x y o
  refine s d (Nat.cast_ne_zero.2 i.pos.ne') _ ?_
  convert add_mem (sum_mem fun x (_ : x ∈ Finset.univ) => sum_mem fun y (_ : y ∈ Finset.univ) => w x y) b using 1
  rw [matrix_eq_sum_single (of _)]
  simp [Nat.cast_smul_eq_nsmul]
theorem g2_gen (p d : ℕ) [Fact p.Prime] : ∃ (A : Fin 2 → Matrix (Fin d) (Fin d) ℤ_[p]) (c : ℕ), ∀ V : Submodule ℤ_[p] (Matrix (Fin d) (Fin d) ℤ_[p]), (∀ i, A i ∈ V) ∧ (∀ X ∈ V, ∀ Y ∈ V, X * Y - Y * X ∈ V) →
    ∀ i j, (p : ℤ_[p]) ^ c • single i j 1 ∈ V := by
  let A : Fin 2 → Matrix (Fin d) (Fin d) ℤ_[p] := ![diagonal (fun i => 2 ^ i.1), of (fun _ _ => 1)]
  let P (V : Submodule ℤ_[p] (Matrix (Fin d) (Fin d) ℤ_[p])) := (∀ i, A i ∈ V) ∧ ∀ X ∈ V, ∀ Y ∈ V, X * Y - Y * X ∈ V
  choose a a0 ha using g2_sat ⟨⟨⟨{X | ∃ t ≠ (0 : ℤ_[p]), ∀ V, P V → t • X ∈ V}, fun ⟨s, a, b⟩ ⟨t, c, e⟩ => ⟨s * t, mul_ne_zero a c, fun V v => by
    convert add_mem (V.smul_mem t (b V v)) (V.smul_mem s (e V v)) using 1; module⟩⟩, ⟨1, one_ne_zero, by simp⟩⟩, fun c X ⟨s, a, b⟩ => ⟨s, a, fun V v => smul_comm c s X ▸ V.smul_mem c (b V v)⟩⟩
    ⟨1, one_ne_zero, fun V v => V.smul_mem _ (v.1 0)⟩ ⟨1, one_ne_zero, fun V v => V.smul_mem _ (v.1 1)⟩ (fun X ⟨s, a, b⟩ Y ⟨t, c, e⟩ => ⟨s * t, mul_ne_zero a c, fun V v => by
      convert v.2 _ (b V v) _ (e V v) using 1
      rw [smul_mul_smul_comm, smul_mul_smul_comm]; module⟩) fun t n X ⟨s, a, b⟩ => ⟨s * t, mul_ne_zero a n, fun V v => mul_smul s t X ▸ b V v⟩
  have n : ∏ t : Fin d × Fin d, a t.1 t.2 ≠ 0 := Finset.prod_ne_zero_iff.2 fun t _ => a0 _ _
  refine ⟨A, (∏ t : Fin d × Fin d, a t.1 t.2).valuation, fun V v i j => ?_⟩
  obtain ⟨t, o⟩ := Units.dvd_mul_left.1 ((Finset.dvd_prod_of_mem (fun t : Fin d × Fin d => a t.1 t.2) (Finset.mem_univ (i, j))).trans (PadicInt.unitCoeff_spec n).dvd)
  rw [o, mul_comm, mul_smul]
  exact V.smul_mem _ (ha i j V v)
theorem g2_holds : G2 := by
  intro p d hp _
  obtain ⟨A, c, h⟩ := g2_gen p d
  have up : ∀ X k, (∀ H, (∀ i, A i ∈ leadingTermSubmodule p H (c + 1) 1) → X ∈ leadingTermSubmodule p H (c + 1) (k + 1)) → ∀ᶠ k in atTop, ∀ H, (∀ i, A i ∈ leadingTermSubmodule p H (c + 1) 1) → X ∈ leadingTermSubmodule p H (c + 1) (k + 1) := fun X k o =>
    eventually_atTop.2 ⟨k, fun m n H a => Nat.add_sub_cancel' n ▸ g2_up (o H a) (m - k)⟩
  have := h ⟨⟨⟨{X | ∀ᶠ k in atTop, ∀ H, (∀ i, A i ∈ leadingTermSubmodule p H (c + 1) 1) → X ∈ leadingTermSubmodule p H (c + 1) (k + 1)}, fun a b => (a.and b).mono fun k o H t => add_mem (o.1 H t) (o.2 H t)⟩,
    .of_forall fun k H _ => zero_mem _⟩, fun c X a => a.mono fun k o H t => Submodule.smul_mem _ _ (o H t)⟩ ⟨fun i => up _ 0 fun H a => a i, fun X a Y b => by
      obtain ⟨k, o⟩ := (a.and b).exists
      exact up _ _ fun H t => commutator_mem_leadingTermSubmodule (o.1 H t) (o.2 H t)⟩
  obtain ⟨k, o⟩ := (eventually_all.2 fun i => eventually_all.2 (this i)).exists
  refine ⟨fun i => (p : ℤ_[p]) ^ (c + 1) • A i, 2 * c + k + 1 + 1, fun B Z => ?_⟩
  generalize hH : Submonoid.closure (M := Matrix (Fin d) (Fin d) ℤ_[p]) _ = H
  have a : ∀ i, A i ∈ leadingTermSubmodule p H (c + 1) 1 := fun i => ⟨(p : ℤ_[p]) ^ k • B i, hH.le (Submonoid.subset_closure ⟨i, by module⟩)⟩
  choose W w using g2_ap (p := p) (H := H) (k := 2 * c + k + 1) (fun X => by
    obtain ⟨Y, b⟩ : (p : ℤ_[p]) ^ c • X ∈ leadingTermSubmodule p H (c + 1) (k + 1 + 1) := g2_up (by
      rw [matrix_eq_sum_single X]
      simp only [Finset.smul_sum]
      refine sum_mem fun i _ => sum_mem fun j _ => ?_
      simpa [mul_comm] using Submodule.smul_mem _ (X i j) (o i j H a)) 1
    exact ⟨Y, by convert b using 1; module⟩) Z
  refine mem_closure_of_tendsto (b := atTop) ?_ (.of_forall w)
  rw [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow]
  refine (congrArg (fun x => Tendsto _ _ (nhds x)) (add_zero _)).mp ?_
  refine Tendsto.add (M := Matrix (Fin d) (Fin d) ℤ_[p]) tendsto_const_nhds (tendsto_pi_nhds.2 fun i => tendsto_pi_nhds.2 fun j => squeeze_zero_norm (fun m => ?_) (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg (p : ℤ_[p])) (PadicInt.norm_lt_one_iff_dvd _ |>.2 dvd_rfl)))
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (PadicInt.norm_le_one _)
end ProPGrothendieck.CurveTowers.A
