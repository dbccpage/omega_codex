import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.AdelicLift
import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.Defs

noncomputable section
namespace FiniteCoverTheory.Rational
open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement Automorphic.Example
open GaussianFoundations.Ideles hiding real level continuous_real
open scoped AdeleRing MatrixGroups
variable {N : ℕ} [NeZero N] {x y : 𝔸[ℚ]} {u w : GL (Fin 2) 𝔸[ℚ]}

theorem mul_rat_inv : (N : 𝔸[ℚ]) * rat (N : ℚ)⁻¹ = 1 := by
  rw [← map_natCast rat, ← map_mul, mul_inv_cancel₀ (NeZero.ne _), map_one]

theorem multiple_iff : x ∈ multiples ℚ N ↔ rat (N : ℚ)⁻¹ * x ∈ integral ℚ := forall_congr' fun v => by
  have e := congrArg (‖ev v ·‖) (mul_rat_inv (N := N))
  simp only [map_mul, norm_mul, map_natCast, map_one, norm_one] at e
  rw [map_mul, norm_mul, eq_inv_of_mul_eq_one_right e, inv_mul_le_one₀ ((norm_nonneg _).lt_of_ne' (left_ne_zero_of_mul_eq_one e))]

theorem int_multiple (n : ℤ) : (n : 𝔸[ℚ]) ∈ multiples ℚ N ↔ (n : ZMod N) = 0 := by
  have z := NeZero.ne (N : ℚ)
  rw [multiple_iff, ← map_intCast rat, ← map_mul, ZMod.intCast_zmod_eq_zero_iff_dvd]
  refine ⟨fun h => (exists_int h).imp fun m e => Int.cast_injective (α := ℚ) (by simp [e, z]), ?_⟩
  rintro ⟨m, rfl⟩
  rw [Int.cast_mul, Int.cast_natCast, inv_mul_cancel_left₀ z, map_intCast]; exact intCast_mem ..

theorem mul_multiple (h : x ∈ integral ℚ) (k : y ∈ multiples ℚ N) : x * y ∈ multiples ℚ N := by
  rw [multiple_iff] at k ⊢; rw [mul_left_comm]; exact mul_mem h k

variable (N) in
theorem exists_residue (h : x ∈ integral ℚ) : ∃ n : ℤ, x - n ∈ multiples ℚ N := by
  obtain ⟨a, m⟩ := exists_add_integral (rat (N : ℚ)⁻¹ * x)
  have k : x - rat (-(N * a)) ∈ multiples ℚ N := multiple_iff.2 (Set.mem_of_eq_of_mem (y := rat (N : ℚ)⁻¹ * x + rat a) (by
    rw [map_neg, map_mul, map_natCast]; linear_combination rat a * mul_rat_inv (N := N)) m)
  obtain ⟨n, e⟩ := exists_int (sub_sub_cancel x _ ▸ sub_mem h (integral_of_multiple k))
  exact ⟨n, by rwa [← e, map_intCast] at k⟩

variable (N) in
def res (x : 𝔸[ℚ]) : ZMod N := (Classical.epsilon fun n : ℤ => x - n ∈ multiples ℚ N : ℤ)

theorem res_eq {n : ℤ} (h : x - n ∈ multiples ℚ N) : res N x = n := by
  have := sub_mem h (Classical.epsilon_spec (p := fun n : ℤ => x - n ∈ multiples ℚ N) ⟨n, h⟩)
  rwa [sub_sub_sub_cancel_left, ← Int.cast_sub, int_multiple, Int.cast_sub, sub_eq_zero] at this

@[simp] theorem res_int (n : ℤ) : res N n = n := res_eq (by simp)

@[simp] theorem res_nat (n : ℕ) : res N n = n := by simpa using res_int (N := N) n

@[simp] theorem res_zero : res N 0 = 0 := by simpa using res_nat (N := N) 0

@[simp] theorem res_one : res N 1 = 1 := by simpa using res_nat (N := N) 1

theorem res_eq_iff (h : x ∈ integral ℚ) (n : ℤ) : res N x = n ↔ x - n ∈ multiples ℚ N := by
  obtain ⟨m, k⟩ := exists_residue N h
  exact ⟨fun e => by simpa using add_mem k ((int_multiple (m - n)).2 (by simp [← e, res_eq k])), res_eq⟩

theorem res_add (h : x ∈ integral ℚ) (k : y ∈ integral ℚ) : res N (x + y) = res N x + res N y := by
  obtain ⟨⟨m, a⟩, n, b⟩ := And.intro (exists_residue N h) (exists_residue N k)
  rw [res_eq a, res_eq b, ← Int.cast_add]; exact res_eq (by convert add_mem a b using 1; push_cast; ring)

theorem res_mul (h : x ∈ integral ℚ) (k : y ∈ integral ℚ) : res N (x * y) = res N x * res N y := by
  obtain ⟨⟨m, a⟩, n, b⟩ := And.intro (exists_residue N h) (exists_residue N k)
  rw [res_eq a, res_eq b, ← Int.cast_mul]
  exact res_eq (by convert add_mem (mul_multiple k a) (mul_multiple (intCast_mem _ m) b) using 1; push_cast; ring)

variable (N) in
def bar (u : GL (Fin 2) 𝔸[ℚ]) : Matrix (Fin 2) (Fin 2) (ZMod N) := u.1.map (res N)

theorem bar_mul (h : u.1 ∈ whole) (k : w.1 ∈ whole) : bar N (u * w) = bar N u * bar N w := by
  rw [mem_whole] at h k
  ext i j; simp [bar, Matrix.mul_apply, res_add, res_mul, mul_mem, h, k]

theorem bar_one : bar N 1 = 1 := Matrix.map_one _ res_zero res_one

theorem whole_of (h : u ∈ reduced) : u.1 ∈ whole := (mem_reduced.1 h).1

theorem bar_inv (h : u ∈ reduced) : bar N u * bar N u⁻¹ = 1 := by rw [← bar_mul (whole_of h) (whole_of (inv_mem h)), mul_inv_cancel, bar_one]

def part : GL (Fin 2) 𝔸[ℚ] →* Mat := (Units.coeHom _).comp (map real)

theorem part_apply (i j) : part u i j = real (u.1 i j) := rfl

theorem det_part (h : u ∈ reduced) : 0 < (part u).det := h.2

def principal (s : SL(2, ℤ)) : GL (Fin 2) 𝔸[ℚ] := map rat (s.mapGL ℚ)

theorem part_principal (s) : part (principal s) = toReal s := by ext; simp [part_apply, principal]

theorem bar_principal (s i j) : bar N (principal s) i j = s i j := by simp [bar, principal]

variable (N) in
def level : Subgroup (GL (Fin 2) 𝔸[ℚ]) where
  carrier := {u | u ∈ reduced ∧ bar N u 1 0 = 0 ∧ bar N u 1 1 = 1}
  one_mem' := by simp [bar_one]
  mul_mem' h k := ⟨mul_mem h.1 k.1, by simp [bar_mul (whole_of h.1) (whole_of k.1), Matrix.mul_apply, h.2, k.2]⟩
  inv_mem' h := ⟨inv_mem h.1, by simpa [Matrix.mul_apply, h.2] using congrFun₂ (bar_inv (N := N) h.1) 1⟩

theorem isOpen_level : IsOpen (level N : Set (GL (Fin 2) 𝔸[ℚ])) := by
  have o (j) (n : ℤ) : IsOpen {u : GL (Fin 2) 𝔸[ℚ] | u.1 1 j - n ∈ multiples ℚ N} :=
    (isOpen_multiples (NeZero.ne N)).preimage ((Units.continuous_val.matrix_elem 1 j).sub continuous_const)
  convert isOpen_reduced.inter ((o 0 0).inter (o 1 1))
  refine Set.ext fun u => and_congr_right fun h => and_congr (.trans ?_ (res_eq_iff (whole_of h 1 0) 0)) (.trans ?_ (res_eq_iff (whole_of h 1 1) 1)) <;>
    simp [bar]

theorem bar_eq_one (h : ∀ i j, (u.1 - 1) i j ∈ multiples ℚ N) : u.1 ∈ whole ∧ bar N u = 1 := by
  refine ⟨sub_add_cancel u.1 1 ▸ add_mem (mem_whole.2 fun i j => integral_of_multiple (h i j)) (one_mem _), Matrix.ext fun i j => ?_⟩
  simpa [bar, Matrix.one_apply] using res_eq (N := N) (x := u.1 i j) (n := if i = j then 1 else 0) (by simpa [Matrix.one_apply] using h i j)

theorem level_of_near (h : ∀ i j, (u.1 - 1) i j ∈ multiples ℚ N) (k : ∀ i j, (u⁻¹.1 - 1) i j ∈ multiples ℚ N) (p : 0 < (part u).det) : u ∈ level N :=
  ⟨⟨⟨(bar_eq_one h).1, (bar_eq_one k).1⟩, p⟩, by simp [(bar_eq_one h).2]⟩

theorem level_of_real (h : ∀ v, map (ev v) u = 1) (p : 0 < (part u).det) : u ∈ level N := by
  have k {u : GL (Fin 2) 𝔸[ℚ]} (h : ∀ v, map (ev v) u = 1) (i j) : (u.1 - 1) i j ∈ multiples ℚ N := fun v => by
    have : ev v (u.1 i j) = ev v ((1 : Matrix _ _ _) i j) := congrArg (·.1 i j) ((h v).trans (map_one (map (ev v))).symm)
    rw [Matrix.sub_apply, map_sub, this, sub_self, norm_zero]; positivity
  exact level_of_near (k h) (k fun v => by rw [map_inv, h, inv_one]) p

theorem exists_coprime {c d : ZMod N} (h : IsCoprime c d) : ∃ m n : ℕ, m.Coprime n ∧ m = c ∧ n = d := by
  obtain ⟨m, z, rfl⟩ : ∃ m : ℕ, m ≠ 0 ∧ m = c := ⟨c.val + N, by simp [NeZero.ne], by simp⟩
  obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective d
  refine ⟨m, n + N * ∏ p ∈ m.primeFactors with ¬p ∣ n, p, Nat.coprime_of_dvd fun p P a b => ?_, rfl, by simp⟩
  by_cases k : p ∣ n
  · obtain q | q := P.dvd_mul.1 ((Nat.dvd_add_right k).1 b)
    · have := Fact.mk P
      have := h.map (ZMod.castHom q (ZMod p))
      rw [map_natCast, map_natCast, (ZMod.natCast_eq_zero_iff ..).2 a, (ZMod.natCast_eq_zero_iff ..).2 k] at this
      exact not_isCoprime_zero_zero this
    · obtain ⟨q, i, e⟩ := P.prime.exists_mem_finset_dvd q
      rw [Finset.mem_filter, Nat.mem_primeFactors] at i
      exact i.2 ((Nat.prime_dvd_prime_iff_eq P i.1.1).1 e ▸ k)
  · exact k ((Nat.dvd_add_left (.mul_left (Finset.dvd_prod_of_mem _ (by simp [P, a, z, k])) _)).1 b)

variable (N)

theorem exists_principal (h : u ∈ reduced) : ∃ s, principal s * u ∈ level N := by
  have e : bar N u⁻¹ * bar N u = 1 := mul_eq_one_comm.1 (bar_inv h)
  replace e := Matrix.ext_iff.2 e 1
  simp only [Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq, Matrix.one_apply_ne one_ne_zero] at e
  obtain ⟨m, n, c, a, b⟩ := exists_coprime (c := bar N u⁻¹ 1 0) (d := bar N u⁻¹ 1 1) ⟨bar N u 0 1, bar N u 1 1, by linear_combination e.2⟩
  obtain ⟨s, i, j⟩ := c.isCoprime.exists_SL2_row 1
  have r : principal s ∈ reduced := modular_reduced s
  exact ⟨s, mul_mem r h, by simp [bar_mul (whole_of r) (whole_of h), Matrix.mul_apply, bar_principal, i, j, a, b, e]⟩

theorem exists_level (g : GL (Fin 2) 𝔸[ℚ]) : ∃ γ, ∃ u ∈ level N, g = map rat γ * u := by
  obtain ⟨γ, u, h, rfl⟩ := exists_reduced g
  obtain ⟨s, k⟩ := exists_principal N h
  exact ⟨γ * (s.mapGL ℚ)⁻¹, _, k, by rw [map_mul, map_inv, principal]; group⟩

end FiniteCoverTheory.Rational
