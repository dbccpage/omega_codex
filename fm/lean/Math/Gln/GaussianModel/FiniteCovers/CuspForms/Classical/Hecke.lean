import Gln.GaussianModel.FiniteCovers.CuspForms.Classical.AdelicLift
import Gln.GaussianModel.RankTwo.Automorphic.LevelOneMaassForms.HeckeOperator

noncomputable section
namespace FiniteCoverTheory.Rational
open NumberField Matrix.GeneralLinearGroup RankTwoForms.Statement Automorphic.Example Function
open GaussianFoundations.Ideles hiding real level continuous_real
open scoped AdeleRing MatrixGroups
variable {N : ℕ} {χ : DirichletCharacter ℂ N} {Φ : Mat → ℂ} {φ : GL (Fin 2) 𝔸[ℚ] → ℂ} {s : ℂ} {a : ℕ → ℂ}
  {u k : GL (Fin 2) 𝔸[ℚ]} {x : 𝔸[ℚ]} {v : Place ℚ} {ϖ : (v.adicCompletion ℚ)ˣ}

theorem nat_mem_iff : (N : 𝓞 ℚ) ∈ v.asIdeal ↔ pnorm v ∣ N := by
  rw [eq_span, Ideal.mem_span_singleton, ← map_dvd_iff (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)), map_natCast, map_natCast, Int.natCast_dvd_natCast]

theorem dvd_level_iff : v.asIdeal ∣ .span {(N : 𝓞 ℚ)} ↔ pnorm v ∣ N := Ideal.dvd_span_singleton.trans nat_mem_iff

theorem multiple_of_local (n : ¬pnorm v ∣ N) (h : x ∈ integral ℚ) (z : ∀ w ≠ v, ev w x = 0) : x ∈ multiples ℚ N := fun w => by
  obtain rfl | e := eq_or_ne w v
  · rw [← nat_mem_iff, ← norm_int_lt_iff] at n; exact (h w).trans (by simpa using n)
  · simp [z w e]

variable (v) in
def inverse : ℚˣ := .mk0 (pnorm v)⁻¹ (by simp [(prime_pnorm v).ne_zero])

theorem real_inverse : 0 < real (rat (inverse v)) := by simpa only [real_rat, inverse, Units.val_mk0, Rat.cast_inv, inv_pos, Rat.cast_natCast] using pnorm_pos v

theorem real_atFin : real (atFin v ϖ).1 = 1 := (real_congr (by rfl)).trans (map_one _)

variable (unif : Valued.v ϖ.1 = WithZero.exp (-1 : ℤ))
include unif

theorem norm_inverse (w) : ‖ev w (rat (inverse v))‖ = ‖ev w (atFin v ϖ).1‖⁻¹ := by
  rw [← norm_prime unif, ← norm_inv]; exact congrArg _ (map_inv₀ ((ev w).comp rat) _)

theorem atFin_mem : (atFin v ϖ).1 ∈ integral ℚ := fun w => by rw [← norm_prime unif, map_natCast rat]; exact natCast_mem (integral ℚ) _ w

variable (out : ¬pnorm v ∣ N)
include out

theorem atFin_near : (atFin v ϖ).1 - 1 ∈ multiples ℚ N :=
  multiple_of_local out (sub_mem (atFin_mem unif) (one_mem _)) fun w n => by rw [map_sub, ev_other n, map_one, sub_self]

variable [NeZero N]

theorem res_atFin : res N (atFin v ϖ).1 = 1 := (res_eq (n := 1) (by rw [Int.cast_one]; exact atFin_near unif out)).trans Int.cast_one

namespace Lifts
variable (L : Lifts N Φ φ) (H : OnGroup χ Φ s a)
include L H

theorem uniformizer (g) : φ (scalar _ (atFin v ϖ) * g) = χ (pnorm v) * φ g := by
  let z := Units.map (rat : ℚ →* 𝔸[ℚ]) (inverse v) * atFin v ϖ
  have e : z.1 = rat (inverse v) * (atFin v ϖ).1 := rfl
  have n (w) : ‖ev w z.1‖ = 1 := by rw [e, map_mul, norm_mul, norm_inverse unif, inv_mul_cancel₀ (norm_ev_pos ..).ne']
  have r : pnorm v * res N z = 1 := by
    rw [← res_nat, ← res_mul (natCast_mem ..) (n · |>.le), e, ← mul_assoc, inverse, Units.val_mk0, mul_rat_inv, one_mul, res_atFin unif out]
  rw [← L.unit H n (by rw [e, map_mul, real_atFin, mul_one]; exact real_inverse) g, ← mul_assoc, ← map_mul, r, map_one, one_mul, map_mul,
    ← map_scalar, mul_assoc, L.left]

theorem step (h : u ∈ level N) {x} (w : (map rat (classical v x) * u * k).1 ∈ whole) (b : k.1.det = (atFin v ϖ).1)
    (s : ∀ i j, ‖ev v ((map rat (classical v x) * u * k).1 i j)‖ < 1) (one : part k = 1) (near : ∀ i j, (k.1 - 1) i j ∈ multiples ℚ N) :
    φ (u * k) = x.elim (χ (pnorm v)) 1 * Φ (toReal (coset x) * part u) := by
  have p := pnorm_pos v
  have n := norm_inverse unif
  have entry (i j) : (map rat (classical v x)).1 i j = coset x i j := by
    cases x <;> fin_cases i <;> fin_cases j <;> simp [classical, coset, -ZMod.natCast_val]
  have δ : (map rat (classical v x)).1 ∈ whole := mem_whole.2 fun i j => entry i j ▸ intCast_mem ..
  obtain ⟨m, e⟩ : ∃ m, m = map rat (scalar _ (inverse v)) * (map rat (classical v x) * u * k) := ⟨_, rfl⟩
  have val (i j) : m.1 i j = rat (inverse v) * (map rat (classical v x) * u * k).1 i j := by
    rw [e, map_scalar, Units.val_mul, coe_scalar, Matrix.scalar_apply, Matrix.diagonal_mul]; rfl
  have r : m ∈ reduced := by
    have d : m.1.det = rat (inverse v) ^ 2 * (rat (pnorm v) * u.1.det * (atFin v ϖ).1) := by
      simp only [e, Units.val_mul, Matrix.det_mul, det_map, det_classical, b]; congr 1; simp
    refine reduced_of_det (mem_whole.2 fun i j x => ?_) (fun x => ?_) ?_
    · rw [val, map_mul, norm_mul, n, inv_mul_le_one₀ (norm_ev_pos ..)]
      obtain rfl | e := eq_or_ne x v
      · rw [norm_self unif]; exact norm_lt_one_iff.1 (s i j)
      · rw [ev_other e, norm_one]; exact w i j x
    · have := norm_ev_pos x (atFin v ϖ)
      rw [d]; simp only [map_mul, map_pow, norm_mul, norm_pow, n, norm_prime unif, norm_det h.1]; field_simp
    · have := (mem_reduced.1 h.1).2.2
      have := real_inverse (v := v)
      rw [d]; simp only [map_mul, map_pow, real_atFin, map_natCast]; positivity
  have row (j) : pnorm v * bar N m 1 j = coset x 1 1 * bar N u 1 j := by
    have : pnorm v * bar N m 1 j = bar N (map rat (classical v x) * u * k) 1 j := by
      rw [← res_nat, bar, Matrix.map_apply, ← res_mul (natCast_mem ..) (whole_of r 1 j), val, ← mul_assoc, inverse, Units.val_mk0, mul_rat_inv, one_mul]; rfl
    rw [this, bar_mul (u := _ * u) (mul_mem δ (whole_of h.1)) (bar_eq_one near).1, (bar_eq_one near).2, mul_one, bar_mul δ (whole_of h.1),
      Matrix.mul_apply, bar]
    simp only [Matrix.map_apply, entry]; cases x <;> simp [coset]
  have c : IsUnit (pnorm v : ZMod N) := ZMod.isUnit_prime_of_not_dvd (prime_pnorm v) out
  have t := L.triangular H r (c.mul_right_eq_zero.1 (by rw [row, h.2.1, mul_zero]))
  conv_rhs at t => rw [e, map_scalar, part_scalar, map_mul part, one, mul_one, map_mul part,
    show part (map rat (classical v x)) = toReal (coset x) by ext; rw [part_apply, entry]; simp]
  rw [H.central (by simpa using mul_pos p (det_part h.1)) (by exact real_inverse)] at t
  rw [← t, show φ m = φ (u * k) by rw [e, L.left, mul_assoc, L.left], ← mul_assoc]
  replace row := row 1
  rw [h.2.2] at row
  cases x
  · simp [← map_mul, row, coset]
  · simp [c.mul_left_cancel (c := 1) (row.trans (by simp [coset]))]

theorem hecke (h : u ∈ level N) :
    ∑ᶠ b : 𝓞 ℚ ⧸ v.asIdeal, φ (u * upperRightHom (adeleAt v (digit v b.out)) * diagonalGL (atFin v ϖ) 1) +
      φ (u * diagonalGL 1 (atFin v ϖ)) = √(pnorm v) * a (pnorm v) * φ u := by
  obtain ⟨R, dom, zero⟩ := exists_graph v
  have := Fintype.ofFinite (𝓞 ℚ ⧸ v.asIdeal)
  obtain ⟨B, hB⟩ : ∃ B : 𝓞 ℚ ⧸ v.asIdeal → 𝔸[ℚ], ∀ b, adeleAt v (digit v b.out) = B b := ⟨_, fun _ => rfl⟩
  obtain ⟨n, π0⟩ := (dom _).1 (atFin_mem unif)
  obtain rfl := (zero _ _ π0).2 (norm_lt_one_iff.2 (norm_self unif).le)
  choose M m using fun i j => (dom _).1 (whole_of h.1 i j)
  have B1 (b) : B b ∈ integral ℚ := hB b ▸ adeleAt_mem (by rw [tower]; exact norm_int_le v b.out)
  have BN (b) := multiple_of_local out (B1 b) fun w n => by
    classical exact hB b ▸ Pi.single_eq_of_ne (M := fun w : Place ℚ => w.adicCompletion ℚ) n _
  choose ρ r using fun b => (dom (B b)).1 (B1 b)
  have inj : Injective ρ := fun a b e => by
    have := (zero (B a - B b) _ (sub_mem (r a) (r b))).1 (sub_eq_zero.2 e)
    rw [map_sub, ← hB, ← hB, ev_adeleAt, ev_adeleAt, ← map_sub, tower] at this
    simpa using Ideal.Quotient.eq.2 ((norm_int_lt_iff v _).1 this)
  obtain ⟨e, i, z⟩ := exists_pairing (M := .of M) fun e => (norm_det h.1 v).not_lt (by
    rw [Matrix.det_fin_two] at e ⊢; exact (zero _ _ (sub_mem (mul_mem (m 0 0) (m 1 1)) (mul_mem (m 0 1) (m 1 0)))).1 e)
  have mul {a b : GL (Fin 2) 𝔸[ℚ]} {A B : Matrix _ _ _} (p : ∀ i j, (a i j, A i j) ∈ R) (q : ∀ i j, (b i j, B i j) ∈ R) (i j) :
      ((a * b) i j, (A * B) i j) ∈ R := by
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]; exact add_mem (mul_mem (p i 0) (q 0 j)) (mul_mem (p i 1) (q 1 j))
  have step {k x} := L.step unif out H (k := k) (x := x) h
  have π1 := real_atFin (ϖ := ϖ)
  have πN := atFin_near unif out
  generalize atFin v ϖ = π at π0 π1 πN step ⊢
  let K (y : Option (𝓞 ℚ ⧸ v.asIdeal)) := y.elim (diagonalGL 1 π) fun b => upperRightHom (B b) * diagonalGL π 1
  rw [L.eq h, ← H.hecke _ out (det_part h.1), ← Fintype.sum_bijective _ ((i.comp (Option.map_injective inj)).bijective_of_nat_card_le (by
    rw [Finite.card_option, Finite.card_option, Nat.card_zmod]; rfl)) (fun y => φ (u * K y)) _ fun y => ?_]
  · simp only [Fintype.sum_option, finsum_eq_sum_of_fintype, hB, K, Option.elim, mul_assoc, add_comm]
  have nat (n : ℕ) : ((n : 𝔸[ℚ]), (n : ZMod (pnorm v))) ∈ R := natCast_mem R n
  obtain ⟨n0, n1, np⟩ : (0, 0) ∈ R ∧ (1, 1) ∈ R ∧ ((pnorm v : 𝔸[ℚ]), 0) ∈ R := ⟨zero_mem R, one_mem R, by simpa using nat (pnorm v)⟩
  have a (x) : ∀ i j, (map rat (classical v x) i j, row x i j) ∈ R := by
    cases x <;> simp [classical, row, n0, n1, np, -ZMod.natCast_val]
    next b => simpa only [ZMod.natCast_zmod_val] using nat b.val
  have k := mul (mul (a (e (y.map ρ))) (B := .of M) m) (b := K y) (B := column (y.map ρ)) (by cases y <;> simp [K, column, diagonalGL, n0, n1, π0, r])
  rw [z] at k
  refine step (mem_whole.2 fun i j => (dom _).2 ⟨_, k i j⟩) (by cases y <;> simp [K, diagonalGL]) (fun i j => (zero _ _ (k i j)).1 rfl)
    (Matrix.ext fun i j => ?_) fun i j => ?_ <;> cases y <;> fin_cases i <;> fin_cases j <;>
    simp [K, part_apply, diagonalGL, Matrix.mul_apply, π1, πN, BN]
  exact (real_congr (by rw [← hB]; rfl)).trans (map_zero _)

omit unif out in
theorem exists_eigenform : ∃ f : Eigenform ℚ, f.φ = φ ∧ f.level = .span {(N : 𝓞 ℚ)} ∧
    ∀ v, f.α v + f.β v = a (pnorm v) ∧ f.α v * f.β v = χ (pnorm v) := by
  have (t d : ℂ) : ∃ α β, α + β = t ∧ α * β = d := by
    obtain ⟨s, e⟩ := IsAlgClosed.exists_eq_mul_self (t ^ 2 / 4 - d)
    exact ⟨t / 2 + s, t / 2 - s, by ring, by linear_combination e⟩
  choose α β e using fun v : Place ℚ => this (a (pnorm v)) (χ (pnorm v))
  obtain ⟨ω, c⟩ := L.exists_central H
  refine ⟨{
    φ, ω, α, β, level := .span {(N : 𝓞 ℚ)}, ne_zero := L.ne_zero H, continuous := L.continuous H, bounded := L.bounded H
    left := L.left, right := L.right, cuspidal := L.cuspidal H
    central := fun z g => by rw [diagonalGL_self, c]
    level_ne_bot := by simp [NeZero.ne N]
    hecke := fun v ϖ n k g => ?_
    det := fun v ϖ n k => ?_ }, rfl, rfl, e⟩ <;> rw [dvd_level_iff] at n
  · obtain ⟨γ, u, r, rfl⟩ := exists_level N g
    have q := L.hecke k n H r
    simp only [mul_assoc, L.left, e] at q ⊢
    exact q
  · obtain ⟨g, z : φ g ≠ 0⟩ := Function.ne_iff.1 (L.ne_zero H)
    exact (e v).2.trans (mul_right_cancel₀ z ((L.uniformizer k n H g).symm.trans (c _ g)))

end FiniteCoverTheory.Rational.Lifts
