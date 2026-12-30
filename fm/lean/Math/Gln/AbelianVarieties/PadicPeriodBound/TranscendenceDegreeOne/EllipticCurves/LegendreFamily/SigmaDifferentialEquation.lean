import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.EllipticCurves.LegendreFamily.QuasiPeriodicZeros

open Complex
noncomputable section
namespace MumfordTateTateForms.LG
variable {t : ℂ} {s : Fin 4 → ℂ → ℂ} {P η : Fin 2 → ℂ}

abbrev F4 := Fin 4 × Fin 4 × Fin 4 × Fin 4
def fiP : Fin 4 → Fin 4 → F4 := ![![(0,0,1,1), (0,1,2,3), (0,2,3,1), (0,3,1,2)], ![(0,1,2,3), (1,1,1,1), (1,2,1,2), (1,3,1,3)],
  ![(0,2,3,1), (2,1,2,1), (2,2,2,2), (2,3,2,3)], ![(0,3,1,2), (3,1,3,1), (3,2,3,2), (3,3,3,3)]]
def sigmaExponentTable : Fin 4 → Fin 4 → F4 := ![![(1,1,0,0), (2,3,0,1), (3,1,0,2), (1,2,0,3)], ![(2,3,0,1), (0,0,0,0), (0,3,0,3), (0,2,0,2)],
  ![(3,1,0,2), (0,3,0,3), (0,0,0,0), (0,1,0,1)], ![(1,2,0,3), (0,2,0,2), (0,1,0,1), (0,0,0,0)]]
def sigmaCoefficientMatrix {R : Type} [CommRing R] (t : R) : Fin 4 → Fin 4 → R :=
  ![![-1, 1, 1, 1], ![-1, -t, 1, t], ![-1, -1, t - 1, t - 1], ![-1, -t, 1 - t, t - t ^ 2]]
def sigmaMonomial {R : Type} [CommRing R] (v w : Fin 4 → R) (p : F4) : R := v p.1 * v p.2.1 * (w p.2.2.1 * w p.2.2.2)
def fiT {R : Type} [CommRing R] (t : R) (v w : Fin 4 → R) (i j : Fin 4) : R := sigmaMonomial v w (fiP i j) + sigmaCoefficientMatrix t i j * sigmaMonomial v w (sigmaExponentTable i j)
theorem map_sigmaCoefficientMatrix {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (t : R) (i j) : f (sigmaCoefficientMatrix t i j) = sigmaCoefficientMatrix (f t) i j := by
  fin_cases i <;> fin_cases j <;> simp [sigmaCoefficientMatrix]
theorem additionTable_rank_one {v w : Fin 4 → ℂ} (a : v 2 ^ 2 = v 1 ^ 2 - v 0 ^ 2) (b : v 3 ^ 2 = v 1 ^ 2 - t * v 0 ^ 2)
    (c : w 2 ^ 2 = w 1 ^ 2 - w 0 ^ 2) (d : w 3 ^ 2 = w 1 ^ 2 - t * w 0 ^ 2) (i j) :
    fiT t v w i j * fiT t v w 0 0 = fiT t v w i 0 * fiT t v w 0 j := by
  fin_cases i <;> fin_cases j <;> simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix] <;> grind

theorem hessian_identity_of_wronskian {a b c d a' b' c' d' a'' b'' x : ℂ} (a1 : b' * a - b * a' = -(c * d)) (a2 : c' * a - c * a' = -(d * b))
    (a3 : d' * a - d * a' = -(b * c)) (b1 : b'' * a - b * a'' = -(c' * d + c * d')) (q : x = a' ^ 2 - a * a'') :
    a * a * (b * b'' - b' * b') = -b ^ 2 * x + b ^ 2 * d ^ 2 + b ^ 2 * c ^ 2 - c ^ 2 * d ^ 2 := by
  linear_combination a * b * b1 - b * d * a2 - b * c * a3 - (b' * a + b * a' - c * d) * a1 + b ^ 2 * q

namespace IsSig
variable (h : IsSig t s P η)
include h
theorem sq1 (z) : s 1 z ^ 2 = deriv (s 0) z ^ 2 - s 0 z * deriv (deriv (s 0)) z := by simpa using h.sq 0 z
theorem q1 (z) : s 2 z ^ 2 = s 1 z ^ 2 - s 0 z ^ 2 := by rw [h.sq1]; simpa using h.sq 1 z
theorem q2 (z) : s 3 z ^ 2 = s 1 z ^ 2 - t * s 0 z ^ 2 := by rw [h.sq1]; exact h.sq 2 z
theorem ev1 (z) : s 1 (-z) = s 1 z := h.even 0 z
theorem ev2 (z) : s 2 (-z) = s 2 z := h.even 1 z
theorem ev3 (z) : s 3 (-z) = s 3 z := h.even 2 z
theorem w1 (z) : deriv (s 1) z * s 0 z - s 1 z * deriv (s 0) z = -(s 2 z * s 3 z) := h.wr 0 z
theorem w2 (z) : deriv (s 2) z * s 0 z - s 2 z * deriv (s 0) z = -(s 3 z * s 1 z) := h.wr 1 z
theorem w3 (z) : deriv (s 3) z * s 0 z - s 3 z * deriv (s 0) z = -(s 1 z * s 2 z) := h.wr 2 z
theorem o1 : s 1 0 = 1 := h.one.2 0
theorem o2 : s 2 0 = 1 := h.one.2 1
theorem o3 : s 3 0 = 1 := h.one.2 2
theorem dev (i : Fin 3) : deriv (s i.succ) 0 = 0 := by
  have := deriv_comp_neg (s i.succ) 0
  simp only [h.even, neg_zero] at this
  linear_combination this / 2
theorem deriv_sigma_neg (w) : deriv (s 0) (-w) = deriv (s 0) w := by
  have := deriv_comp_neg (s 0) w
  simp only [h.odd] at this
  rw [deriv.fun_neg] at this
  linear_combination this

theorem sgn (a) : ∃ ε : Fin 4 → ℂ, (∀ i, ε i ^ 2 = 1) ∧ ε 0 * ε 1 = ε 2 * ε 3 ∧
    ∀ i z, s i (z + P a) = ε i * exp (η a * (z + P a / 2)) * s i z := by
  choose ε hε e using fun i => h.per i a
  refine ⟨ε, hε, ?_, e⟩
  have d : HasDerivAt (fun z => s 0 (z + P a)) (deriv (s 0) (0 + P a)) 0 := (h.an 0 _).hasDerivAt.comp_add_const _ _
  have d' : DifferentiableAt ℂ (fun z => ε 0 * exp (η a * (z + P a / 2))) 0 := by fun_prop
  simp only [e] at d
  have k := d.unique (d'.hasDerivAt.mul (h.an 0 0).hasDerivAt)
  have w := h.w1 (0 + P a)
  simp only [e, k, h.s00, h.o1, h.o2, h.o3, h.one.1] at w
  apply mul_right_cancel₀ (pow_ne_zero 2 (exp_ne_zero (η a * (0 + P a / 2))))
  linear_combination -w

theorem add0 (i z w) : s i (z + w) * s 0 (z - w) = fiT t (s · z) (s · w) i 0 := by
  have an := h.an
  have ct := fun i => (an i).continuous
  revert w
  refine h.dens0 (by fun_prop) (by unfold fiT sigmaMonomial; fun_prop) fun w hw => sub_eq_zero.1 ?_
  refine h.liouville_second_form (f := fun z => s i (z + w) * s 0 (z - w) - fiT t (s · z) (s · w) i 0) ⟨by unfold fiT sigmaMonomial; fun_prop, fun a => ?_⟩ ?_ ?_ hw ?_ z
  · obtain ⟨ε, hε, r, e⟩ := h.sgn a
    refine ⟨ε i * ε 0, by rw [mul_pow, hε, hε, one_mul], fun z => ?_⟩
    have x1 : exp (η a * (z + w + P a / 2)) * exp (η a * (z - w + P a / 2)) = exp (η a * (z + P a / 2)) ^ 2 := by
      rw [pow_two, ← exp_add, ← exp_add]; congr 1; ring
    have x2 : exp (2 * η a * (z + P a / 2)) = exp (η a * (z + P a / 2)) ^ 2 := by rw [pow_two, ← exp_add]; congr 1; ring
    have := hε 0; have := hε 1; have := hε 2; have := hε 3
    simp only [add_right_comm z (P a), add_sub_right_comm z (P a), e, x2]
    fin_cases i <;> simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix] <;> grind
  · fin_cases i <;> simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, h.odd, h.s00, h.o1, h.o2, h.o3] <;> ring
  · have D := fun i => (an i 0).hasDerivAt
    have d1 : HasDerivAt (fun z => s i (z + w)) (deriv (s i) (0 + w)) 0 := (an _ _).hasDerivAt.comp_add_const _ _
    have d2 : HasDerivAt (fun z => s 0 (z - w)) (deriv (s 0) (0 - w)) 0 := (an _ _).hasDerivAt.comp_sub_const _ _
    refine ((d1.mul d2).sub ((((D _).mul (D _)).mul_const _).add ((((D _).mul (D _)).mul_const _).const_mul _))).congr_deriv ?_
    have e1 : deriv (s 1) 0 = 0 := h.dev 0
    have e2 : deriv (s 2) 0 = 0 := h.dev 1
    have e3 : deriv (s 3) 0 = 0 := h.dev 2
    have := h.w1 w; have := h.w2 w; have := h.w3 w
    fin_cases i <;> simp [fiP, sigmaExponentTable, sigmaCoefficientMatrix, h.odd, h.deriv_sigma_neg, h.s00, h.o1, h.o2, h.o3, h.one.1, e1, e2, e3] <;> grind
  · fin_cases i <;> simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, h.s00] <;> ring

theorem add0' (j z w) : s 0 (z + w) * s j (z - w) = fiT t (s · z) (s · w) 0 j := by
  have := h.add0 j z (-w)
  rw [sub_neg_eq_add, ← sub_eq_add_neg, mul_comm] at this
  rw [this]
  fin_cases j <;> simp [fiT, sigmaMonomial, fiP, sigmaExponentTable, sigmaCoefficientMatrix, h.odd, h.ev1, h.ev2, h.ev3]

theorem add (i j z w) : s i (z + w) * s j (z - w) = fiT t (s · z) (s · w) i j := by
  have ct := fun i => (h.an i).continuous
  revert z
  refine h.dens {w, -w} (by fun_prop) (by unfold fiT sigmaMonomial; fun_prop) fun z hz => ?_
  have k := additionTable_rank_one (v := (s · z)) (w := (s · w)) (h.q1 z) (h.q2 z) (h.q1 w) (h.q2 w) i j
  rw [← h.add0, ← h.add0, ← h.add0'] at k
  apply mul_right_cancel₀ (mul_ne_zero (hz w (by simp)) (hz (-w) (by simp)))
  rw [← sub_eq_add_neg]
  linear_combination -k

theorem dbl (i z) : s i (z + z) = fiT t (s · z) (s · z) i 1 := by simpa [h.o1] using h.add i 1 z z

theorem sigma_wronskian_eq (i j z) : deriv (s i) z * s j z - s i z * deriv (s j) z =
    (if i = j then 0 else sigmaCoefficientMatrix t i j) * (if i = 0 ∨ j = 0 then s (fiP i j).2.2.1 z * s (fiP i j).2.2.2 z else s 0 z * s (sigmaExponentTable i j).2.1 z) := by
  have ct := fun i => (h.an i).continuous
  have cd := fun i => (h.an i).deriv.continuous
  revert z
  refine h.dens0 (by fun_prop) (by split_ifs <;> fun_prop) fun z hz => mul_left_cancel₀ hz ?_
  have := h.w1 z; have := h.w2 z; have := h.w3 z; have := h.q1 z; have := h.q2 z
  fin_cases i <;> fin_cases j <;> simp [fiP, sigmaExponentTable, sigmaCoefficientMatrix, -mul_eq_mul_left_iff, -mul_eq_zero] <;> grind

theorem sigma_second_deriv_wronskian (i : Fin 3) (z) : deriv (deriv (s i.succ)) z * s 0 z - s i.succ z * deriv (deriv (s 0)) z =
    -(deriv (s (i + 1).succ) z * s (i + 2).succ z + s (i + 1).succ z * deriv (s (i + 2).succ) z) := by
  have D := fun i => (h.an i z).hasDerivAt
  have D' := fun i => ((h.an i).deriv z).hasDerivAt
  have a := ((D' i.succ).fun_mul (D 0)).fun_sub ((D i.succ).fun_mul (D' 0))
  simp only [h.wr] at a
  linear_combination a.unique ((D _).fun_mul (D _)).fun_neg

theorem hs (i z) : s i z * deriv (deriv (s i)) z - deriv (s i) z * deriv (s i) z =
    ![-1, 0, -1, -t] i * (s 1 z * s 1 z) + ![0, -t, t, t] i * (s 0 z * s 0 z) := by
  have ct := fun i => (h.an i).continuous
  have cd := fun i => (h.an i).deriv.continuous
  have cd := fun i => (h.an i).deriv.deriv.continuous
  revert z
  refine h.dens0 (by fun_prop) (by fun_prop) fun z hz => mul_left_cancel₀ (mul_ne_zero hz hz) ?_
  have a1 := h.w1 z; have a2 := h.w2 z; have a3 := h.w3 z; have q1 := h.q1 z; have q2 := h.q2 z; have q := h.sq1 z
  have b1 : deriv (deriv (s 1)) z * s 0 z - s 1 z * _ = -(deriv (s 2) z * s 3 z + s 2 z * deriv (s 3) z) := h.sigma_second_deriv_wronskian 0 z
  have b2 : deriv (deriv (s 2)) z * s 0 z - s 2 z * _ = -(deriv (s 3) z * s 1 z + s 3 z * deriv (s 1) z) := h.sigma_second_deriv_wronskian 1 z
  have b3 : deriv (deriv (s 3)) z * s 0 z - s 3 z * _ = -(deriv (s 1) z * s 2 z + s 1 z * deriv (s 2) z) := h.sigma_second_deriv_wronskian 2 z
  have c1 := hessian_identity_of_wronskian a1 a2 a3 b1 q; have c2 := hessian_identity_of_wronskian a2 a3 a1 b2 q; have c3 := hessian_identity_of_wronskian a3 a1 a2 b3 q
  fin_cases i <;> simp [-mul_eq_mul_left_iff, -mul_eq_zero]
  · linear_combination s 0 z ^ 2 * q
  · rw [c1, q1, q2]; ring
  · rw [c2, q1, q2]; ring
  · rw [c3, q1, q2]; ring

end IsSig
end MumfordTateTateForms.LG
