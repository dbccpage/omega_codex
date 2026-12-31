import Gln.GaussianModel.Cohomology.Defs
import Gln.GaussianModel.Cohomology.Rank.Regular

namespace GaussianCohomology
open Filter Topology

theorem frobenius_of_regular {A : Type*} [Ring A] [RegularRing A] {r : A → ℝ} (sub : ∀ x y, r (x + y) ≤ r x + r y) (left : ∀ x y, r (x * y) ≤ r x)
    (right : ∀ x y, r (x * y) ≤ r y) (add : ∀ {e f : A}, e * e = e → f * f = f → e * f = 0 → f * e = 0 → r (e + f) = r e + r f) (a b c : A) :
    r (a * b) + r (b * c) ≤ r b + r (a * b * c) := by
  have key (a : A) (o : a * b * c = 0) : r (a * b) + r (b * c) ≤ r b := by
    obtain ⟨u, hu⟩ := RegularRing.regular (b * c)
    obtain ⟨v, hv⟩ := RegularRing.regular (a * b)
    have z (w : A) : a * (b * (c * w)) = 0 := by simp [← mul_assoc, o]
    have p (w : A) : b * (c * (u * (b * (c * w)))) = b * (c * w) := by simpa [mul_assoc] using congr($hu * w)
    have q (w : A) : a * (b * (v * (a * (b * w)))) = a * (b * w) := by simpa [mul_assoc] using congr($hv * w)
    have s := add (e := b * c * u) (f := (1 - b * c * u) * b * (v * a * b * v) * a) (by simp [mul_assoc, p]) (by simp [mul_assoc, sub_mul, mul_sub, z, q])
      (by simp [mul_assoc, sub_mul, mul_sub, p]) (by simp [mul_assoc, z])
    have x := left (b * c * u) (b * c)
    have y := (left _ b).trans (right a ((1 - b * c * u) * b * (v * a * b * v) * a))
    rw [show a * ((1 - b * c * u) * b * (v * a * b * v) * a) * b = a * b by simpa [mul_assoc, sub_mul, mul_sub, z, q] using hv] at y
    rw [show b * c * u + (1 - b * c * u) * b * (v * a * b * v) * a = b * (c * u + (1 - c * u * b) * (v * a * b * v) * a) by noncomm_ring] at s
    rw [hu] at x; linarith [s.symm.trans_le (left ..)]
  obtain ⟨w, h⟩ := RegularRing.regular (a * b * c)
  have k := key (a - a * b * c * w * a) (by simpa [sub_mul, sub_eq_zero, mul_assoc] using h.symm)
  have s := sub ((a - a * b * c * w * a) * b) (a * b * c * (w * a * b))
  rw [show (a - a * b * c * w * a) * b + a * b * c * (w * a * b) = a * b by noncomm_ring] at s
  linarith [left (a * b * c) (w * a * b)]

namespace Neumann
variable {R : Type} [Ring R] [Norm R] [Neumann R] {x y : R}

instance (priority := 90) : RegularRing R := ⟨regular⟩

@[simp] protected theorem norm_zero : ‖(0 : R)‖ = 0 := by simpa using add (R := R) (e := 0) (f := 0)
@[simp] theorem one : ‖(1 : R)‖ = 1 := norm_one
@[simp] theorem nonneg (x : R) : 0 ≤ ‖x‖ := by simpa using mul_le_left x 0
@[simp] theorem eq_zero_iff : ‖x‖ = 0 ↔ x = 0 := ⟨eq_zero, by simp +contextual⟩
@[simp] theorem pos_iff : 0 < ‖x‖ ↔ x ≠ 0 := (nonneg x).lt_iff_ne'.trans eq_zero_iff.not
theorem le_one (x : R) : ‖x‖ ≤ 1 := by simpa using mul_le_left 1 x
@[simp] protected theorem norm_neg (x : R) : ‖-x‖ = ‖x‖ := le_antisymm (by simpa using mul_le_left x (-1)) (by simpa using mul_le_left (-x) (-1))
theorem sub_le (x y : R) : ‖x - y‖ ≤ ‖x‖ + ‖y‖ := by simpa [sub_eq_add_neg] using add_le x (-y)
theorem sub_rev (x y : R) : ‖x - y‖ = ‖y - x‖ := by rw [← neg_sub, Neumann.norm_neg]
theorem triangle (x y z : R) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by simpa using add_le (x - y) (y - z)
theorem mul_le_mid (a x b : R) : ‖a * x * b‖ ≤ ‖x‖ := (mul_le_left ..).trans (mul_le_right ..)

theorem sum_le {ι : Type*} (s : Finset ι) (f : ι → R) : ‖∑ i ∈ s, f i‖ ≤ ∑ i ∈ s, ‖f i‖ := Finset.le_sum_of_subadditive _ Neumann.norm_zero.le add_le s f

theorem mul_sub_le (x y x' y' : R) : ‖x * y - x' * y'‖ ≤ ‖x - x'‖ + ‖y - y'‖ :=
  (triangle _ (x' * y) _).trans (add_le_add (sub_mul x x' y ▸ mul_le_left ..) (mul_sub x' y y' ▸ mul_le_right ..))

theorem frobenius (a b c : R) : ‖a * b‖ + ‖b * c‖ ≤ ‖b‖ + ‖a * b * c‖ := frobenius_of_regular add_le mul_le_left mul_le_right add a b c
theorem sylvester (x y : R) : ‖x‖ + ‖y‖ ≤ 1 + ‖x * y‖ := by simpa using frobenius x 1 y
theorem mul_quasi (h : x * y * x = x) : ‖x * y‖ = ‖x‖ := (mul_le_left ..).antisymm (by simpa only [h] using mul_le_left (x * y) x)
theorem quasi_mul (h : x * y * x = x) : ‖y * x‖ = ‖x‖ := (mul_le_right ..).antisymm (by simpa only [← mul_assoc, h] using mul_le_right x (y * x))

theorem one_sub (h : x * x = x) : ‖1 - x‖ = 1 - ‖x‖ := eq_sub_of_add_eq' <|
  le_antisymm (by simpa [mul_sub, h] using sylvester x (1 - x)) (by simpa using add_le x (1 - x))

variable (R)

theorem nontrivial : Nontrivial R := ⟨1, 0, pos_iff.1 (by rw [one]; exact one_pos)⟩

noncomputable abbrev normed : NormedAddCommGroup R where
  dist x y := ‖x - y‖
  dist_self := by simp
  dist_comm := sub_rev
  dist_triangle := triangle
  eq_of_dist_eq_zero h := sub_eq_zero.1 (eq_zero h)
  dist_eq x y := by rw [neg_add_eq_sub, sub_rev]

theorem completeSpace : letI := normed R; CompleteSpace R :=
  letI := normed R
  Metric.complete_of_convergent_controlled_sequences (2⁻¹ ^ ·) (fun _ => by positivity) fun u h =>
    (complete u fun n => (h n _ n n.le_succ le_rfl).le).imp fun _ => tendsto_iff_norm_sub_tendsto_zero.2

variable {R}

theorem exists_limit (x : ℕ → R) (h : Summable fun n => ‖x n - x (n + 1)‖) : ∃ y, Tendsto (fun n => ‖x n - y‖) atTop (𝓝 0) :=
  letI := normed R
  haveI := completeSpace R
  (cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist (f := x) h)).imp fun _ => tendsto_iff_norm_sub_tendsto_zero.1

end Neumann
end GaussianCohomology
