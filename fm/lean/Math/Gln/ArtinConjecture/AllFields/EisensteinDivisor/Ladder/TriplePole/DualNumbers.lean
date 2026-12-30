import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
noncomputable section
namespace ArtinAllFields.EisensteinLadder.TriplePole
open DualNumber TrivSqZeroExt
variable {R : Type} [CommRing R] {N M : ℕ} {d : R}

section
open PowerSeries

def sums (N : ℕ) (w : Polynomial R) : R⟦X⟧ := mk fun k => newton N w.coeff (k + 1)

theorem sums_mul (N) {w : Polynomial R} (h : w.coeff 0 = 1) : sums N w * w + (w.derivative : Polynomial R) = 0 := by
  ext k
  simp only [map_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one, Finset.sum_range_succ, sums, coeff_mk,
    Polynomial.coeff_coe, Nat.sub_self, h, Polynomial.coeff_derivative, map_zero, mul_comm (newton _ _ _)]
  rw [newton.eq_2 _ _ k, Finset.sum_range]; ring

theorem unit_coe {w : Polynomial R} (h : w.coeff 0 = 1) : IsUnit (w : R⟦X⟧) := by simp [isUnit_iff_constantCoeff, h]

theorem newton_eq {w v : Polynomial R} (hw : w.coeff 0 = 1) (hv : v.coeff 0 = 1) (dd : d * d = 0) (h : .C d ∣ w - v) {k : ℕ} (z : (k + 1) * d = 0) :
    newton N w.coeff (k + 1) = newton M v.coeff (k + 1) := by
  obtain ⟨b, h⟩ := h
  obtain ⟨e, he⟩ := (unit_coe hv).dvd (a := ↑b)
  replace h : (w : R⟦X⟧) = v + C d * (v * e) := by simp [eq_add_of_sub_eq' h, he]
  have a := sums_mul N hw
  have b := sums_mul M hv
  replace dd : C d * C d = 0 := by rw [← map_mul, dd, map_zero]
  have : sums N w = sums M v - C d * _root_.PowerSeries.derivative e := (unit_coe hw).mul_right_cancel <| by
    simp only [← derivative_coe, h, map_add, Derivation.leibniz, derivative_C, smul_eq_mul] at a b ⊢
    linear_combination a - (1 + C d * e) * b + v * e * _root_.PowerSeries.derivative e * dd
  replace := congrArg (coeff k) this
  simp only [sums, map_sub, coeff_mk, coeff_C_mul, coeff_derivative] at this
  linear_combination this - coeff (k + 1) e * z
end

open Polynomial

def low : R[ε] →+* R := (fstHom R R R).toRingHom

@[simp] theorem low_apply (a : R[ε]) : low a = a.fst := rfl

theorem exists_high (w : R[ε][X]) : ∃ w₁ : R[X], (∀ i, w₁.coeff i = (w.coeff i).snd) ∧ w₁.eval 1 = (w.eval 1).snd := by
  induction w using Polynomial.induction_on' with
  | add _ _ a b => obtain ⟨a, x⟩ := a; obtain ⟨b, y⟩ := b; exact ⟨a + b, by simp [x, y]⟩
  | monomial n a => exact ⟨monomial n a.snd, fun i => by simp only [coeff_monomial]; split <;> rfl, by simp⟩

theorem high_eq (N) {w : R[ε][X]} (h : w.coeff 0 = 1) {w₁ : R[X]} (e : ∀ i, w₁.coeff i = (w.coeff i).snd) :
    ((w₁ * derivative (w.map low) - w.map low * derivative w₁ : R[X]) : PowerSeries R) = ↑(w.map low) ^ 2 * .mk fun k => (newton N w.coeff (k + 1)).snd := by
  have s k := congrArg (PowerSeries.coeff k) (sums_mul N h)
  have a : (sums N w).map low * ↑(w.map low) + ↑(derivative (w.map low)) = 0 := by
    ext k; simpa [PowerSeries.coeff_mul, fst_sum] using congrArg fst (s k)
  have b : (sums N w).map low * ↑w₁ + (.mk fun k => (newton N w.coeff (k + 1)).snd) * ↑(w.map low) + ↑(derivative w₁) = 0 := by
    ext k; simpa [PowerSeries.coeff_mul, snd_sum, e, sums, coeff_derivative, Finset.sum_add_distrib] using congrArg snd (s k)
  simp only [Polynomial.coe_sub, Polynomial.coe_mul]
  linear_combination (w₁ : PowerSeries R) * a - (↑(w.map low) : PowerSeries R) * b

theorem pole_rev {w v : R[ε][X]} (hw : w.coeff 0 = 1) (hv : v.coeff 0 = 1) (sq : (w - v) ^ 2 = 0)
    (h : ∀ k, (newton N w.coeff (k + 1)).snd = (newton M v.coeff (k + 1)).snd) :
    (v.eval 1).fst ∣ 2 * (v.eval 1).snd * (v.derivative.eval 1).fst * (w.eval 1).fst := by
  obtain ⟨w₁, a, -⟩ := exists_high w
  obtain ⟨v₁, b, e⟩ := exists_high v
  suffices v.map low ∣ 2 * v₁ * derivative (v.map low) * w.map low by simpa [e] using eval_dvd (x := 1) this
  replace a := high_eq N hw a
  replace b := high_eq M hv b
  replace sq : (w.map low - v.map low) ^ 2 = 0 := by simpa using congrArg (Polynomial.map low) sq
  have u := unit_coe (w := v.map low) (by simp [hv])
  simp only [h] at a
  generalize w.map low = w₀, v.map low = v₀ at *
  have k : v₀ ^ 2 * (w₁ * derivative w₀ - w₀ * derivative w₁) = w₀ ^ 2 * (v₁ * derivative v₀ - v₀ * derivative v₁) := by
    rw [← Polynomial.coe_inj]; simp only [Polynomial.coe_mul, Polynomial.coe_pow, a, b]; ring
  refine ⟨w₁ * derivative w₀ - w₀ * derivative w₁ + v₁ * derivative v₀ + (2 * w₀ - v₀) * derivative v₁, Polynomial.coe_inj.1 (u.mul_left_cancel ?_)⟩
  rw [← Polynomial.coe_mul, ← Polynomial.coe_mul, Polynomial.coe_inj]
  linear_combination -k - (v₁ * derivative v₀ - v₀ * derivative v₁) * sq

theorem reflect_one (V : R[X]) (h : V.natDegree ≤ N) :
    (V.reflect N).eval 1 = V.eval 1 ∧ (V.reflect N).derivative.eval 1 = N * V.eval 1 - V.derivative.eval 1 := by
  refine induction_with_natDegree_le (fun V : R[X] => (V.reflect N).eval 1 = V.eval 1 ∧ (V.reflect N).derivative.eval 1 = N * V.eval 1 - V.derivative.eval 1)
    N (by simp) (fun n r _ le => ?_) (fun f g _ _ a b => ?_) V h
  · simp [le, derivative_X_pow]; ring
  · simp [a, b]; ring

theorem pole [Nontrivial R] {W V : R[ε][X]} (hW : W.Monic) (hV : V.Monic) {p : ℕ} {d : R[ε]} (dd : d * d = 0) (pd : p * d = 0) (dv : ∀ i, d ∣ W.coeff i - V.coeff i)
    (h : ∀ j, ¬ p ∣ j → (psum j W).snd = (psum j V).snd) : (V.eval 1).fst ∣ 2 * (V.eval 1).snd * (V.derivative.eval 1).fst * (W.eval 1).fst := by
  have le {W V : R[ε][X]} (m : W.Monic) (dv : ∀ i, d ∣ W.coeff i - V.coeff i) : W.natDegree ≤ V.natDegree := le_natDegree_of_ne_zero fun z => by
    simpa [dd, z, m.leadingCoeff] using mul_dvd_mul (dv W.natDegree) (dv W.natDegree)
  have c : C d ∣ W.reverse - V.reverse := (C_dvd_iff_dvd_coeff _ _).2 fun i => by
    simpa only [coeff_sub, coeff_reverse, (le hW dv).antisymm (le hV fun i => dvd_sub_comm.1 (dv i))] using dv _
  have hw := (coeff_zero_reverse W).trans hW
  have hv := (coeff_zero_reverse V).trans hV
  obtain ⟨q, e⟩ := pole_rev (N := W.natDegree) (M := V.natDegree) hw hv (by simpa only [← C_mul, dd, C_0, zero_dvd_iff, sq] using mul_dvd_mul c c) fun k =>
    (em (p ∣ k + 1)).elim (fun ⟨m, e⟩ => congrArg _ (newton_eq hw hv dd c (by rw [← Nat.cast_add_one, e, Nat.cast_mul, mul_right_comm, pd, zero_mul]))) (h _)
  simp only [reverse, reflect_one _ le_rfl, fst_sub, fst_mul, fst_natCast] at e
  exact ⟨2 * (V.eval 1).snd * V.natDegree * (W.eval 1).fst - q, by linear_combination -e⟩

end ArtinAllFields.EisensteinLadder.TriplePole
