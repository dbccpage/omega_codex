import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.PolynomialMatrix
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open Matrix MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {N : ℕ}

def hm (M : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) : Matrix (Fin N) (Fin N) ℂ :=
  if 0 ≤ k then M ^ k.toNat else (star M) ^ (-k).toNat
def tracePower (M : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) : ℂ := (hm M k).trace

def TracePowerJet (Y g : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) : BivariateComplexPolynomial :=
  if 0 ≤ k then (QuadraticPolynomialMatrix Y g ^ k.toNat).trace else (QuadraticPolynomialMatrix (-Y) (star g) ^ (-k).toNat).trace

theorem coeff_trace (m : Fin 2 →₀ ℕ) (M : Matrix (Fin N) (Fin N) BivariateComplexPolynomial) : coeff m M.trace = (cm m M).trace := by
  simp [Matrix.trace, cm, coeff_sum]

theorem trace_cyc (A B : Matrix (Fin N) (Fin N) ℂ) (k : ℕ) : ((A * B) ^ k).trace = ((B * A) ^ k).trace := by
  cases k with
  | zero => simp
  | succ k =>
    have : ∀ j : ℕ, (A * B) ^ (j + 1) = A * (B * A) ^ j * B := by
      intro j; induction j with
      | zero => simp
      | succ j ih => rw [pow_succ, ih, pow_succ]; simp only [Matrix.mul_assoc]
    rw [this, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← pow_succ']

section
variable (Y g : Matrix (Fin N) (Fin N) ℂ)
def h1 (k : ℤ) : Matrix (Fin N) (Fin N) ℂ := if 0 ≤ k then g else star g

theorem hm_eq (k : ℤ) : hm g k = h1 g k ^ k.natAbs := by
  unfold hm h1; split_ifs with h
  · congr 1; omega
  · congr 1; omega

theorem coeff_zero_tracePowerJet (k : ℤ) : coeff 0 (TracePowerJet Y g k) = tracePower g k := by
  unfold TracePowerJet tracePower hm; split_ifs <;> rw [coeff_trace, U0]

theorem coeffFirst_tracePowerJet (k : ℤ) : coeff (Finsupp.single 0 1) (TracePowerJet Y g k) = k * (Y * hm g k).trace := by
  have key : ∀ (Y h : Matrix (Fin N) (Fin N) ℂ) (m : ℕ), ((cm (Finsupp.single 0 1) (QuadraticPolynomialMatrix Y h ^ m))).trace =
      m * (Y * h ^ m).trace := by
    intro Y h m
    rw [coeff_single_zero_curve_pow, Matrix.trace_sum]
    have : ∀ p ∈ Finset.range m, (h ^ p * Y * h ^ (m - p)).trace = (Y * h ^ m).trace := fun p hp => by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_add]
      congr 3; have := Finset.mem_range.1 hp; omega
    rw [Finset.sum_congr rfl this]; simp
  unfold TracePowerJet hm; split_ifs with h
  · rw [coeff_trace, key]; congr 1; exact_mod_cast Int.toNat_of_nonneg h
  · rw [coeff_trace, key, Matrix.neg_mul, Matrix.trace_neg]
    have : ((-k).toNat : ℂ) = -k := by exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [this]; ring

theorem coeffSecond_tracePowerJet (k : ℤ) : coeff (Finsupp.single 1 1) (TracePowerJet Y g k) = k.natAbs * (Y * Y * hm g k).trace := by
  have key : ∀ (Y h : Matrix (Fin N) (Fin N) ℂ) (m : ℕ), ((cm (Finsupp.single 1 1) (QuadraticPolynomialMatrix Y h ^ m))).trace =
      m * (Y * Y * h ^ m).trace := by
    intro Y h m
    rw [coeff_single_one_curve_pow, Matrix.trace_sum]
    have : ∀ p ∈ Finset.range m, (h ^ p * (Y * Y) * h ^ (m - p)).trace = (Y * Y * h ^ m).trace := fun p hp => by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, ← pow_add]
      congr 3; have := Finset.mem_range.1 hp; omega
    rw [Finset.sum_congr rfl this]; simp
  unfold TracePowerJet hm; split_ifs with h
  · rw [coeff_trace, key]; congr 1; norm_cast; omega
  · rw [coeff_trace, key, neg_mul_neg]; congr 1; norm_cast; omega

theorem coeffFirstSq_tracePowerJet (k : ℤ) : coeff (Finsupp.single 0 2) (TracePowerJet Y g k) =
    ∑ q ∈ Finset.range k.natAbs, ∑ p ∈ Finset.range q,
      (Y * h1 g k ^ (q - p) * Y * h1 g k ^ (k.natAbs - q + p)).trace := by
  have key : ∀ (Y h : Matrix (Fin N) (Fin N) ℂ) (m : ℕ), ((cm (Finsupp.single 0 2) (QuadraticPolynomialMatrix Y h ^ m))).trace =
      ∑ q ∈ Finset.range m, ∑ p ∈ Finset.range q, (Y * h ^ (q - p) * Y * h ^ (m - q + p)).trace := by
    intro Y h m
    rw [Uaa, Matrix.trace_sum]; refine Finset.sum_congr rfl fun q hq => ?_
    rw [Matrix.trace_sum]; refine Finset.sum_congr rfl fun p hp => ?_
    rw [show h ^ p * Y * h ^ (q - p) * Y * h ^ (m - q) = h ^ p * (Y * h ^ (q - p) * Y * h ^ (m - q)) by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm, Matrix.mul_assoc _ (h ^ (m - q)), ← pow_add]
  unfold TracePowerJet h1; split_ifs with h
  · have : k.toNat = k.natAbs := by omega
    rw [coeff_trace, key, this]
  · rw [coeff_trace, key]; have : (-k).toNat = k.natAbs := by omega
    rw [this]; simp [Matrix.neg_mul, Matrix.mul_neg]
end

abbrev TracePolynomial := MvPolynomial ℤ ℂ
def TracePolynomialJet (Y g : Matrix (Fin N) (Fin N) ℂ) : TracePolynomial →ₐ[ℂ] BivariateComplexPolynomial := aeval (TracePowerJet Y g)
def evM (g : Matrix (Fin N) (Fin N) ℂ) : TracePolynomial →ₐ[ℂ] ℂ := aeval (tracePower g)

theorem coeff_zero_mul (p q : BivariateComplexPolynomial) : coeff 0 (p * q) = coeff 0 p * coeff 0 q := by
  rw [CompatibilityTheory.MvPolynomial.coeff_mul, Finsupp.antidiagonal_zero]; simp
theorem coeff_e_mul (i : Fin 2) (p q : BivariateComplexPolynomial) : coeff (Finsupp.single i 1) (p * q) =
    coeff 0 p * coeff (Finsupp.single i 1) q + coeff (Finsupp.single i 1) p * coeff 0 q := by
  rw [CompatibilityTheory.MvPolynomial.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
  simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Finsupp.single_zero, zero_add]
theorem coeff_2_mul (p q : BivariateComplexPolynomial) : coeff (Finsupp.single 0 2) (p * q) =
    coeff 0 p * coeff (Finsupp.single 0 2) q + coeff (Finsupp.single 0 1) p * coeff (Finsupp.single 0 1) q +
      coeff (Finsupp.single 0 2) p * coeff 0 q := by
  rw [CompatibilityTheory.MvPolynomial.coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, ← add_assoc]
  simp only [Function.Embedding.coe_prodMap, Function.Embedding.coeFn_mk, Prod.map_apply,
    Finsupp.single_zero, zero_add, Nat.reduceAdd]

theorem coeff0_J (Y g : Matrix (Fin N) (Fin N) ℂ) (Q : TracePolynomial) : coeff 0 (TracePolynomialJet Y g Q) = evM g Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [TracePolynomialJet, evM]
  | add p q hp hq => simp only [map_add, CompatibilityTheory.MvPolynomial.coeff_add, hp, hq]
  | mul_X p k hp => rw [map_mul, map_mul, coeff_zero_mul, hp]; simp [TracePolynomialJet, evM, coeff_zero_tracePowerJet]

def SecondOrderCoefficient (Y g : Matrix (Fin N) (Fin N) ℂ) (Q : TracePolynomial) : ℂ :=
  2 * coeff (Finsupp.single 0 2) (TracePolynomialJet Y g Q) + coeff (Finsupp.single 1 1) (TracePolynomialJet Y g Q)
def JetLinearCoefficient (Y g : Matrix (Fin N) (Fin N) ℂ) (Q : TracePolynomial) : ℂ := coeff (Finsupp.single 0 1) (TracePolynomialJet Y g Q)

theorem Ej_mul_eq_add_two_mul_Ca (Y g : Matrix (Fin N) (Fin N) ℂ) (p q : TracePolynomial) :
    SecondOrderCoefficient Y g (p * q) = SecondOrderCoefficient Y g p * evM g q + evM g p * SecondOrderCoefficient Y g q + 2 * (JetLinearCoefficient Y g p * JetLinearCoefficient Y g q) := by
  simp only [SecondOrderCoefficient, JetLinearCoefficient, map_mul, coeff_2_mul, coeff_e_mul, ← coeff0_J Y g]; ring
theorem Ca_mul_leibniz (Y g : Matrix (Fin N) (Fin N) ℂ) (p q : TracePolynomial) :
    JetLinearCoefficient Y g (p * q) = JetLinearCoefficient Y g p * evM g q + evM g p * JetLinearCoefficient Y g q := by
  simp only [JetLinearCoefficient, map_mul, coeff_e_mul, ← coeff0_J Y g]; ring
theorem Ej_add_eq_add (Y g : Matrix (Fin N) (Fin N) ℂ) (p q : TracePolynomial) : SecondOrderCoefficient Y g (p + q) = SecondOrderCoefficient Y g p + SecondOrderCoefficient Y g q := by
  simp only [SecondOrderCoefficient, map_add, CompatibilityTheory.MvPolynomial.coeff_add]; ring
theorem Ca_add_eq_add (Y g : Matrix (Fin N) (Fin N) ℂ) (p q : TracePolynomial) : JetLinearCoefficient Y g (p + q) = JetLinearCoefficient Y g p + JetLinearCoefficient Y g q := by
  simp only [JetLinearCoefficient, map_add, CompatibilityTheory.MvPolynomial.coeff_add]
theorem Ej_C_eq_zero (Y g : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) : SecondOrderCoefficient Y g (C c) = 0 := by
  simp [SecondOrderCoefficient, TracePolynomialJet, coeff_C, s02.symm, s11.symm]
theorem Ca_C_eq_zero (Y g : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) : JetLinearCoefficient Y g (C c) = 0 := by
  simp [JetLinearCoefficient, TracePolynomialJet, coeff_C, s01.symm]

theorem jetMatrix_map_eval (v : Fin 2 → ℂ) (Y h : Matrix (Fin N) (Fin N) ℂ) :
    (QuadraticPolynomialMatrix Y h).map (eval v) = (1 + v 0 • Y + v 1 • (Y * Y)) * h := by
  rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.smul_mul]
  ext i j; simp [QuadraticPolynomialMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply]

theorem eval_trpow (v : Fin 2 → ℂ) (W : Matrix (Fin N) (Fin N) BivariateComplexPolynomial) (m : ℕ) :
    eval v (W ^ m).trace = ((W.map (eval v)) ^ m).trace := by
  have : (W ^ m).map (eval v) = (W.map (eval v)) ^ m := by simpa using (RingHom.mapMatrix (eval v)).map_pow W m
  rw [← this]; simp [Matrix.trace, map_sum]

theorem eval_tracePowerJet (a b : ℂ) (Y g R : Matrix (Fin N) (Fin N) ℂ) (hR : R = 1 + a • Y + b • (Y * Y))
    (hR' : star R = 1 + (-a) • Y + b • (Y * Y)) (k : ℤ) : eval ![a, b] (TracePowerJet Y g k) = tracePower (R * g) k := by
  unfold TracePowerJet tracePower hm; split_ifs with h
  · rw [eval_trpow, jetMatrix_map_eval]; simp [hR]
  · rw [eval_trpow, jetMatrix_map_eval, star_mul, trace_cyc]; simp [hR']

theorem eval_J (a b : ℂ) (Y g R : Matrix (Fin N) (Fin N) ℂ) (hR : R = 1 + a • Y + b • (Y * Y))
    (hR' : star R = 1 + (-a) • Y + b • (Y * Y)) (Q : TracePolynomial) : eval ![a, b] (TracePolynomialJet Y g Q) = evM (R * g) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [TracePolynomialJet, evM]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p k hp => rw [map_mul, map_mul, map_mul, hp]; simp [TracePolynomialJet, evM, eval_tracePowerJet a b Y g R hR hR']
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
