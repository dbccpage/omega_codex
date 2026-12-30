import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.Rotations
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.TracePowers
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open Matrix MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {N : ℕ}

theorem hm_eq_units_zpow (g : Matrix (Fin N) (Fin N) ℂ) (h1 : g * star g = 1) (h2 : star g * g = 1) (k : ℤ) :
    hm g k = ((⟨g, star g, h1, h2⟩ : (Matrix (Fin N) (Fin N) ℂ)ˣ) ^ k : (Matrix (Fin N) (Fin N) ℂ)ˣ) := by
  unfold hm; split_ifs with h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp [zpow_natCast]
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = -((m : ℤ)) := ⟨(-k).toNat, by omega⟩
    subst hm
    simp [_root_.zpow_neg, zpow_natCast, Units.val_pow_eq_pow_val, ← inv_pow]

theorem intPower_mul_intPower_of_unitary (g : Matrix (Fin N) (Fin N) ℂ) (h1 : g * star g = 1) (h2 : star g * g = 1) (k l : ℤ) :
    hm g k * hm g l = hm g (k + l) := by
  rw [hm_eq_units_zpow g h1 h2, hm_eq_units_zpow g h1 h2, hm_eq_units_zpow g h1 h2, ← Units.val_mul, _root_.zpow_add]

def idx (k : ℤ) (j : ℕ) : ℤ := if 0 ≤ k then (j : ℤ) else -(j : ℤ)

theorem h1_pow (g : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) (j : ℕ) : h1 g k ^ j = hm g (idx k j) := by
  unfold h1 hm idx
  by_cases h : 0 ≤ k
  · simp [h]
  · rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · simp [h, show ¬ (0 ≤ -(j:ℤ)) by omega]; intro h0; omega

theorem casimir_sum_trace_mul (A B : Matrix (Fin N) (Fin N) ℂ) :
    ∑ x : UnitaryCasimirIndex N, om x * (XX x * A * XX x * B).trace = -4 * A.trace * B.trace + 4 / N * (A * B).trace := by
  have := congrArg (fun M => (M * B).trace) (cas A)
  simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.add_mul,
    Matrix.trace_add, Matrix.one_mul] at this
  linear_combination this

def L1 (N : ℕ) (k : ℤ) : TracePolynomial :=
  ∑ q ∈ Finset.range k.natAbs, ∑ p ∈ Finset.range q,
      (C (-8) * X (idx k (q - p)) * X (idx k (k.natAbs - q + p)) + C (8 / N : ℂ) * X k) +
    C ((k.natAbs : ℂ) * (-4 * N + 4 / N)) * X k
def G2 (N : ℕ) (k l : ℤ) : TracePolynomial := C (-8 * k * l : ℂ) * X (k + l) + C (8 * k * l / N : ℂ) * (X k * X l)

theorem idx_abs (k : ℤ) : idx k k.natAbs = k := by unfold idx; split_ifs <;> omega

theorem casimir_sum_jet_X_eq_eval (g : Matrix (Fin N) (Fin N) ℂ) (k : ℤ) :
    ∑ x : UnitaryCasimirIndex N, om x * SecondOrderCoefficient (XX x) g (X k) = evM g (L1 N k) := by
  have hE : ∀ x : UnitaryCasimirIndex N, om x * SecondOrderCoefficient (XX x) g (X k) =
      2 * ∑ q ∈ Finset.range k.natAbs, ∑ p ∈ Finset.range q,
        om x * (XX x * h1 g k ^ (q - p) * XX x * h1 g k ^ (k.natAbs - q + p)).trace +
      k.natAbs * (om x * (XX x * 1 * XX x * hm g k).trace) := fun x => by
    simp only [SecondOrderCoefficient, TracePolynomialJet, aeval_X, coeffFirstSq_tracePowerJet, coeffSecond_tracePowerJet, Matrix.mul_one]
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]; simp only [Finset.mul_sum]; ring
  rw [Finset.sum_congr rfl fun x _ => hE x, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [Finset.sum_comm (s := (Finset.univ : Finset (UnitaryCasimirIndex N)))]
  simp only [casimir_sum_trace_mul, Matrix.trace_one, Fintype.card_fin, Matrix.one_mul]
  have hAB : ∀ q ∈ Finset.range k.natAbs, ∀ p ∈ Finset.range q,
      (h1 g k ^ (q - p) * h1 g k ^ (k.natAbs - q + p)).trace = (hm g k).trace := fun q hq p hp => by
    rw [← pow_add, h1_pow, show q - p + (k.natAbs - q + p) = k.natAbs by
      have := Finset.mem_range.1 hq; have := Finset.mem_range.1 hp; omega, idx_abs]
  simp only [L1, evM, map_add, map_sum, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, tracePower,
    ← h1_pow]
  have hS : ∀ q ∈ Finset.range k.natAbs, 2 * ∑ p ∈ Finset.range q,
      (-4 * (h1 g k ^ (q - p)).trace * (h1 g k ^ (k.natAbs - q + p)).trace +
        4 / (N : ℂ) * (h1 g k ^ (q - p) * h1 g k ^ (k.natAbs - q + p)).trace) =
      ∑ p ∈ Finset.range q, (-8 * (h1 g k ^ (q - p)).trace * (h1 g k ^ (k.natAbs - q + p)).trace +
        8 / (N : ℂ) * (hm g k).trace) := fun q hq => by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p hp => by rw [hAB q hq p hp]; ring
  rw [Finset.mul_sum, Finset.sum_congr rfl hS]; ring

theorem casimir_sum_jetLinearCoefficient_mul_eq_eval (g : Matrix (Fin N) (Fin N) ℂ) (h1 : g * star g = 1) (h2 : star g * g = 1) (k l : ℤ) :
    ∑ x : UnitaryCasimirIndex N, om x * (2 * (JetLinearCoefficient (XX x) g (X k) * JetLinearCoefficient (XX x) g (X l))) = evM g (G2 N k l) := by
  simp only [JetLinearCoefficient, TracePolynomialJet, aeval_X, coeffFirst_tracePowerJet]
  have : ∀ x : UnitaryCasimirIndex N, om x * (2 * (k * (XX x * hm g k).trace * (l * (XX x * hm g l).trace))) =
      2 * k * l * (om x * ((XX x * hm g k).trace * (XX x * hm g l).trace)) := fun x => by ring
  rw [Finset.sum_congr rfl fun x _ => this x, ← Finset.mul_sum, casimir_sum_trace_mul_trace, intPower_mul_intPower_of_unitary g h1 h2]
  simp only [G2, evM, map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, tracePower]
  ring
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
