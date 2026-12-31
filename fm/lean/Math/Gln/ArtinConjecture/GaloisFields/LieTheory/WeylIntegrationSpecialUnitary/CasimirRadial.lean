import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.RadialOperator
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open AddMonoidAlgebra MvPolynomial
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {N : ℕ}

theorem gen_G2 (hN : (N : ℂ) ≠ 0) (k l : ℤ) : evT N (G2 N k l) = (-(4 / N : ℂ)) • PolarizedDiagonalOperator (pk k) (pk l) := by
  rw [polarizedDiagonalOperator_powerSum]
  simp only [G2, evT, map_add, map_mul, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  rw [smul_smul, smul_sub, smul_smul, smul_smul]
  push_cast
  rw [sub_eq_add_neg, ← neg_smul, smul_add, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> field_simp <;> ring

theorem Mop_add (f g : LL N) : Mop (f + g) = Mop f + Mop g := by
  simp only [Mop, Dop_add]; module
theorem Mop_smul (c : ℂ) (f : LL N) : Mop (c • f) = c • Mop f := by
  simp only [Mop, Dop_smul]; module
theorem Mop_laurentVandermonde_eq_zero : Mop (LaurentVandermonde N) = 0 := by simp [Mop, quadraticDiagonalOperator_laurentVandermonde]

theorem Mop_leib (f : LL N) (k : ℤ) : Mop (LaurentVandermonde N * f * pk k) =
    Mop (LaurentVandermonde N * f) * pk k + f * Mop (LaurentVandermonde N * pk k) + (-(4 / N : ℂ)) • (LaurentVandermonde N * PolarizedDiagonalOperator f (pk k)) := by
  simp only [Mop, Dop_mul, quadraticDiagonalOperator_laurentVandermonde, Bop_mul_left, smul_mul_assoc, mul_smul_comm]
  simp only [smul_sub, smul_add, sub_mul, add_mul, mul_sub, mul_add, smul_mul_assoc, mul_smul_comm]
  rw [show (-(4 / N : ℂ)) = (-(2 / N : ℂ)) * 2 by ring, ← smul_smul]
  simp only [mul_comm f, mul_assoc, mul_left_comm f]
  module

theorem inv_all (hN : (N : ℂ) ≠ 0) (Q : TracePolynomial) :
    (∃ Q' : TracePolynomial, (∀ g : Matrix (Fin N) (Fin N) ℂ, g * star g = 1 → star g * g = 1 →
        ∑ x : UnitaryCasimirIndex N, om x * SecondOrderCoefficient (XX x) g Q = evM g Q') ∧ LaurentVandermonde N * evT N Q' = Mop (LaurentVandermonde N * evT N Q)) ∧
    (∀ k : ℤ, ∃ Γ : TracePolynomial, (∀ g : Matrix (Fin N) (Fin N) ℂ, g * star g = 1 → star g * g = 1 →
        ∑ x : UnitaryCasimirIndex N, om x * (2 * (JetLinearCoefficient (XX x) g Q * JetLinearCoefficient (XX x) g (X k))) = evM g Γ) ∧
      evT N Γ = (-(4 / N : ℂ)) • PolarizedDiagonalOperator (evT N Q) (pk k)) := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    refine ⟨⟨0, fun g _ _ => by simp [Ej_C_eq_zero], ?_⟩, fun k => ⟨0, fun g _ _ => by simp [Ca_C_eq_zero], ?_⟩⟩
    · simp only [map_zero, mul_zero, evT, aeval_C, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, Mop_smul, Mop_laurentVandermonde_eq_zero,
        smul_zero]
    · simp only [map_zero, evT, aeval_C, Algebra.algebraMap_eq_smul_one, Bop_smul_left, Bop_one, smul_zero]
  | add p q hp hq =>
    obtain ⟨⟨p', hp1, hp2⟩, hpk⟩ := hp
    obtain ⟨⟨q', hq1, hq2⟩, hqk⟩ := hq
    refine ⟨⟨p' + q', fun g h1 h2 => ?_, ?_⟩, fun k => ?_⟩
    · simp only [Ej_add_eq_add, mul_add, Finset.sum_add_distrib, hp1 g h1 h2, hq1 g h1 h2, map_add]
    · simp only [map_add, mul_add, hp2, hq2, Mop_add]
    · obtain ⟨Γp, hΓp1, hΓp2⟩ := hpk k
      obtain ⟨Γq, hΓq1, hΓq2⟩ := hqk k
      refine ⟨Γp + Γq, fun g h1 h2 => ?_, ?_⟩
      · simp only [Ca_add_eq_add, add_mul, mul_add, Finset.sum_add_distrib, hΓp1 g h1 h2, hΓq1 g h1 h2, map_add]
      · simp only [map_add, hΓp2, hΓq2, Bop_add_left, smul_add]
  | mul_X p l hp =>
    obtain ⟨⟨p', hp1, hp2⟩, hpk⟩ := hp
    obtain ⟨Γl, hΓl1, hΓl2⟩ := hpk l
    refine ⟨⟨p' * X l + p * L1 N l + Γl, fun g h1 h2 => ?_, ?_⟩, fun k => ?_⟩
    · have e : ∀ x : UnitaryCasimirIndex N, om x * SecondOrderCoefficient (XX x) g (p * X l) = om x * SecondOrderCoefficient (XX x) g p * evM g (X l) +
          evM g p * (om x * SecondOrderCoefficient (XX x) g (X l)) + om x * (2 * (JetLinearCoefficient (XX x) g p * JetLinearCoefficient (XX x) g (X l))) := fun x => by
        rw [Ej_mul_eq_add_two_mul_Ca]; ring
      rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        ← Finset.mul_sum, hp1 g h1 h2, casimir_sum_jet_X_eq_eval, hΓl1 g h1 h2]
      simp only [map_add, map_mul]
    · simp only [map_add, map_mul]
      rw [show evT N (X l) = pk l by simp [evT]]
      have e : LaurentVandermonde N * (evT N p' * pk l + evT N p * evT N (L1 N l) + evT N Γl) =
          (LaurentVandermonde N * evT N p') * pk l + evT N p * (LaurentVandermonde N * evT N (L1 N l)) + LaurentVandermonde N * evT N Γl := by ring
      rw [e, hp2, gen_L1 hN, hΓl2, ← mul_assoc (LaurentVandermonde N) (evT N p) (pk l), Mop_leib, mul_smul_comm]
    · obtain ⟨Γk, hΓk1, hΓk2⟩ := hpk k
      refine ⟨Γk * X l + p * G2 N l k, fun g h1 h2 => ?_, ?_⟩
      · have e : ∀ x : UnitaryCasimirIndex N, om x * (2 * (JetLinearCoefficient (XX x) g (p * X l) * JetLinearCoefficient (XX x) g (X k))) =
            evM g (X l) * (om x * (2 * (JetLinearCoefficient (XX x) g p * JetLinearCoefficient (XX x) g (X k)))) +
              evM g p * (om x * (2 * (JetLinearCoefficient (XX x) g (X l) * JetLinearCoefficient (XX x) g (X k)))) := fun x => by
          rw [Ca_mul_leibniz]; ring
        rw [Finset.sum_congr rfl fun x _ => e x, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hΓk1 g h1 h2, casimir_sum_jetLinearCoefficient_mul_eq_eval g h1 h2]
        simp only [map_add, map_mul]; ring
      · simp only [map_add, map_mul, hΓk2, gen_G2 hN]
        rw [show evT N (X l) = pk l by simp [evT], Bop_mul_left]
        simp only [smul_add, smul_mul_assoc, mul_smul_comm]
        try ring
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
