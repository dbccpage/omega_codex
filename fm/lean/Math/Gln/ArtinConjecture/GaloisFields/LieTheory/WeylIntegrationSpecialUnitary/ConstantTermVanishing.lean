import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.ConstantTerm
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open MeasureTheory Complex
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {n : ℕ}

theorem Qv_add_cst {N : ℕ} (v : Fin N → ℤ) (j : ℤ) : DifferenceQuadraticForm (v + cst j) = DifferenceQuadraticForm v := by
  simp [DifferenceQuadraticForm, cst]

theorem constantTerm_mul_mo (f : LL (2 * n + 1)) (u : Fin (2 * n + 1) → ℤ) :
    SpecialTorusConstantTerm (f * mo u) = ∑ w ∈ f.coeff.support, if IsConstantWeight (w + u) then f.coeff w else 0 := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single f]
  rw [Finsupp.sum, Finset.sum_mul, constantTerm_sum₂]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [mo, AddMonoidAlgebra.single_mul_single, mul_one, constantTerm_single₂]

theorem Av_eq_sum_sign_smul_mo_vs {N : ℕ} : LaurentVandermonde N = ∑ σ : Equiv.Perm (Fin N), ((σ.sign : ℤ) : ℂ) • mo (vs σ) := Av_eq_sum_sign_smul_mo

theorem isConstantWeight_vs_sub_vs_iff (σ π : Equiv.Perm (Fin (2 * n + 1))) : IsConstantWeight (vs σ + -vs π) ↔ σ = π := by
  rw [isConstantWeight_iff]
  constructor
  · rintro ⟨j, hj⟩
    exact (eq_of_vs_add_cst_eq (by omega) σ π 0 j (by rw [← hj]; ext a; simp [cst])).1
  · rintro rfl; exact ⟨0, by ext a; simp [cst]⟩

theorem constantTerm_Av_mul_iota_Av_eq_factorial : SpecialTorusConstantTerm (LaurentVandermonde (2 * n + 1) * iota _ (LaurentVandermonde (2 * n + 1))) = ((2 * n + 1).factorial : ℂ) := by
  rw [iota_laurentVandermonde]
  conv_lhs => rw [Av_eq_sum_sign_smul_mo_vs]
  rw [Finset.sum_mul_sum, constantTerm_sum₂]
  simp only [smul_mul_smul_comm, laurentMonomial_mul_laurentMonomial₂, constantTerm_sum₂, constantTerm_smul]
  simp only [mo, constantTerm_single₂, isConstantWeight_vs_sub_vs_iff]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [Finset.sum_congr rfl fun σ _ => show ((σ.sign : ℤ) : ℂ) * ((σ.sign : ℤ) : ℂ) = 1 by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]]
  simp [Fintype.card_perm]

theorem Mop_coeff {N : ℕ} (a : LL N) (w : Fin N → ℤ) :
    (Mop a).coeff w = -(2 / N : ℂ) * (((DifferenceQuadraticForm w : ℤ) : ℂ) - (QuadraticFormRho N : ℂ)) * a.coeff w := by
  simp only [Mop, AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_sub, Finsupp.smul_apply, Finsupp.sub_apply,
    Dop_apply, smul_eq_mul]
  ring

theorem constantTerm_Mop_mul_iota_Av_eq_zero (a : LL (2 * n + 1)) : SpecialTorusConstantTerm (Mop a * iota _ (LaurentVandermonde (2 * n + 1))) = 0 := by
  rw [iota_laurentVandermonde, Finset.mul_sum, constantTerm_sum₂]
  refine Finset.sum_eq_zero fun π _ => ?_
  rw [mul_smul_comm, constantTerm_smul, constantTerm_mul_mo]
  rw [Finset.sum_eq_zero, mul_zero]
  intro w _
  split_ifs with h
  · obtain ⟨j, hj⟩ := (isConstantWeight_iff _).1 h
    have hw : w = vs π + cst j := by rw [← hj]; abel
    rw [Mop_coeff, hw, Qv_add_cst, show vs π = (fun a => ((π.symm a : ℕ) : ℤ)) from rfl, Qv_perm_symm_eq_Qr]
    simp [QuadraticFormRho]
  · rfl
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
