import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProcyclicMoments.GrowthOrderBound.Statements

namespace AbsoluteGrothendieck.ScaledProcyclicMoments.O
open Polynomial AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ScaledProcyclicMoments.W
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem monic_one_add_X_pow_sub_one : ((1 + X : ℂ_[p][X]) ^ p - 1).Monic := by
  have hm0 : ((1 + X : ℂ_[p][X]) ^ p).Monic := by
    rw [add_comm, ← C_1]; exact (monic_X_add_C 1).pow _
  have hnd : ((1 + X : ℂ_[p][X]) ^ p).natDegree = p := by
    rw [add_comm, ← C_1, natDegree_pow, natDegree_X_add_C, mul_one]
  refine hm0.sub_of_left ?_
  rw [degree_one, degree_eq_natDegree hm0.ne_zero, hnd]
  exact_mod_cast (Fact.out : p.Prime).pos

theorem natDegree_one_add_X_pow_sub_one : ((1 + X : ℂ_[p][X]) ^ p - 1).natDegree = p := by
  have hnd : ((1 + X : ℂ_[p][X]) ^ p).natDegree = p := by
    rw [add_comm, ← C_1, natDegree_pow, natDegree_X_add_C, mul_one]
  rw [natDegree_sub_eq_left_of_natDegree_lt (by rw [natDegree_one, hnd]; exact (Fact.out : p.Prime).pos),
    hnd]

theorem coeff_modByMonic_eq_sum_changeOfBasis (e : ℕ) (ζ : ℂ_[p]) (om : ℂ_[p][X]) {k : ℕ} (hk : k < p ^ e) (i : ℕ) :
    ((CyclotomicNewtonPolynomial p ζ k) %ₘ om).coeff i =
      ∑ k' ∈ Finset.range (p ^ e), BinomialToDualMatrix p e ζ k' k * (X ^ k' %ₘ om).coeff i := by
  conv_lhs => rw [(CyclotomicNewtonPolynomial p ζ k).as_sum_range' (p ^ e) (by rw [Nn_natDegree]; exact hk)]
  rw [← modByMonicHom_apply, map_sum, finsetSum_coeff]
  refine Finset.sum_congr rfl fun k' hk' => ?_
  rw [Finset.mem_range] at hk'
  rw [← smul_X_eq_monomial, map_smul, coeff_smul, smul_eq_mul, modByMonicHom_apply, BinomialToDualMatrix,
    dif_pos ⟨hk', hk⟩]
  rfl

theorem O3 : ClassesModPInDualBasis p := by
  intro e ζ he hζ b x
  have hbet1 : ∀ i, levelBinomialFunction p 1 i x = ∑ k' ∈ Finset.range (p ^ e),
      ((X : ℂ_[p][X]) ^ k' %ₘ ((1 + X) ^ p - 1)).coeff i *
        ∑ k ∈ Finset.range (p ^ e), BinomialToDualMatrix p e ζ k' k * gam p e ζ k x := by
    intro i
    rw [levelBinomialFunction_eq_sum_modByMonic p he ((1 + X) ^ p - 1) (monic_one_add_X_pow_sub_one p) (by rw [pow_one])
      (by rw [natDegree_one_add_X_pow_sub_one, pow_one]) i x]
    refine Finset.sum_congr rfl fun k' hk' => ?_
    rw [levelBinomialFunction_eq_sum_binomialToDualMatrix p e ζ k' (Finset.mem_range.1 hk') x]
  rw [(binomial_basis_holds p).2 1 b x, pow_one]
  simp_rw [hbet1]
  have hB : ∀ k ∈ Finset.range (p ^ e), LevelOneClassCoeff p ζ k b * gam p e ζ k x =
      (∑ i ∈ Finset.range p, (((-1 : ℤ) ^ (i - b) * (i.choose b : ℤ) : ℤ) : ℂ_[p]) *
        ∑ k' ∈ Finset.range (p ^ e), BinomialToDualMatrix p e ζ k' k *
          ((X : ℂ_[p][X]) ^ k' %ₘ ((1 + X) ^ p - 1)).coeff i) * gam p e ζ k x := by
    intro k hk
    rw [LevelOneClassCoeff]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [coeff_modByMonic_eq_sum_changeOfBasis p e ζ _ (Finset.mem_range.1 hk) i]
  rw [Finset.sum_congr rfl hB]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  refine (Finset.sum_congr rfl fun i _ => Finset.sum_comm).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k' _ => ?_
  ring

end
end AbsoluteGrothendieck.ScaledProcyclicMoments.O
