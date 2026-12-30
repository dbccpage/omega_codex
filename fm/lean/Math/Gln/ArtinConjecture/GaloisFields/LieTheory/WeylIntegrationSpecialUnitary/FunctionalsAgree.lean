import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.Functionals
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open MeasureTheory Polynomial
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments
variable {n : ℕ}

def lam (N : ℕ) (w : Fin N → ℤ) : ℂ := -(2 / N : ℂ) * (((DifferenceQuadraticForm w : ℤ) : ℂ) - (QuadraticFormRho N : ℂ))

theorem Mop_iter_coeff {N : ℕ} (j : ℕ) (a : LL N) (w : Fin N → ℤ) : (Mop^[j] a).coeff w = lam N w ^ j * a.coeff w := by
  induction j generalizing a with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply, ih, Mop_coeff, pow_succ]; simp only [lam]; ring

theorem groupIntegralFunctional_eq_constantTermFunctional (μ : Measure (GG n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (Q : TracePolynomial) :
    GroupIntegralFunctional μ Q = ConstantTermFunctional n Q := by
  have hN : ((2 * n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2 * n)
  choose Lf hL1 hL2 using fun P : TracePolynomial => (inv_all hN P).1
  set P : ℕ → TracePolynomial := fun j => Lf^[j] Q with hPdef
  have hPs : ∀ i, P (i + 1) = Lf (P i) := fun i => Function.iterate_succ_apply' Lf i Q
  have hP1 : ∀ i, GroupIntegralFunctional μ (P (i + 1)) = 0 := fun i => by rw [hPs]; exact groupIntegralFunctional_eq_zero_of_casimir μ (P i) _ (hL1 (P i))
  have hP2 : ∀ i, ConstantTermFunctional n (P (i + 1)) = 0 := fun i => by rw [hPs]; exact constantTermFunctional_eq_zero_of_vandermonde_mul_eq (P i) _ (hL2 (P i))
  have hPA : ∀ j, LaurentVandermonde (2 * n + 1) * evT (2 * n + 1) (P j) = Mop^[j] (LaurentVandermonde (2 * n + 1) * evT (2 * n + 1) Q) := by
    intro j; induction j with
    | zero => rfl
    | succ j ih => rw [hPs, hL2, ih, Function.iterate_succ_apply']
  set a0 := LaurentVandermonde (2 * n + 1) * evT (2 * n + 1) Q
  set E : Finset ℂ := (a0.coeff.support.image (lam (2 * n + 1))).filter (· ≠ 0)
  set q : ℂ[X] := ∏ e ∈ E, (X - C e)
  have hq0 : q.eval 0 ≠ 0 := by
    rw [eval_prod, Finset.prod_ne_zero_iff]; intro e he
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_ne_zero]; exact (Finset.mem_filter.1 he).2
  set K : TracePolynomial := (q.eval 0)⁻¹ • ∑ j ∈ Finset.range (q.natDegree + 1), q.coeff j • P j
  have hsplit : ∀ (La : TracePolynomial → ℂ), (∀ c P', La (c • P') = c * La P') →
      (∀ {ι : Type} (s : Finset ι) (f : ι → TracePolynomial), La (∑ i ∈ s, f i) = ∑ i ∈ s, La (f i)) →
      (∀ i, La (P (i + 1)) = 0) → La K = La Q := by
    intro La hs hsum h0
    rw [hs, hsum, Finset.sum_range_succ']
    simp only [hs, h0, mul_zero, Finset.sum_const_zero, zero_add]
    rw [coeff_zero_eq_eval_zero, ← mul_assoc, inv_mul_cancel₀ hq0, one_mul]; rfl
  have hK1 : GroupIntegralFunctional μ K = GroupIntegralFunctional μ Q := hsplit (GroupIntegralFunctional μ) (groupIntegralFunctional_smul μ) (fun s f => groupIntegralFunctional_sum μ s f) hP1
  have hK2 : ConstantTermFunctional n K = ConstantTermFunctional n Q := hsplit (ConstantTermFunctional n) constantTermFunctional_smul (fun s f => constantTermFunctional_sum s f) hP2
  have hAK : ∀ w, (LaurentVandermonde (2 * n + 1) * evT (2 * n + 1) K).coeff w = (q.eval 0)⁻¹ * q.eval (lam _ w) * a0.coeff w := by
    intro w
    simp only [K, map_smul, map_sum, mul_smul_comm, Finset.mul_sum, hPA, AddMonoidAlgebra.coeff_smul,
      AddMonoidAlgebra.coeff_sum, Finsupp.smul_apply, Finsupp.coe_finset_sum, Finset.sum_apply, smul_eq_mul,
      Mop_iter_coeff]
    rw [eval_eq_sum_range (x := lam _ w), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hsph : ∀ w, (LaurentVandermonde (2 * n + 1) * evT (2 * n + 1) K).coeff w ≠ 0 → DifferenceQuadraticForm w = QuadraticFormRho (2 * n + 1) := by
    intro w hw
    rw [hAK] at hw
    by_contra hne
    have hlam : lam _ w ≠ 0 := by
      simp only [lam, ne_eq, mul_eq_zero, neg_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, hN, or_self,
        false_or, sub_eq_zero]
      exact_mod_cast hne
    have ha : a0.coeff w ≠ 0 := fun h => hw (by rw [h, mul_zero])
    have hE : lam _ w ∈ E := Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨w, Finsupp.mem_support_iff.2 ha, rfl⟩, hlam⟩
    have : q.eval (lam _ w) = 0 := by
      rw [eval_prod]; exact Finset.prod_eq_zero hE (by simp)
    exact hw (by rw [this, mul_zero, zero_mul])
  have hcst := kernel (by omega) (evT (2 * n + 1) K) (fun σ => pa_evT_eq_evT σ K) hsph
  rw [← hK1, ← hK2, groupIntegralFunctional_eq_eval_one_of_constant_weights μ K hcst, constantTermFunctional_eq_eval_one_of_constant_weights K hcst]
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
