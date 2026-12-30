import Gln.AnabelianGeometry.ProPGrothendieckConjecture.BigImage.LieAlgebraStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MultiplicityOne.PadicLogarithmUnipotents

noncomputable section
namespace ProPGrothendieck.BigImage₂
open Matrix Finset Module ProPGrothendieck.MonodromyTensorLemmas.K
open scoped Kronecker
open Filter Topology Matrix.Norms.Operator in
theorem scalarNearOneByLogarithms_holds : ScalarNearOneByLogarithms := by
  intro p hp m N _ _ _ _ ρ c h
  refine ((c.tendsto' 1 1 ρ.map_one).eventually (@MultiplicityOne₅.eventually_exists_isPadicLogarithm p _ _ _ _ (FiniteDimensional.complete ℂ_[p] _))).mono fun n ⟨L, ⟨f, f1, f2, _, f3⟩, _, cm⟩ => ?_
  have f0 : f 0 = 1 := by simpa using f1 0
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (h.le (x := L) (show L ⊗ₖ 1 - 1 ⊗ₖ Lᵀ ∈ Submodule.span ℂ_[p] ((fun a => a ⊗ₖ a.adjugateᵀ) '' Set.range ρ) from (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun μ z => by_contra fun o => by
    obtain ⟨k, a, b, e⟩ := MultiplicityOne₅.exists_bilinear_eq_sum_mul (((kroneckerBilinear (R := ℂ_[p])).compl₂ (transposeLinearEquiv m m ℂ_[p] ℂ_[p]).toLinearMap).compr₂ μ)
    replace e : ∀ x y, μ (x ⊗ₖ yᵀ) = ∑ i, a i x * b i y := e
    have d := HasDerivAt.fun_sum (u := univ) fun i _ => (((a i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ f2).mul ((b i).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt _ (HasDerivAt.scomp_of_eq 0 f2 (hasDerivAt_neg 0) neg_zero.symm)))
    obtain ⟨s, t⟩ := ((tendsto_nhdsWithin_iff.2 ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := (p : ℂ_[p])) (AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal.padicComplex_norm_prime₄.trans_lt (inv_lt_one_of_one_lt₀ (mod_cast hp.out.one_lt))), .of_forall fun _ => pow_ne_zero _ (mod_cast hp.out.ne_zero)⟩).eventually
      (d.eventually_ne (c := 0) fun z => o (by
        have := e L 1
        rw [transpose_one] at this
        refine ((map_sub μ ..).trans (congrArg₂ _ this (e 1 L))).trans (.trans ?_ z)
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun i _ => show _ = a i L * b i (f (-0)) + a i (f 0) * b i ((-1 : ℂ_[p]) • L) by simp [f0, sub_eq_add_neg]))).exists
    rw [← Nat.cast_pow] at t
    generalize p ^ s = s at t
    have i := (f3 _ _ (MultiplicityOne₅.norm_natCast_padicComplex_le_one₅ s) ((norm_neg _).trans_le (MultiplicityOne₅.norm_natCast_padicComplex_le_one₅ s))).symm.trans (add_neg_cancel (s : ℂ_[p]) ▸ f0)
    refine t ((e ..).symm.trans ?_)
    rw [Function.comp, ← inv_eq_right_inv i, f1, ← map_pow, Matrix.inv_def, transpose_smul, kronecker_smul, map_smul, (Submodule.mem_dualAnnihilator _).1 z _ (Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩), smul_zero]))
  exact (mem_range_scalar_iff_commute_single'.2 fun i j => (cm _ ((Commute.one_left _).smul_left a)).symm).imp fun c o => by rw [← o, scalar_apply, smul_one_eq_diagonal]
end ProPGrothendieck.BigImage₂
