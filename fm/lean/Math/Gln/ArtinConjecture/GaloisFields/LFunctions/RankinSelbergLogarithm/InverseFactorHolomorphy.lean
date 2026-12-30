import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.WeightsTensorDual
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.SmallParameters.FinitePlace
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalConstants.InverseLFactorPolynomial
set_option autoImplicit false
open Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.i3
open LocalCorrespondence LocalCorrespondence.LF ArtinGaloisProofs.SmallParameterLocalFactorBounds ArtinGaloisProofs.a12_ht
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem norm_Linv_bounds {U : WD x n} {Φ : x.W} {θ : ℝ} (hG : Gd Φ θ U) (s : ℂ) {y : ℝ}
    (hy : (x.q : ℝ) ^ (θ - s.re) ≤ y) (hy1 : y < 1) :
    Real.exp (-(n * -Real.log (1 - y))) ≤ ‖U.WeilDeligneLFactorInv Φ s‖ ∧ ‖U.WeilDeligneLFactorInv Φ s‖ ≤ Real.exp (n * -Real.log (1 - y)) := by
  have hq : (0 : ℝ) < x.q := by linarith [qR_one_lt x]
  have hy0 : 0 ≤ y := (Real.rpow_nonneg hq.le _).trans hy
  set K := -Real.log (1 - y) with hK
  have hp : 0 < 1 - y := by linarith
  have hK0 : y ≤ K := by rw [hK]; linarith [Real.log_le_sub_one_of_pos hp]
  have hst : ∀ a ∈ U.inertiaInvariantsKerMonodromy, (1 - (x.q : ℂ) ^ (-s) • U.ρ Φ).mulVecLin a ∈ U.inertiaInvariantsKerMonodromy := fun a ha => by
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact sub_mem ha (Submodule.smul_mem _ _ (mulVec_mem_invN U Φ a ha))
  rw [WD.WeilDeligneLFactorInv, detOn, dif_pos hst]
  set f := (1 - (x.q : ℂ) ^ (-s) • U.ρ Φ).mulVecLin.restrict hst with hf
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  have hroot : ∀ z ∈ f.charpoly.roots, Real.exp (-K) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp K := fun z hz => by
    obtain ⟨a, ha⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly f z).2
      (Polynomial.isRoot_of_mem_roots hz)).exists_hasEigenvector
    have hc : (x.q : ℂ) ^ (-s) ≠ 0 := fun e => by
      have := norm_cpow_eq_rpow_re_of_pos hq (-s)
      rw [ofReal_natCast, e, norm_zero] at this
      linarith [Real.rpow_pos_of_pos hq (-s).re]
    have e : (a : Fin n → ℂ) - (x.q : ℂ) ^ (-s) • (U.ρ Φ *ᵥ (a : Fin n → ℂ)) = z • (a : Fin n → ℂ) := by
      have := congrArg Subtype.val ha.apply_eq_smul
      simpa [hf, Matrix.sub_mulVec, Matrix.smul_mulVec] using this
    have e2 : U.ρ Φ *ᵥ (a : Fin n → ℂ) = ((1 - z) / (x.q : ℂ) ^ (-s)) • (a : Fin n → ℂ) := by
      rw [div_eq_inv_mul, mul_smul, sub_smul, one_smul, ← e, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul]
    have hN : U.N *ᵥ (a : Fin n → ℂ) = 0 := (Submodule.mem_inf.1 a.2).2
    have hμ := norm_frobenius_eigenvalue_ker_monodromy_le hG (fun e => ha.2 (Subtype.ext e)) hN e2
    rw [norm_div, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hq, div_le_iff₀ (Real.rpow_pos_of_pos hq _),
      ← Real.rpow_add hq, neg_re, ← sub_eq_add_neg] at hμ
    have h1 : ‖1 - z‖ ≤ y := hμ.trans hy
    have h2 := norm_sub_norm_le (1 : ℂ) z
    have h3 := norm_sub_norm_le z 1
    rw [norm_one, norm_sub_rev] at h3
    rw [norm_one] at h2
    constructor
    · rw [hK, neg_neg, Real.exp_log hp]; linarith
    · linarith [Real.add_one_le_exp K]
  have hcard : (f.charpoly.roots.card : ℝ) ≤ n := by
    have h := f.charpoly.card_roots'
    rw [LinearMap.charpoly_natDegree] at h
    exact_mod_cast h.trans ((Submodule.finrank_le _).trans (le_of_eq (by simp)))
  have key : ∀ m : Multiset ℂ, (∀ z ∈ m, Real.exp (-K) ≤ ‖z‖ ∧ ‖z‖ ≤ Real.exp K) →
      Real.exp (-(m.card * K)) ≤ ‖m.prod‖ ∧ ‖m.prod‖ ≤ Real.exp (m.card * K) := fun m => by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons z m ih =>
      intro h
      obtain ⟨i1, i2⟩ := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
      obtain ⟨z1, z2⟩ := h z (Multiset.mem_cons_self z m)
      rw [Multiset.prod_cons, norm_mul, Multiset.card_cons]
      push_cast
      rw [show ((m.card : ℝ) + 1) * K = K + m.card * K by ring, neg_add, Real.exp_add, Real.exp_add]
      exact ⟨mul_le_mul z1 i1 (Real.exp_nonneg _) (norm_nonneg _), mul_le_mul z2 i2 (norm_nonneg _) (Real.exp_nonneg _)⟩
  have hK1 : 0 ≤ K := hy0.trans hK0
  obtain ⟨k1, k2⟩ := key _ hroot
  exact ⟨le_trans (Real.exp_le_exp.2 (by nlinarith)) k1, k2.trans (Real.exp_le_exp.2 (by nlinarith))⟩

theorem differentiable_Linv₂ (V : WD x n) (Φ : x.W) : Differentiable ℂ (V.WeilDeligneLFactorInv Φ) := by
  obtain ⟨P, -, hP⟩ := ArtinGaloisProofs.e_loc3.inverse_lFactor_eq_polynomial_eval V Φ
  rw [show V.WeilDeligneLFactorInv Φ = fun s => P.eval ((x.q : ℂ) ^ (-s)) from funext hP]
  have hq : (x.q : ℂ) ≠ 0 := by
    have := qR_one_lt x
    exact_mod_cast (show x.q ≠ 0 by exact_mod_cast (by linarith : (x.q : ℝ) ≠ 0))
  exact (Polynomial.differentiable P).comp (differentiable_id.neg.const_cpow (Or.inl hq))

end ArtinGaloisProofs.i3
