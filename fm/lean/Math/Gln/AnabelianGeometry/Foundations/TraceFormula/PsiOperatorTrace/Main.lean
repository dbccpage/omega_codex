import Mathlib
import Gln.AnabelianGeometry.Foundations.Algebra.FrobeniusModels.LocalizedPolynomialRing
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.VanishingPolynomial
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.PsiOnPolynomials
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.TraceInBasis
import Gln.AnabelianGeometry.Foundations.TraceFormula.PsiOperatorTrace.DegreeBounds

noncomputable section

namespace PadicSections
namespace G
namespace PsiOperatorTraceMain

open Polynomial

theorem psiOperatorTrace_holds : PadicSections.G.StableImageTrace.LocalizedRingTraceFormula := by
  intro R _ _ p f κ hp hf hκ Y μ hYμ hcard hroot hunit hpow D _ hsi hC hy ev hev b
  have hQ2 : 2 ≤ p ^ f := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
  have hQ0 : 0 < p ^ f := by omega
  have hprimePowSubOnePos : 0 < p ^ f - 1 := by omega
  have hΛ : 0 < p ^ κ := pow_pos hp.pos κ
  have hYQ : ∀ a ∈ Y, a ^ (p ^ f) = a := fun a ha => by
    have h := hroot a (hYμ ha)
    calc a ^ (p ^ f) = a ^ (p ^ f - 1) * a := by
          rw [← pow_succ]
          congr 1
          omega
      _ = a := by rw [h, one_mul]
  have hE := VanishingPolynomial.expand_vanishingPolynomialWithZero R Y (p ^ f) (by omega) hYQ
  have hG := VanishingPolynomial.G0_pow R p f κ hp hκ Y hYQ
  obtain ⟨⟨g, ⟨_, M, rfl⟩⟩, hg⟩ := IsLocalization.surj (Submonoid.powers (X * ∏ a ∈ Y, (X - C a))) b
  have hg' : b * algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.VanishingPolynomialWithZero R Y ^ M) = algebraMap R[X] (StableImageTrace.A0 R Y) g := hg
  refine ⟨p ^ κ * (M + 1) + g.natDegree, fun N hN Tb hTb hst => ?_⟩
  obtain ⟨r, t, hNrt, ht⟩ : ∃ r t, N = r + p ^ κ * t ∧ M + 1 ≤ t :=
    ⟨N % p ^ κ, N / p ^ κ, (Nat.mod_add_div N (p ^ κ)).symm,
      (Nat.le_div_iff_mul_le hΛ).2 (by rw [mul_comm]; omega)⟩
  have hqΛ : 1 ≤ (p ^ f - 1) * p ^ κ := Nat.mul_pos hprimePowSubOnePos hΛ
  have htle : t ≤ (p ^ f - 1) * p ^ κ * t := Nat.le_mul_of_pos_left t hqΛ
  obtain ⟨e', he', he1⟩ : ∃ e', e' + M = (p ^ f - 1) * p ^ κ * t ∧ 1 ≤ e' :=
    ⟨(p ^ f - 1) * p ^ κ * t - M, Nat.sub_add_cancel (by omega), by omega⟩
  obtain ⟨K, hKdef⟩ : ∃ K : R[X], K = g * VanishingPolynomial.G0 R Y (p ^ f) ^ r * VanishingPolynomial.VanishingPolynomialWithZero R Y ^ e' := ⟨_, rfl⟩
  have hGi : algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.G0 R Y (p ^ f)) ^ p ^ κ =
      algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.VanishingPolynomialWithZero R Y) ^ ((p ^ f - 1) * p ^ κ) := by
    rw [← map_pow, ← map_pow, hG]
  have hK : algebraMap R[X] (StableImageTrace.A0 R Y) (VanishingPolynomial.G0 R Y (p ^ f)) ^ N * b =
      algebraMap R[X] (StableImageTrace.A0 R Y) K := by
    rw [hKdef, map_mul, map_mul, map_pow, map_pow, ← hg', map_pow]
    rw [hNrt, pow_add, pow_mul, hGi, ← pow_mul, ← he', pow_add]
    ring
  have hA : g.natDegree ≤ N := by omega
  have hKdeg : K.natDegree ≤ g.natDegree + r * ((p ^ f - 1) * (Y.card + 1)) + e' * (Y.card + 1) := by
    rw [hKdef]
    refine le_trans natDegree_mul_le ?_
    refine add_le_add (le_trans natDegree_mul_le (add_le_add le_rfl ?_)) ?_
    · exact le_trans natDegree_pow_le (Nat.mul_le_mul_left r (VanishingPolynomialDegreeBounds.natDeg_G0 R Y (p ^ f)))
    · exact le_trans natDegree_pow_le (Nat.mul_le_mul_left e' (VanishingPolynomialDegreeBounds.natDegree_vanishingPolynomial_le R Y))
  have hdeg : K.natDegree < (p ^ f - 1) * (N * (Y.card + 2) + 1) := by
    have a1 : e' * (Y.card + 1) ≤ ((p ^ f - 1) * p ^ κ * t) * (Y.card + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have a2 : N ≤ (p ^ f - 1) * N := Nat.le_mul_of_pos_left N hprimePowSubOnePos
    have a3 : (p ^ f - 1) * (N * (Y.card + 2) + 1) = r * ((p ^ f - 1) * (Y.card + 1)) +
        ((p ^ f - 1) * p ^ κ * t) * (Y.card + 1) + (p ^ f - 1) * N + (p ^ f - 1) := by
      rw [hNrt]; ring
    linarith
  have hT : ∀ j : Fin (N * (Y.card + 2) + 1), Tb (BasisTraceComputation.ev R Y N j) =
      ∑ i : Fin (N * (Y.card + 2) + 1), (contract (p ^ f) (K * X ^ (j : ℕ))).coeff (i : ℕ) •
        BasisTraceComputation.ev R Y N i := by
    intro j
    rw [hTb, BasisTraceComputation.ev, VanishingPolynomialDegreeBounds.psi_ev D hsi hC hy hE b K N hK j,
      VanishingPolynomialDegreeBounds.expand_ev Y N _ (fun n hn => VanishingPolynomialDegreeBounds.contract_coeff_zero (p ^ f) hQ0 K
        (N * (Y.card + 2)) j n hdeg (Nat.le_of_lt_succ j.isLt) hn)]
  rw [BasisTraceComputation.trace_core R Y N Tb hst (fun j i => (contract (p ^ f) (K * X ^ (j : ℕ))).coeff (i : ℕ)) hT]
  simp only [VanishingPolynomialDegreeBounds.contract_diag (p ^ f) hQ0 K]
  rw [VanishingPolynomialDegreeBounds.sum_eval μ (p ^ f - 1) hprimePowSubOnePos hpow K (N * (Y.card + 2)) hdeg,
    ← Finset.sum_sdiff hYμ]
  have hY0 : ∑ z ∈ Y, K.eval z = 0 := by
    refine Finset.sum_eq_zero fun z hz => ?_
    have hEz : (VanishingPolynomial.VanishingPolynomialWithZero R Y).eval z = 0 := by
      unfold VanishingPolynomial.VanishingPolynomialWithZero
      rw [eval_mul, eval_prod, Finset.prod_eq_zero hz (by simp), mul_zero]
    rw [hKdef, eval_mul, eval_pow, hEz, zero_pow (by omega), mul_zero]
  rw [hY0, add_zero]
  refine Finset.sum_congr rfl fun z hz => ?_
  obtain ⟨hz1, hz2⟩ := hev z hz
  have hcomp : (ev z).comp (algebraMap R[X] (StableImageTrace.A0 R Y)) = Polynomial.evalRingHom z := by
    apply Polynomial.ringHom_ext
    · intro a
      simp [hz2]
    · simpa using hz1
  have hevP : ∀ P : R[X], ev z (algebraMap R[X] (StableImageTrace.A0 R Y) P) = P.eval z := fun P => by
    have := RingHom.congr_fun hcomp P
    simpa using this
  have hEu : IsUnit ((VanishingPolynomial.VanishingPolynomialWithZero R Y).eval z) := by
    rw [← hevP]
    exact (BasisTraceComputation.isUnit_algebraMap_EP R Y).map (ev z)
  have hzQ : z ^ (p ^ f) = z := by
    have h := hroot z (Finset.mem_sdiff.1 hz).1
    calc z ^ (p ^ f) = z ^ (p ^ f - 1) * z := by
          rw [← pow_succ]
          congr 1
          omega
      _ = z := by rw [h, one_mul]
  have hG1 : (VanishingPolynomial.G0 R Y (p ^ f)).eval z = 1 := by
    have h := congrArg (eval z) hE
    rw [expand_eval, hzQ, eval_mul] at h
    exact hEu.mul_left_cancel (by rw [mul_one]; exact h.symm)
  have hE1 : (VanishingPolynomial.VanishingPolynomialWithZero R Y).eval z ^ ((p ^ f - 1) * p ^ κ) = 1 := by
    have h := congrArg (eval z) hG
    rw [eval_pow, eval_pow, hG1, one_pow] at h
    exact h.symm
  have hgz : g.eval z = ev z b * (VanishingPolynomial.VanishingPolynomialWithZero R Y).eval z ^ M := by
    have h := congrArg (ev z) hg'
    rw [map_mul, hevP, hevP, eval_pow] at h
    exact h.symm
  rw [hKdef, eval_mul, eval_mul, eval_pow, eval_pow, hgz, hG1, one_pow, mul_one, mul_assoc,
    ← pow_add, add_comm M e', he', pow_mul, hE1, one_pow, mul_one]

end PsiOperatorTraceMain
end G
end PadicSections
