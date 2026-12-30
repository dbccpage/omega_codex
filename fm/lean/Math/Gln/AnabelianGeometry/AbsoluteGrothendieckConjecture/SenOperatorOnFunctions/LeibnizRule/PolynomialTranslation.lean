import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorOnFunctions.DerivativeOnFunctions
import Gln.ForMathlib.Compatibility.MemLp
namespace AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound Filter Topology
noncomputable section
variable (p : ℕ) [Fact p.Prime]

open MvPolynomial

section
variable {R : ℕ} {K : Type} [CommRing K]

def mvPolynomialTranslate (a : Fin R → K) (Φ : MvPolynomial (Fin R) K) : MvPolynomial (Fin R) K :=
  aeval (fun k => X k + C (a k)) Φ

theorem eval_mvPolynomialTranslate (a b : Fin R → K) (Φ : MvPolynomial (Fin R) K) :
    eval b (mvPolynomialTranslate a Φ) = eval (fun k => b k + a k) Φ := by
  induction Φ using MvPolynomial.induction_on with
  | C r => simp [mvPolynomialTranslate]
  | add f g hf hg => simp only [mvPolynomialTranslate, map_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf => simp only [mvPolynomialTranslate, map_mul, aeval_X, map_add, eval_X, eval_C] at hf ⊢; rw [hf]

theorem coeff_zero_eq_eval_zero₂ (Φ : MvPolynomial (Fin R) K) : coeff 0 Φ = eval 0 Φ := by
  rw [eval_zero]; rfl

theorem coeff_single_mvPolynomialTranslate (a : Fin R → K) (i : Fin R) (Φ : MvPolynomial (Fin R) K) :
    coeff (Finsupp.single i 1) (mvPolynomialTranslate a Φ) = eval a (pderiv i Φ) := by
  induction Φ using MvPolynomial.induction_on with
  | C r =>
    simp only [mvPolynomialTranslate, aeval_C, pderiv_C, map_zero, algebraMap_eq, CompatibilityTheory.MvPolynomial.coeff_C]
    rw [if_neg]; exact fun h => by simpa using (Finsupp.single_eq_zero.mp h.symm)
  | add f g hf hg => simp only [mvPolynomialTranslate, map_add, CompatibilityTheory.MvPolynomial.coeff_add] at hf hg ⊢; rw [hf, hg]
  | mul_X f k hf =>
    have e1 : mvPolynomialTranslate a (f * X k) = mvPolynomialTranslate a f * X k + mvPolynomialTranslate a f * C (a k) := by
      simp [mvPolynomialTranslate, mul_add]
    rw [e1, CompatibilityTheory.MvPolynomial.coeff_add, mul_comm _ (C _), CompatibilityTheory.MvPolynomial.coeff_C_mul, CompatibilityTheory.MvPolynomial.coeff_mul_X', hf, Derivation.leibniz, pderiv_X]
    by_cases hk : k = i
    · subst hk
      simp only [Finsupp.mem_support_iff, Finsupp.single_eq_same, ne_eq, one_ne_zero,
        not_false_eq_true, if_true, tsub_self, coeff_zero_eq_eval_zero₂, eval_mvPolynomialTranslate]
      simp [mul_comm]
    · have : k ∉ (Finsupp.single i (1 : ℕ)).support := by
        simp [Finsupp.single_apply, Ne.symm hk]; exact hk
      rw [if_neg this]
      simp [Pi.single_apply, hk, mul_comm]
end

section
variable {R : ℕ}

theorem bdeg_fst_add_snd (w : Fin R → ℕ) (s : Fin R →₀ ℕ) : (exponentBidegree w s).1 + (exponentBidegree w s).2 = ∑ i, s i := by
  unfold exponentBidegree; simp only; rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

theorem bdeg_add_single (w : Fin R → ℕ) (s : Fin R →₀ ℕ) (i : Fin R) :
    exponentBidegree w (s + Finsupp.single i 1) = if w i = 0 then ((exponentBidegree w s).1 + 1, (exponentBidegree w s).2)
      else ((exponentBidegree w s).1, (exponentBidegree w s).2 + 1) := by
  have k0 : ∀ k, (if w k = 0 then (s + Finsupp.single i 1 : Fin R →₀ ℕ) k else 0) =
      (if w k = 0 then s k else 0) + (if k = i then (if w i = 0 then 1 else 0) else 0) := by
    intro k; by_cases hk : k = i
    · subst hk; split_ifs <;> simp_all
    · simp [Finsupp.single_apply, Ne.symm hk, hk]
  have k1 : ∀ k, (if w k = 0 then 0 else (s + Finsupp.single i 1 : Fin R →₀ ℕ) k) =
      (if w k = 0 then 0 else s k) + (if k = i then (if w i = 0 then 0 else 1) else 0) := by
    intro k; by_cases hk : k = i
    · subst hk; split_ifs <;> simp_all
    · simp [Finsupp.single_apply, Ne.symm hk, hk]
  unfold exponentBidegree
  rw [Finset.sum_congr rfl fun k _ => k0 k, Finset.sum_congr rfl fun k _ => k1 k,
    Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  by_cases h : w i = 0 <;> simp [h]
end

section
variable {R : ℕ} {K : Type} [CommRing K]

theorem finsupp_prod_pow_eq_prod_univ (a : Fin R → K) (s : Fin R →₀ ℕ) : (s.prod fun n e => a n ^ e) = ∏ i, a i ^ s i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

theorem eval_eq_sum_of_support_subset (S : Finset (Fin R →₀ ℕ)) (Φ : MvPolynomial (Fin R) K) (h : ∀ s ∈ Φ.support, s ∈ S)
    (a : Fin R → K) : eval a Φ = ∑ s ∈ S, coeff s Φ * ∏ i, a i ^ s i := by
  rw [eval_eq']
  refine Finset.sum_subset h fun s _ hs => ?_
  rw [notMem_support_iff.mp hs, zero_mul]

theorem coeff_sum_monomial_ite (S : Finset (Fin R →₀ ℕ)) (g : (Fin R →₀ ℕ) → K) (t : Fin R →₀ ℕ) :
    coeff t (∑ s ∈ S, monomial s (g s)) = if t ∈ S then g t else 0 := by
  simp [coeff_sum, coeff_monomial]

theorem eval_sum_monomial_eq (S : Finset (Fin R →₀ ℕ)) (g : (Fin R →₀ ℕ) → K) (a : Fin R → K) :
    eval a (∑ s ∈ S, monomial s (g s)) = ∑ s ∈ S, g s * ∏ i, a i ^ s i := by
  simp [eval_monomial, finsupp_prod_pow_eq_prod_univ]
end
end
end AbsoluteGrothendieck.SenOperatorOnFunctions.SenLeibnizRule
