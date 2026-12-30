import Gln.ArtinConjecture.GaloisFields.Statements.RankinSelberg.Basic
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.feJ
open ArtinGalois.InducedOftenGood

lemma cpow_ne (c : ℂ) (hc : c ≠ 0) (w : ℂ) : c ^ w ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hc)

lemma two_pi_ne : (2 * Real.pi : ℂ) ≠ 0 := by
  have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  exact mul_ne_zero two_ne_zero this

lemma not_negNat (s : ℂ) (h : 0 < s.re) : ∀ m : ℕ, s ≠ -m := by
  intro m hm; rw [hm] at h; simp at h; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]

lemma gammaProduct_cons (a : ℂ) (s : Multiset ℂ) (u : ℂ) : ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct (a ::ₘ s) u =
    (2 * (2 * Real.pi : ℂ) ^ (-(1 / 2 + u + a)) * Complex.Gamma (1 / 2 + u + a)) * ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct s u := by
  unfold ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct; rw [Multiset.map_cons, Multiset.prod_cons]

lemma gammaProduct_zero : ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct 0 = fun _ => 1 := by funext u; simp [ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct]

lemma differentiableAt_gammaProduct (μ : Multiset ℂ) (v : ℂ) (h : ∀ m ∈ μ, 0 < (1 / 2 + v + m).re) :
    DifferentiableAt ℂ (ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ) v := by
  induction μ using Multiset.induction_on with
  | empty => rw [gammaProduct_zero]; exact differentiableAt_const _
  | cons a s ih =>
    have hfun : ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct (a ::ₘ s) = fun u => (2 * (2 * Real.pi : ℂ) ^ (-(1 / 2 + u + a)) *
        Complex.Gamma (1 / 2 + u + a)) * ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct s u := funext (gammaProduct_cons a s)
    rw [hfun]
    have ha := h a (Multiset.mem_cons_self a s)
    refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.const_mul ?_ _) ?_) ?_
    · exact DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_pi_ne)
    · have hg := Complex.differentiableAt_Gamma _ (not_negNat _ ha)
      exact hg.comp v (by fun_prop)
    · exact ih (fun m hm => h m (Multiset.mem_cons_of_mem hm))

lemma gammaProduct_ne_zero (μ : Multiset ℂ) (v : ℂ) (h : ∀ m ∈ μ, 0 < (1 / 2 + v + m).re) : ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ v ≠ 0 := by
  induction μ using Multiset.induction_on with
  | empty => rw [gammaProduct_zero]; exact one_ne_zero
  | cons a s ih =>
    rw [gammaProduct_cons]
    have ha := h a (Multiset.mem_cons_self a s)
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (cpow_ne _ two_pi_ne _)) ?_) ?_
    · exact Complex.Gamma_ne_zero_of_re_pos ha
    · exact ih (fun m hm => h m (Multiset.mem_cons_of_mem hm))

lemma differentiable_inv_gammaProduct (μ : Multiset ℂ) : Differentiable ℂ fun u => (ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u)⁻¹ := by
  induction μ using Multiset.induction_on with
  | empty => rw [gammaProduct_zero]; simp
  | cons a s ih =>
    have hfun : (fun u => (ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct (a ::ₘ s) u)⁻¹) = fun u => (2⁻¹ * ((2 * Real.pi : ℂ) ^ (-(1 / 2 + u + a)))⁻¹ *
        (Complex.Gamma (1 / 2 + u + a))⁻¹) * (ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct s u)⁻¹ := by
      funext u; rw [gammaProduct_cons]; simp only [mul_inv]
    rw [hfun]
    intro u
    refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.const_mul ?_ _) ?_) (ih u)
    · exact (DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_pi_ne)).inv (cpow_ne _ two_pi_ne _)
    · exact (Complex.differentiable_one_div_Gamma _).comp u (by fun_prop)

end ArtinGaloisProofs.feJ

namespace ArtinGaloisProofs.feJ
open ArtinGalois.InducedOftenGood

lemma norm_mul_cpow_neg_lt_one {α : ℂ} {q : ℕ} (hq : 2 ≤ q) {ϑ : ℝ} (hα : ‖α‖ ≤ (q : ℝ) ^ (-ϑ)) (v : ℂ)
    (hv : 0 < ϑ + v.re) : ‖α * (q : ℂ) ^ (-v)‖ < 1 := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hc : (q : ℂ) = ((q : ℝ) : ℂ) := by simp
  rw [norm_mul, hc, Complex.norm_cpow_eq_rpow_re_of_pos hq0]
  calc ‖α‖ * (q : ℝ) ^ (-v).re ≤ (q : ℝ) ^ (-ϑ) * (q : ℝ) ^ (-v).re :=
        mul_le_mul_of_nonneg_right hα (Real.rpow_nonneg hq0.le _)
    _ = (q : ℝ) ^ (-(ϑ + v.re)) := by rw [← Real.rpow_add hq0]; simp; ring_nf
    _ < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith)

lemma fac_ne {α : ℂ} {q : ℕ} (hq : 2 ≤ q) {ϑ : ℝ} (hα : ‖α‖ ≤ (q : ℝ) ^ (-ϑ)) (v : ℂ)
    (hv : 0 < ϑ + v.re) : 1 - α * (q : ℂ) ^ (-v) ≠ 0 := by
  intro h
  have h1 : α * (q : ℂ) ^ (-v) = 1 := by linear_combination -h
  have := norm_mul_cpow_neg_lt_one hq hα v hv
  rw [h1, norm_one] at this; exact lt_irrefl _ this

lemma fac_diff (α : ℂ) (q : ℕ) (hq : 2 ≤ q) : Differentiable ℂ fun v : ℂ => 1 - α * (q : ℂ) ^ (-v) := by
  intro v
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (show q ≠ 0 by omega)
  exact (differentiableAt_const _).sub ((DifferentiableAt.const_cpow (by fun_prop) (Or.inl hq0)).const_mul _)

lemma Q_diff (Q : ℝ) (hQ : 0 < Q) (f : ℂ → ℂ) (v : ℂ) (hf : DifferentiableAt ℂ f v) :
    DifferentiableAt ℂ (fun u => (Q : ℂ) ^ f u) v :=
  DifferentiableAt.const_cpow hf (Or.inl (Complex.ofReal_ne_zero.2 hQ.ne'))

lemma lam_diffAt (Q : ℝ) (hQ : 0 < Q) (μ : Multiset ℂ) {J : ℕ} (α : Fin J → ℂ) (qq : Fin J → ℕ)
    (hq : ∀ i, 2 ≤ qq i) (ϑ : ℝ) (hα : ∀ i, ‖α i‖ ≤ (qq i : ℝ) ^ (-ϑ)) (G : ℂ → ℂ) (hG : Differentiable ℂ G)
    (v : ℂ) (hv : 0 < ϑ + v.re) (hm : ∀ m ∈ μ, 0 < (1 / 2 + v + m).re) :
    DifferentiableAt ℂ (Lam Q μ α qq G) v := by
  have hfun : Lam Q μ α qq G = fun u => (Q : ℂ) ^ u * ArtinGalois.TwistedNonvanishingTowers₂.ComplexGammaProduct μ u *
      (∏ i, (1 - α i * (qq i : ℂ) ^ (-u))⁻¹) * G u := by funext u; rfl
  rw [hfun]
  refine DifferentiableAt.mul (DifferentiableAt.mul (DifferentiableAt.mul (Q_diff Q hQ _ v (by fun_prop))
    (differentiableAt_gammaProduct μ v hm)) ?_) (hG v)
  refine DifferentiableAt.fun_finsetProd (fun i _ => ?_)
  exact (fac_diff (α i) (qq i) (hq i) v).inv (fac_ne (hq i) (hα i) v hv)

end ArtinGaloisProofs.feJ
