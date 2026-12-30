import Gln.AnabelianGeometry.ProPReciprocityLaw.Comparison.Model.System

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Comparison.ThetaSystem
open MvPowerSeries Model

variable {κ Q : Type} {g : ℕ} [CommRing Q] [Fintype κ] (S : ThetaSystem Q κ g) (R : Subring Q)

def IsQuadratic (f : MvPowerSeries (Fin g) Q) : Prop :=
  ∃ c : κ × κ → Q, (∀ s, c s ∈ R) ∧ f = ∑ s, C (c s) * (S.theta s.1 * S.theta s.2)

structure IsOver : Prop extends S.IsNormalised where
  half : ∃ c ∈ R, c * 2 = 1
  weight_mem : ∀ j i, S.weight j i ∈ R
  quadrics : ∃ E : Quadrics R κ g, (∀ i, constantCoeff (S.theta i) = E.origin i) ∧
    E.Solves (C.comp R.subtype) S.parameter S.ratio
  addition : ∀ i j, ∃ c, (∀ s, c s ∈ R) ∧ S.AdditionFormula i j c
  wronskian : ∀ k i j,
    S.IsQuadratic R (pderiv k (S.theta i) * S.theta j - S.theta i * pderiv k (S.theta j))
  hessian : ∀ k k' i, S.IsQuadratic R
    (S.theta i * pderiv k (pderiv k' (S.theta i)) - pderiv k (S.theta i) * pderiv k' (S.theta i))

structure HasLaw [Algebra ℚ Q] (R : Subring Q) (F : ThetaLaw Q g) (U : κ → MvPowerSeries (Fin g) Q) :
    Prop where
  constantCoeff_form : constantCoeff (S.form none) = 1
  form_mul_inv : S.form none * S.inv = 1
  isTangent : IsTangent S.parameter
  isOver : F.IsOver R
  hasCoeffsIn : ∀ i, HasCoeffsIn R (U i)
  subst_ratio : ∀ i, subst S.parameter (U i) = S.ratio i
  subst_log : ∀ a, subst S.parameter (F.log a) = X a
  subst_zeta : ∀ a, subst S.parameter (F.zeta a) = S.zeta a
  subst_parameter : ∀ a, subst F.log (S.parameter a) = X a
  pderiv_ratio : ∀ i k, pderiv k (S.ratio i) ∈ polynomials R S.ratio
  pderiv_zeta : ∀ j k, pderiv k (S.zeta j) ∈ polynomials R S.ratio
  pderiv_coordinate : ∀ i a, pderiv a (U i) ∈ regular R U
  pderiv_quasiLog : ∀ i a, pderiv a (F.quasiLog i) ∈ regular R U

namespace IsOver
variable {S R} (H : S.IsOver R) {f : MvPowerSeries (Fin g) Q}
include H

theorem theta_eq (i) : S.theta i = S.ratio i * S.form none := (H.mul_inv_mul _).symm

theorem pderiv_form (k) : pderiv k (S.form none) = S.zeta k * S.form none := (H.mul_inv_mul _).symm

theorem mem_of_isQuadratic {q} (hq : S.IsQuadratic R q) (e : q = f * S.form none ^ 2) :
    f ∈ polynomials R S.ratio := by
  obtain ⟨c, hc, rfl⟩ := hq
  rw [show f = f * S.form none ^ 2 * S.inv ^ 2 by
    rw [mul_assoc, ← mul_pow, H.form_mul_inv, one_pow, mul_one], ← e, Finset.sum_mul]
  refine sum_mem fun s _ => ?_
  rw [mul_assoc, sq, mul_mul_mul_comm]
  exact mul_mem (C_mem_polynomials (hc s))
    (mul_mem (self_mem_polynomials s.1) (self_mem_polynomials s.2))

theorem pderiv_ratio (i k) : pderiv k (S.ratio i) ∈ polynomials R S.ratio := by
  have w (j) : pderiv k (S.ratio i) * S.ratio j - S.ratio i * pderiv k (S.ratio j) ∈
      polynomials R S.ratio := H.mem_of_isQuadratic (H.wronskian k i j) (by
    simp only [H.theta_eq, pderiv_mul_eq]; ring)
  have e : ∑ j, C (S.weight none j) * pderiv k (S.ratio j) = 0 := by
    simpa using congrArg (pderiv k) H.sum_none
  have := sum_mem (t := .univ) fun j _ => mul_mem (C_mem_polynomials (H.weight_mem none j)) (w j)
  simpa only [mul_sub, mul_left_comm (C _), Finset.sum_sub_distrib, ← Finset.mul_sum, e, H.sum_none,
    mul_one, mul_zero, sub_zero] using this

theorem pderiv_mem (hf : f ∈ polynomials R S.ratio) (k) : pderiv k f ∈ polynomials R S.ratio :=
  pderiv_mem_of_mem_polynomials le_rfl (H.pderiv_ratio · k) hf

theorem pderiv_zeta (j k) : pderiv k (S.zeta j) ∈ polynomials R S.ratio := by
  refine mem_of_sq_mul_mem (fun i => C_mem_polynomials (H.weight_mem none i)) self_mem_polynomials
    H.sum_none fun i => ?_
  refine (add_mem_cancel_right (sub_mem
    (mul_mem (self_mem_polynomials i) (H.pderiv_mem (H.pderiv_ratio i j) k))
    (mul_mem (H.pderiv_ratio i k) (H.pderiv_ratio i j)))).1 (H.mem_of_isQuadratic (H.hessian k j i) ?_)
  simp only [H.theta_eq, pderiv_mul_eq, map_add, H.pderiv_form]
  ring

theorem parameter_mem (a) : S.parameter a ∈ polynomials R S.ratio := by
  rw [parameter, ← sum_ratio]
  exact sum_mem fun i _ => mul_mem (C_mem_polynomials (H.weight_mem _ i)) (self_mem_polynomials i)

theorem hasCoeffsIn_coordinate (i) : HasCoeffsIn R (H.coordinate i) := by
  obtain ⟨E, h0, hE⟩ := H.quadrics
  have : E.Solves (C.comp R.subtype) X H.coordinate := fun i => by
    simpa [algHom_C, IsTangent.expand_self, IsNormalised.coordinate] using
      congrArg H.isTangent.expand (hE i)
  exact this.hasCoeffsIn (fun i => by
    simp [IsNormalised.coordinate, IsTangent.constantCoeff_expand, ratio, h0]) (·.2) hasCoeffsIn_X i

theorem expand_mem (hf : f ∈ polynomials R S.ratio) : H.isTangent.expand f ∈ regular R H.coordinate :=
  polynomials_le_regular (algHom_mem_polynomials _ self_mem_polynomials hf)

theorem pderiv_expand_mem (hf : ∀ k, pderiv k f ∈ polynomials R S.ratio) (a) :
    pderiv a (H.isTangent.expand f) ∈ regular R H.coordinate :=
  mem_regular_of_linear (v := fun a => pderiv a (H.isTangent.expand f))
    (fun a k => H.expand_mem (H.pderiv_mem (H.parameter_mem a) k))
    (fun a k => by rw [IsTangent.constantCoeff_expand, constantCoeff_pderiv, H.isTangent.coeff_eq])
    (fun k => H.isTangent.expand_pderiv f k ▸ H.expand_mem (hf k)) a

theorem hasCoeffsIn_expandPair {F} (hF : F ∈ regular R (pair S.ratio)) :
    HasCoeffsIn R (H.isTangent.expandPair F) := by
  have := subst_mem_regular H.isTangent.constantCoeff_pair_inverse hF
  simp only [← IsTangent.expandPair_apply] at this
  refine hasCoeffsIn_of_mem_regular (fun i => ?_) this
  cases i <;> simp only [pair, Sum.elim_inl, Sum.elim_inr, IsTangent.expandPair_left,
    IsTangent.expandPair_right, left_eq_along, right_eq_along] <;>
    exact hasCoeffsIn_along _ _ (H.hasCoeffsIn_coordinate _)

theorem addition_mem (j j') : along 1 1 (S.form j * S.inv) * along 1 (-1) (S.form j' * S.inv) *
    S.parallelogram ∈ regular R (pair S.ratio) := by
  rw [← sum_ratio, ← sum_ratio, map_sum, map_sum, Finset.sum_mul_sum]
  simp only [Finset.sum_mul, map_mul, algHom_C]
  refine polynomials_le_regular (sum_mem fun i _ => sum_mem fun i' _ => ?_)
  obtain ⟨c, hc, e⟩ := H.addition i i'
  rw [mul_mul_mul_comm, mul_assoc, H.addition_ratio e, ← map_mul]
  have m := self_mem_polynomials (R := R) (U := pair S.ratio)
  exact mul_mem (C_mem_polynomials (mul_mem (H.weight_mem _ _) (H.weight_mem _ _)))
    (sum_mem fun s _ => mul_mem (C_mem_polynomials (hc s))
      (mul_mem (mul_mem (m (.inl _)) (m (.inl _))) (mul_mem (m (.inr _)) (m (.inr _)))))

theorem parallelogram_mem : S.parallelogram ∈ regular R (pair S.ratio) := by
  simpa only [H.form_mul_inv, map_one, one_mul] using H.addition_mem none none

theorem mem_of_mul_parallelogram {F} (hF : F * S.parallelogram ∈ regular R (pair S.ratio)) :
    F ∈ regular R (pair S.ratio) :=
  mem_regular_of_mul hF H.parallelogram_mem H.constantCoeff_parallelogram

theorem pderiv_pair_mem (k i) : pderiv k (pair S.ratio i) ∈ regular R (pair S.ratio) := by
  have m := self_mem_polynomials (R := R) (U := pair S.ratio)
  have l (i k) := algHom_mem_polynomials (along 1 0) (fun i => m (.inl i)) (H.pderiv_ratio i k)
  have r (i k) := algHom_mem_polynomials (along 0 1) (fun i => m (.inr i)) (H.pderiv_ratio i k)
  refine polynomials_le_regular ?_
  generalize polynomials R (pair S.ratio) = A at l r
  cases i <;> cases k <;> simp [pair, pderiv_inl_along, pderiv_inr_along, l, r]

variable [Algebra ℚ Q]

theorem coboundary_zeta_mem (k) : along 1 1 (S.zeta k) - along 1 0 (S.zeta k) - along 0 1 (S.zeta k) ∈
    regular R (pair S.ratio) := by
  have m (k) : pderiv k (logSeries S.parallelogram) ∈ regular R (pair S.ratio) :=
    H.mem_of_mul_parallelogram (by
      rw [pderiv_logSeries H.constantCoeff_parallelogram]
      exact pderiv_mem_regular (H.pderiv_pair_mem k) H.parallelogram_mem)
  obtain ⟨c, hc, e⟩ := H.half
  have l := congrArg (pderiv (.inl k)) H.log_parallelogram
  have r := congrArg (pderiv (.inr k)) H.log_parallelogram
  have e := congrArg (C (σ := Fin g ⊕ Fin g)) e
  simp only [two_mul, map_add, pderiv_inl_along, pderiv_inr_along, H.pderiv_log_form] at l r
  push_cast at l r
  rw [map_mul, map_ofNat, map_one] at e
  convert mul_mem (polynomials_le_regular (C_mem_polynomials hc)) (add_mem (m (.inl k)) (m (.inr k)))
    using 1
  linear_combination C c * (l + r) -
    (along 1 1 (S.zeta k) - along 1 0 (S.zeta k) - along 0 1 (S.zeta k)) * e

theorem pderiv_quasiLog : ∀ i a, pderiv a (H.law.quasiLog i) ∈ regular R H.coordinate :=
  H.forall_quasiLog (P := fun f => ∀ a, pderiv a f ∈ regular R H.coordinate)
    (fun j => H.pderiv_expand_mem fun k => by obtain rfl | h := eq_or_ne j k <;> simp [*])
    fun j => H.pderiv_expand_mem (H.pderiv_zeta j)

theorem isOver_law : H.law.IsOver R where
  constantCoeff_add := H.isTangent.constantCoeff_operation _ _
  constantCoeff_sub := H.isTangent.constantCoeff_operation _ _
  constantCoeff_quasiLog := H.forall_quasiLog (P := (constantCoeff · = 0))
    (by simp [IsTangent.constantCoeff_expand]) (by simp [IsTangent.constantCoeff_expand, zeta, H.deriv])
  constantCoeff_logTheta :=
    (H.isTangent.constantCoeff_expand _).trans (constantCoeff_logSeries H.constantCoeff_form)
  constantCoeff_parallelogram :=
    (H.isTangent.constantCoeff_expandPair _).trans H.constantCoeff_parallelogram
  coeff_log := H.isTangent.isTangent_inverse.coeff_eq
  log_add i := by simp [IsNormalised.law, IsTangent.subst_operation_inverse]
  log_sub i := by simp [IsNormalised.law, IsTangent.subst_operation_inverse, sub_eq_add_neg]
  pderiv_logTheta j := by simp only [IsNormalised.law, IsTangent.pderiv_expand, H.pderiv_log_form]
  logTheta_add := by
    have e : H.isTangent.expandPair (logSeries S.parallelogram) =
        (PowerSeries.log Q).subst (H.isTangent.expandPair S.parallelogram - 1) := by
      simp only [IsTangent.expandPair_apply]
      exact subst_logSeries H.isTangent.hasSubst_pair_inverse H.constantCoeff_parallelogram
    simpa only [IsNormalised.law, IsTangent.subst_operation, two_mul, map_add, e,
      IsTangent.expandPair_left, IsTangent.expandPair_right] using
      congrArg H.isTangent.expandPair H.log_parallelogram
  add_mem a := H.hasCoeffsIn_expandPair <| H.mem_of_mul_parallelogram <| by
    simpa only [H.form_mul_inv, map_one, mul_one, parameter] using H.addition_mem (some a) none
  sub_mem a := H.hasCoeffsIn_expandPair <| H.mem_of_mul_parallelogram <| by
    simpa only [H.form_mul_inv, map_one, one_mul, parameter] using H.addition_mem none (some a)
  parallelogram_mem := H.hasCoeffsIn_expandPair H.parallelogram_mem
  pderiv_mem i a := hasCoeffsIn_of_mem_regular H.hasCoeffsIn_coordinate (H.pderiv_quasiLog i a)
  coboundary_mem := by
    refine H.forall_quasiLog (P := fun f => HasCoeffsIn R (H.law.coboundary f)) ?_ ?_ <;> intro k <;>
      rw [H.coboundary_expand] <;> apply H.hasCoeffsIn_expandPair
    · simp [along_X, line]
    · exact H.coboundary_zeta_mem k

theorem hasLaw : S.HasLaw R H.law H.coordinate where
  constantCoeff_form := H.constantCoeff_form
  form_mul_inv := H.form_mul_inv
  isTangent := H.isTangent
  isOver := H.isOver_law
  hasCoeffsIn := H.hasCoeffsIn_coordinate
  subst_ratio _ := H.isTangent.subst_expand _
  subst_log := H.isTangent.subst_inverse
  subst_zeta _ := H.isTangent.subst_expand _
  subst_parameter a := (H.isTangent.expand_apply _).symm.trans (H.isTangent.expand_self a)
  pderiv_ratio := H.pderiv_ratio
  pderiv_zeta := H.pderiv_zeta
  pderiv_coordinate i := H.pderiv_expand_mem (H.pderiv_ratio i)
  pderiv_quasiLog := H.pderiv_quasiLog

end IsOver
end MainClauses.AnabelianReciprocity.ProP.Comparison.ThetaSystem
