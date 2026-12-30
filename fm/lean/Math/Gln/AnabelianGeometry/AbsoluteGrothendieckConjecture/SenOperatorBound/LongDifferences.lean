import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.PrimitiveSeriesAlgebra.LinearForms
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.DerivativeStructure
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorBound.MagnusExpansion.Differences
namespace AbsoluteGrothendieck.SenOperatorTraceBound.LongDifferences
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra AbsoluteGrothendieck.SenOperatorTraceBound
noncomputable section
open AbsoluteGrothendieck.TruncatedMagnusSeries.Top AbsoluteGrothendieck.SenOperatorTraceBound.MagnusExpansion₂
variable {p : ℕ} [Fact p.Prime]

theorem dif_long {F A : Type} [Group F] [AddCommGroup A] (n : ℕ) (f : F → A)
    (h : ∀ l : List F, l.length = n + 1 → dif l f = 0) (m : ℕ) :
    ∀ l : List F, l.length = n + 1 + m → dif l f = 0 := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rintro (_ | ⟨v, _ | ⟨u, l⟩⟩) hl
    · simp at hl
    · simp at hl; omega
    · have e : dif (v :: u :: l) f = dif (v * u :: l) f - dif (v :: l) f - dif (u :: l) f := by
        simp only [dif]
        rw [← dif_fun_sub, ← dif_fun_sub]
        congr 1
        funext y
        rw [mul_assoc]; abel
      simp only [List.length_cons] at hl
      rw [e, ih _ (by simp; omega), ih _ (by simp; omega), ih _ (by simp; omega)]; simp

theorem isDiagonalisableIntEigen_of_quartic_eq_zero {I : Type} [Fintype I] (Θ : I → I → ℂ_[p])
    (h : ∀ y, infiniteMatrixMulVec p Θ (infiniteMatrixMulVec p Θ (infiniteMatrixMulVec p Θ (infiniteMatrixMulVec p Θ y))) -
      (6 : ℂ_[p]) • infiniteMatrixMulVec p Θ (infiniteMatrixMulVec p Θ (infiniteMatrixMulVec p Θ y)) +
      (11 : ℂ_[p]) • infiniteMatrixMulVec p Θ (infiniteMatrixMulVec p Θ y) - (6 : ℂ_[p]) • infiniteMatrixMulVec p Θ y = 0) :
    isDiagonalisableIntEigen p Θ := by
  apply isDiagonalisableIntEigen_of_span_eq_top
  rw [eq_top_iff]
  intro y _
  have hy := h y
  set y1 := infiniteMatrixMulVec p Θ y with e1
  set y2 := infiniteMatrixMulVec p Θ y1 with e2
  set y3 := infiniteMatrixMulVec p Θ y2 with e3
  have e4 : infiniteMatrixMulVec p Θ y3 = (6 : ℂ_[p]) • y3 - (11 : ℂ_[p]) • y2 + (6 : ℂ_[p]) • y1 := by
    rw [← sub_eq_zero, ← hy]; module
  have m : ∀ (a b c d : ℂ_[p]) (k : ℤ), 6 * d + c = k * d → b - 11 * d = k * c → a + 6 * d = k * b →
      k * a = 0 → a • y + b • y1 + c • y2 + d • y3 ∈
        Submodule.span ℂ_[p] {u | ∃ k : ℤ, infiniteMatrixMulVec p Θ u = (k : ℂ_[p]) • u} := by
    intro a b c d k h1 h2 h3 h4
    refine Submodule.subset_span ⟨k, ?_⟩
    simp only [app_add, app_smul, ← e1, ← e2, ← e3, e4, smul_add, smul_smul, ← h1, ← h2, ← h3, h4]
    module
  have := add_mem (add_mem (add_mem (m 1 (-11 / 6) 1 (-1 / 6) 0 (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)) (m 0 3 (-5 / 2) (1 / 2) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    (m 0 (-3 / 2) 2 (-1 / 2) 2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)))
    (m 0 (1 / 3) (-1 / 2) (1 / 6) 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  convert this using 1
  module

theorem descentToClosedGroup_holds₃ (p : ℕ) [Fact p.Prime] : FinalStep p := by
  classical
  intro hP H F _ _ _ _ _ _ ρ R b μ hB hμ Θ hΘ hQ
  have h1 := cocycle_const_one p (ρ := ρ) hB.2.1
  obtain ⟨Θ3, d3⟩ := AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_ex p H F ρ R b μ hB hμ 3 _ _ h1 h1
  have htr := AbsoluteGrothendieck.TruncatedMagnusSeries.MagnusLeibnizRule.leib_trunc p (AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedDerivation.der_span p) ρ b μ hμ (show 3 ≤ 4 by norm_num)
    _ _ Θ3 Θ d3 hΘ
  have hss : isDiagonalisableIntEigen p Θ3 := isDiagonalisableIntEigen_of_quartic_eq_zero Θ3 fun y => by
    have e : y = fun w : W0 R 3 => (fun s : W0 R 4 => wordExtendByZero₂ y s.1) ⟨w.1, w.2.trans (by norm_num)⟩ :=
      funext fun w => (wordExtendByZero_val y w).symm
    have t1 := htr fun s : W0 R 4 => wordExtendByZero₂ y s.1
    rw [← e] at t1
    rw [t1, htr, htr, htr]
    funext w
    have := hQ (fun s : W0 R 4 => wordExtendByZero₂ y s.1) ⟨w.1, w.2.trans (by norm_num)⟩ (by have := w.2; simp; omega)
    rw [PrimitiveSeriesAlgebra.QQ_eq_quartic_in_tt] at this
    simp only [St.st_tt] at this
    exact this
  obtain ⟨H1, B, o1, l1, a1, r1, D1⟩ := d3
  simp only [inv_one, one_mul, mul_one] at a1
  obtain ⟨H', o', l', m, c, k, hc, hsp⟩ := action_eigenvectors_of_operator_eigenvectors p (W0 R 3) H1 H1 B Θ3 hB.1 o1 le_rfl r1 D1 hss
  have hio : Continuous fun z : ℤ_[p] => padicIntToComplexPadic p z := (rankOneBaseCp p).ι_cont
  let co : (W0 R 3 → ℂ_[p]) → F → ℂ_[p] := fun d v => ∑ w, d w * padicIntToComplexPadic p (μ v w.1)
  have hwt : ∀ l, ∀ σ : H, (σ : padicInertiaSubgroup p) ∈ H' → ∀ v, co (c l) (ρ σ v) =
      cyclotomicCharPow p σ (k l) * ((σ : padicInertiaSubgroup p) • co (c l) v) := by
    intro l σ hσ v
    have hs : (σ : padicInertiaSubgroup p) • co (c l) v = ∑ w, ((σ : padicInertiaSubgroup p) • c l w) * padicIntToComplexPadic p (μ v w.1) := by
      show MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ (∑ w, c l w * padicIntToComplexPadic p (μ v w.1)) = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      rw [map_mul]
      exact congrArg _ (AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂.inertia_smul_padicIntToComplexPadic p σ _)
    rw [hs]
    simp only [co, a1 σ (l' hσ) v, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_assoc, ← hc l σ hσ w, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [mul_assoc]; rfl
  refine ⟨H', o', l'.trans l1, ?_⟩
  rintro f ⟨fc, f1, f4⟩
  have hf := (hP.2 F R b μ hB.2.2.1 hB.2.2.2.1 hμ).2 ℂ_[p] (rankOneBaseCp p).ι hio 3 f fc fun w hw =>
    dif_long 3 f f4 (w.length - 4) _ (by simp [bw]; omega)
  obtain ⟨t, ht⟩ := hsp fun w => dif (bw b w.1) f
  have e : ∀ v, f v = ∑ l, t l * co (c l) v := fun v => by
    rw [hf v]
    simp only [co, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [congrFun ht w, Finset.sum_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by simp only [Pi.smul_apply, smul_eq_mul]; ring
  have e' : f = ∑ l, t l • fun v => co (c l) v - co (c l) 1 := by
    funext v
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib, ← e, f1,
      sub_zero]
  rw [e']
  refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨⟨?_, sub_self _, fun L hL => ?_⟩, k l, fun σ hσ y => ?_⟩)
  · exact (continuous_finsetSum _ fun w _ => continuous_const.mul (hio.comp (hμ.1 w.1))).sub
      continuous_const
  · have z : ∀ w : W0 R 3, dif L (fun v => padicIntToComplexPadic p (μ v w.1)) = 0 := fun w => by
      have h0 := (hP.1 F R b μ hμ).1 L w.1 1 (by have := w.2; omega)
      simp only [mul_one] at h0
      have := dif_fun_map (rankOneBaseCp p).ι.toAddMonoidHom L fun v => μ v w.1
      rw [h0, map_zero] at this
      exact this
    have z' : dif L (fun _ : F => co (c l) 1) = 0 := by
      rcases L with _ | ⟨v, L⟩
      · simp at hL
      · simp only [dif, sub_self]
        exact dif_fun_zero L
    rw [dif_fun_sub, z']
    simp only [co, dif_fun_sum, dif_const_mul, z, mul_zero, Finset.sum_const_zero, sub_zero]
  · have h0 := hwt l σ hσ 1
    rw [map_one] at h0
    have hs : (σ : padicInertiaSubgroup p) • (co (c l) y - co (c l) 1) =
        (σ : padicInertiaSubgroup p) • co (c l) y - (σ : padicInertiaSubgroup p) • co (c l) 1 :=
      map_sub (MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ) _ _
    beta_reduce
    rw [hwt l σ hσ y, hs, mul_sub, ← h0]

end
end AbsoluteGrothendieck.SenOperatorTraceBound.LongDifferences
