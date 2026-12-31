import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.PermutedWordUnipotence
import Gln.AnabelianGeometry.Foundations.GroupTheory.Words.ProductSplitting

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace PsiIterateTorsion

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule FrobeniusIterateAeval LocalizedSubring ThetaIterateSubring
  ThetaUnipotentCondition PsiOnPowers PsiIterateUnitTerm PsiLocalizedSubring

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

theorem psi_iterate_sub (M : ℕ) (a b : X.A) : ψ^[M] (a - b) = ψ^[M] a - ψ^[M] b := by
  have h := psi_iterate_add M (a - b) b
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem psi_iterate_comm (M n : ℕ) (a : X.A) : ψ^[n] (ψ^[M] a) = ψ^[M] (ψ^[n] a) := by
  rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm]

def FrobeniusEqPow (x : X.A) : Prop := X.Dt.si x = x ^ X.q

theorem fq_mul_of_fq_of_fq {x x' : X.A} (h : FrobeniusEqPow x) (h' : FrobeniusEqPow x') : FrobeniusEqPow (x * x') := by
  unfold FrobeniusEqPow at *; rw [map_mul, h, h', mul_pow]

theorem fq_pow_of_fq {x : X.A} (h : FrobeniusEqPow x) (n : ℕ) : FrobeniusEqPow (x ^ n) := by
  unfold FrobeniusEqPow at *; rw [map_pow, h, ← pow_mul, ← pow_mul, mul_comm]

theorem fq_prod_of_forall_fq (f : Fin X.t → X.A) (hf : ∀ j, FrobeniusEqPow (f j)) : FrobeniusEqPow (∏ j, f j) :=
  Finset.prod_induction _ FrobeniusEqPow (fun _ _ => fq_mul_of_fq_of_fq) (by unfold FrobeniusEqPow; rw [map_one, one_pow])
    (fun j _ => hf j)

theorem fq_H_of_ax (hX : X.IsFrobeniusLevelData) (j : Fin X.t) : FrobeniusEqPow (X.H j) := PAdicIdealPowers.si_pow_q_pow_pred_eq_pow_q hX _
theorem fq_Hi_of_ax (hX : X.IsFrobeniusLevelData) (j : Fin X.t) : FrobeniusEqPow (InverseGeneratorPower j) := PAdicIdealPowers.si_pow_q_pow_pred_eq_pow_q hX _

variable {La : Finset X.A} {S : X.A}

theorem a5 (hG1 : G1P) (hX : X.IsFrobeniusLevelData) {n0 : ℕ} {x0 : Fin X.t → ℕ} (hG : X.Good n0 x0)
    (hC : IsIntegralLiftChoice X La S) (D : Polynomial X.Wk) (hD : X.NzP D) {et : X.A} (het : et ∈ X.LevelThetaFixedPoints n0 x0)
    (u u' : List (Fin X.t → ℕ)) (hp : u.Perm u') :
    PsiSemilinearData.PsiWordAction X.Dt X.H u et - PsiSemilinearData.PsiWordAction X.Dt X.H u' et ∈ TT hX n0 x0 D hC := by
  obtain ⟨m0, hm0⟩ := a7a hX hG hC D hD
  obtain ⟨m', hm'⟩ := a4 hX hC u.length m0
  obtain ⟨c, hc⟩ := D0_mem hC hX et
  obtain ⟨b, r, π, hr, hπ, hπp, he⟩ := hG1 X hX n0 x0 hG La S hC u u' hp
  obtain ⟨hS1, -, -⟩ := sg_prod_H_pow_and_sg_inverse hX hC (PsiSemilinearData.xw X.q u)
  obtain ⟨hS1', hS2', hHH'⟩ := sg_prod_H_pow_and_sg_inverse hX hC (PsiSemilinearData.xw X.q u')
  set Hx := ∏ j, X.H j ^ PsiSemilinearData.xw X.q u j with hHx
  set Hx' := ∏ j, X.H j ^ PsiSemilinearData.xw X.q u' j with hHx'
  set Hxi' := ∏ j, InverseGeneratorPower j ^ PsiSemilinearData.xw X.q u' j with hHxi'
  have hρ : Hx * Hxi' ∈ LocalizedAwaySubring hC := (LocalizedAwaySubring hC).mul_mem (hS1 0) (hS2' 0)
  obtain ⟨N0, hN0⟩ := uni hX hC (Hx * Hxi') hρ b r π hr hπ hπp he (m' + c)
  obtain ⟨f, hf1, hq⟩ := PAdicIdealPowers.q_eq hX
  have hn0 := PsiIterateDenominator.n0_pos hX hG
  set M := N0 with hM
  obtain ⟨r1, hr1, e1⟩ := hN0 (f * (n0 * M))
    (le_trans (Nat.le_mul_of_pos_left M hn0) (Nat.le_mul_of_pos_left _ hf1))
  obtain ⟨G, Gi, hGs, -, -, hGz⟩ := exists_inverse_theta_iterate_eq_psi_iterate_mul hX hC n0 x0 (x0 X.ist) M
  obtain ⟨G0, Gi0, -, hGi0s, hGG0, hG0z⟩ := exists_inverse_theta_iterate_eq_psi_iterate_mul hX hC n0 x0 0 M
  have hfix : (X.ThetaOperator₂ n0 x0 (x0 X.ist))^[M] et = et := Function.iterate_fixed het M
  rw [hGz] at hfix
  have hFx : FrobeniusEqPow Hx := fq_prod_of_forall_fq _ (fun j => fq_pow_of_fq (fq_H_of_ax hX j) _)
  have hFx' : FrobeniusEqPow Hx' := fq_prod_of_forall_fq _ (fun j => fq_pow_of_fq (fq_H_of_ax hX j) _)
  have hFρ : FrobeniusEqPow (Hx * Hxi') := fq_mul_of_fq_of_fq hFx (fq_prod_of_forall_fq _ (fun j => fq_pow_of_fq (fq_Hi_of_ax hX j) _))
  have hw := WordProductSplitting.word_holds X.A X.q X.Dt X.t X.H (fun j => fq_H_of_ax hX j)
  rw [hw, hw, ← hp.length_eq, ← hHx, ← hHx']
  rw [← hfix, ← psi_iterate_frobenius_iterate_mul, ← psi_iterate_frobenius_iterate_mul, ← psi_iterate_sub, ← psi_iterate_sub, frobenius_iterate_eq_pow_pow _ _ hFx,
    frobenius_iterate_eq_pow_pow _ _ hFx']
  have hsplit : Hx ^ (X.q ^ (n0 * M)) * (G * et) - Hx' ^ (X.q ^ (n0 * M)) * (G * et) =
      X.EvalAtCoordinate X.D0 ^ m' * (Hx' ^ (X.q ^ (n0 * M)) * r1 * G * (X.EvalAtCoordinate X.D0 ^ c * et)) := by
    have h1 : Hx = Hx' * (Hx * Hxi') := by rw [mul_left_comm, hHH', mul_one]
    have h2 : (Hx * Hxi') ^ (X.q ^ (n0 * M)) - 1 = X.EvalAtCoordinate X.D0 ^ (m' + c) * r1 := by
      rw [hq, ← pow_mul]; exact e1
    calc Hx ^ (X.q ^ (n0 * M)) * (G * et) - Hx' ^ (X.q ^ (n0 * M)) * (G * et)
        = Hx' ^ (X.q ^ (n0 * M)) * ((Hx * Hxi') ^ (X.q ^ (n0 * M)) - 1) * (G * et) := by
          conv_lhs => rw [h1]
          ring
      _ = _ := by rw [h2]; ring
  have hin : Hx' ^ (X.q ^ (n0 * M)) * r1 * G * (X.EvalAtCoordinate X.D0 ^ c * et) ∈ LocalizedAwaySubring hC :=
    (LocalizedAwaySubring hC).mul_mem ((LocalizedAwaySubring hC).mul_mem ((LocalizedAwaySubring hC).mul_mem ((LocalizedAwaySubring hC).pow_mem (hS1' 0) _) hr1) (hGs 0)) hc
  obtain ⟨r', hr', e2⟩ := hm' _ hin
  rw [hsplit, psi_iterate_comm, e2]
  have e3 : ψ^[n0 * M] (X.EvalAtCoordinate X.D0 ^ m0 * r') =
      (X.ThetaOperator₂ n0 x0 0)^[M] (X.EvalAtCoordinate X.D0 ^ m0 * (Gi0 * r')) := by
    rw [hG0z]; congr 1; linear_combination (-(X.EvalAtCoordinate X.D0 ^ m0 * r')) * hGG0
  rw [e3]
  have hTN : ∀ N, ∀ z ∈ TT hX n0 x0 D hC, (X.ThetaOperator₂ n0 x0 0)^[N] z ∈ TT hX n0 x0 D hC := by
    intro N; induction N with
    | zero => intro z hz; exact hz
    | succ N ih => intro z hz; rw [Function.iterate_succ_apply']; exact theta_zero_mem_torsion hX n0 x0 D hC (ih z hz)
  exact hTN M _ (hm0 _ ((LocalizedAwaySubring hC).mul_mem (hGi0s 0) hr'))

theorem tor_of (hG1 : G1P) : TorOf := by
  intro X hX n0 x0 hG La S hC D hD et het
  have hspan : Submodule.span X.Wk {z | ∃ et ∈ X.LevelThetaFixedPoints n0 x0, ∃ u u' : List (Fin X.t → ℕ),
      (∀ d ∈ u, ∀ j, d j < X.q) ∧ u.Perm u' ∧
      z = PsiSemilinearData.PsiWordAction X.Dt X.H u et - PsiSemilinearData.PsiWordAction X.Dt X.H u' et} ≤ TT hX n0 x0 D hC := by
    rw [Submodule.span_le]
    rintro z ⟨et', het', u, u', -, hp, rfl⟩
    exact a5 hG1 hX hG hC D hD het' u u' hp
  exact hspan het.2

end PsiIterateTorsion
end Hzk
end G
end PadicSections
