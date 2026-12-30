import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.PsiIterateDivisibility

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace ThetaIterateSubring

open FrobeniusLevelData Polynomial NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan FrobeniusIterateAeval LocalizedSubring PsiOnPowers PsiIterateUnitTerm

variable {X : FrobeniusLevelData}

local notation "ψ" => PsiSemilinearData.psi X.Dt

variable {La : Finset X.A} {S : X.A}

def IteratesMemLocalizedSubring (hC : IsIntegralLiftChoice X La S) (x : X.A) : Prop := ∀ k, X.Dt.si^[k] x ∈ LocalizedAwaySubring hC

theorem sg_mul_of_sg_of_sg (hC : IsIntegralLiftChoice X La S) {x x' : X.A} (h : IteratesMemLocalizedSubring hC x) (h' : IteratesMemLocalizedSubring hC x') : IteratesMemLocalizedSubring hC (x * x') :=
  fun k => by rw [frobenius_iterate_map_mul]; exact (LocalizedAwaySubring hC).mul_mem (h k) (h' k)

theorem sg_one_of_ch (hC : IsIntegralLiftChoice X La S) : IteratesMemLocalizedSubring hC 1 := fun k => by
  rw [show X.Dt.si^[k] (1 : X.A) = 1 by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, map_one]]
  exact (LocalizedAwaySubring hC).one_mem

theorem sg_pow_of_sg (hC : IsIntegralLiftChoice X La S) {x : X.A} (h : IteratesMemLocalizedSubring hC x) (n : ℕ) : IteratesMemLocalizedSubring hC (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact sg_one_of_ch hC
  | succ n ih => rw [pow_succ]; exact sg_mul_of_sg_of_sg hC ih h

theorem sg_si_iterate_of_sg (hC : IsIntegralLiftChoice X La S) {x : X.A} (h : IteratesMemLocalizedSubring hC x) (n : ℕ) : IteratesMemLocalizedSubring hC (X.Dt.si^[n] x) :=
  fun k => by rw [← Function.iterate_add_apply]; exact h _

theorem sg_prod_of_forall_sg (hC : IsIntegralLiftChoice X La S) (f : Fin X.t → X.A) (hf : ∀ j, IteratesMemLocalizedSubring hC (f j)) :
    IteratesMemLocalizedSubring hC (∏ j, f j) :=
  Finset.prod_induction _ (IteratesMemLocalizedSubring hC) (fun _ _ => sg_mul_of_sg_of_sg hC) (sg_one_of_ch hC) (fun j _ => hf j)

theorem sg_H_of_ax (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) (j : Fin X.t) : IteratesMemLocalizedSubring hC (X.H j) := fun k => by
  have := frobenius_iterate_eq_pow_pow k (X.H j) (PAdicIdealPowers.si_pow_q_pow_pred_eq_pow_q hX (X.h j))
  rw [this]; exact (LocalizedAwaySubring hC).pow_mem (H_mem hC j) _

def InverseGeneratorPower (j : Fin X.t) : X.A := (((X.h j)⁻¹ : X.Aˣ) : X.A) ^ (X.q ^ (X.κ - 1))

theorem H_Hi (j : Fin X.t) : X.H j * InverseGeneratorPower j = 1 := by
  unfold FrobeniusLevelData.H InverseGeneratorPower; rw [← mul_pow, Units.mul_inv, one_pow]

theorem sg_Hi_of_ax (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) (j : Fin X.t) : IteratesMemLocalizedSubring hC (InverseGeneratorPower j) := fun k => by
  unfold InverseGeneratorPower
  rw [frobenius_iterate_eq_pow_pow k _ (PAdicIdealPowers.si_pow_q_pow_pred_eq_pow_q hX _)]
  exact (LocalizedAwaySubring hC).pow_mem (units_inv_pow_mem_localizedSpan hC j) _

theorem sg_prod_H_pow_and_sg_inverse (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) (x : Fin X.t → ℕ) :
    IteratesMemLocalizedSubring hC (∏ j, X.H j ^ x j) ∧ IteratesMemLocalizedSubring hC (∏ j, InverseGeneratorPower j ^ x j) ∧
      (∏ j, X.H j ^ x j) * (∏ j, InverseGeneratorPower j ^ x j) = 1 := by
  refine ⟨sg_prod_of_forall_sg hC _ (fun j => sg_pow_of_sg hC (sg_H_of_ax hX hC j) _),
    sg_prod_of_forall_sg hC _ (fun j => sg_pow_of_sg hC (sg_Hi_of_ax hX hC j) _), ?_⟩
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one (fun j _ => by rw [← mul_pow, H_Hi, one_pow])

theorem exists_inverse_theta_iterate_eq_psi_iterate_mul (hX : X.IsFrobeniusLevelData) (hC : IsIntegralLiftChoice X La S) (n0 : ℕ) (x0 : Fin X.t → ℕ) (i N : ℕ) :
    ∃ G Gi : X.A, IteratesMemLocalizedSubring hC G ∧ IteratesMemLocalizedSubring hC Gi ∧ G * Gi = 1 ∧
      ∀ z, (X.ThetaOperator₂ n0 x0 i)^[N] z = ψ^[n0 * N] (G * z) := by
  obtain ⟨h1, h2, h3⟩ := sg_prod_H_pow_and_sg_inverse hX hC (Function.update x0 X.ist i)
  induction N with
  | zero => exact ⟨1, 1, sg_one_of_ch hC, sg_one_of_ch hC, mul_one 1, fun z => by simp⟩
  | succ N ih =>
    obtain ⟨G, Gi, hG, hGi, hGG, hGz⟩ := ih
    refine ⟨X.Dt.si^[n0 * N] (∏ j, X.H j ^ (Function.update x0 X.ist i) j) * G,
      X.Dt.si^[n0 * N] (∏ j, InverseGeneratorPower j ^ (Function.update x0 X.ist i) j) * Gi,
      sg_mul_of_sg_of_sg hC (sg_si_iterate_of_sg hC h1 _) hG, sg_mul_of_sg_of_sg hC (sg_si_iterate_of_sg hC h2 _) hGi, ?_, fun z => ?_⟩
    · rw [mul_mul_mul_comm, ← frobenius_iterate_map_mul, h3, hGG, mul_one]
      induction (n0 * N) with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', ih, map_one]
    · rw [Function.iterate_succ_apply', hGz, Th_def, ← psi_iterate_frobenius_iterate_mul, ← Function.iterate_add_apply,
        show n0 + n0 * N = n0 * (N + 1) by ring, mul_assoc]

end ThetaIterateSubring
end Hzk
end G
end PadicSections
