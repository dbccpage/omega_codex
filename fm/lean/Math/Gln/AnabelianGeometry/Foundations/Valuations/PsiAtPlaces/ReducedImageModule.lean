import Gln.AnabelianGeometry.Foundations.Valuations.PsiAtPlaces.PlaceOfMaximalIdeal
import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.Nilpotence

noncomputable section

namespace PadicSections
namespace G
namespace Hzk

open FrobeniusLevelData NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear FrobeniusIteratesInSpan ThetaStableTorsionSubmodule WithZero

variable {X : FrobeniusLevelData}

def ReducedThetaImage (X : FrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) (La : Finset X.A) :
    Set X.K := {z | ∃ o ∈ ThetaIterateSpan X n0 x0 D La, z = X.red (X.ThetaOperator₂ n0 x0 0 o)}

theorem red_frobeniusLift_iterate (hX : X.IsFrobeniusLevelData) (n : ℕ) (a : X.A) :
    X.red (X.Dt.si^[n] a) = X.red a ^ (X.q ^ n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply', red_frobeniusLift hX, ih, ← pow_mul, pow_succ]

theorem reduction_theta_iterate_eq_residueTheta_iterate (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (i N : ℕ) (a : X.A) :
    X.red ((X.ThetaOperator₂ n0 x0 i)^[N] a) = (ResidueTheta hX n0 x0 i)^[N] (X.red a) := by
  induction N generalizing a with
  | zero => rfl
  | succ N ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, reduction_theta_eq_residueTheta]

section
variable (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) {La : Finset X.A}
  {S : X.A} (hC : IsIntegralLiftChoice X La S)
include hX

theorem zero_mem_reducedThetaImage : (0 : X.K) ∈ ReducedThetaImage X n0 x0 D La :=
  ⟨0, zero_mem _, by rw [show X.ThetaOperator₂ n0 x0 0 0 = 0 from (ThL hX n0 x0 0).map_zero, map_zero]⟩

theorem add_mem_reducedThetaImage {z z' : X.K} (hz : z ∈ ReducedThetaImage X n0 x0 D La)
    (hz' : z' ∈ ReducedThetaImage X n0 x0 D La) : z + z' ∈ ReducedThetaImage X n0 x0 D La := by
  obtain ⟨o, ho, rfl⟩ := hz
  obtain ⟨o', ho', rfl⟩ := hz'
  exact ⟨o + o', add_mem ho ho', by rw [Th_add, map_add]⟩

include hC

theorem exists_red_eq_of_mem_integralClosureAdjoin {r : X.K} (hr : r ∈ IntegralClosureAdjoin₂ X) : ∃ r' ∈ R0 X La, X.red r' = r := by
  have : r ∈ X.red '' (R0 X La : Set X.A) := by rw [hC.2.2.2.1]; exact hr
  obtain ⟨r', hr', e⟩ := this
  exact ⟨r', hr', e⟩

theorem reduction_mem_integralClosureAdjoin {r' : X.A} (hr' : r' ∈ R0 X La) : X.red r' ∈ IntegralClosureAdjoin₂ X := by
  have : X.red r' ∈ X.red '' (R0 X La : Set X.A) := ⟨r', hr', rfl⟩
  rw [hC.2.2.2.1] at this; exact this

theorem pow_pow_mul_mem_theta_image {b : X.A} (hb : b ∈ R0 X La) (e : ℕ) {o : X.A}
    (ho : o ∈ ThetaIterateSpan X n0 x0 D La) : (b ^ (X.q ^ (X.κ - 1))) ^ e * o ∈ ThetaIterateSpan X n0 x0 D La := by
  induction e with
  | zero => simpa using ho
  | succ e ih =>
    rw [pow_succ', mul_assoc]
    refine mul_mem_theta_image_of_frobenius_stable hX n0 x0 D hC (fun m => ?_) ih
    rw [frobenius_iterate_eq_pow_pow m _ (PAdicIdealPowers.si_pow_q_pow_pred_eq_pow_q hX b)]
    exact pow_mem' hC (pow_mem' hC hb _) _

theorem mul_mem_reducedThetaImage (hG : X.Good n0 x0) {r z : X.K} (hr : r ∈ IntegralClosureAdjoin₂ X)
    (hz : z ∈ ReducedThetaImage X n0 x0 D La) : r * z ∈ ReducedThetaImage X n0 x0 D La := by
  obtain ⟨r', hr', rfl⟩ := exists_red_eq_of_mem_integralClosureAdjoin hX hC hr
  obtain ⟨o, ho, rfl⟩ := hz
  obtain ⟨e, he⟩ : X.q ^ (X.κ - 1) ∣ X.q ^ n0 :=
    dvd_trans (pow_dvd_pow _ (Nat.sub_le _ _)) (dvd_trans (Dvd.intro_left _ rfl) hG.2.1)
  refine ⟨(r' ^ (X.q ^ (X.κ - 1))) ^ e * o, pow_pow_mul_mem_theta_image hX n0 x0 D hC hr' e ho, ?_⟩
  rw [← map_mul, ← theta_frobenius_iterate_mul n0 x0 0 o r', reduction_theta_eq_residueTheta hX, reduction_theta_eq_residueTheta hX, map_mul, map_mul,
    red_frobeniusLift_iterate hX, map_pow, map_pow, ← pow_mul, he]

theorem residueTheta_mem_reducedThetaImage {z : X.K} (hz : z ∈ ReducedThetaImage X n0 x0 D La) :
    ResidueTheta hX n0 x0 (x0 X.ist) z ∈ ReducedThetaImage X n0 x0 D La := by
  obtain ⟨o, ho, rfl⟩ := hz
  refine ⟨X.H X.ist ^ (x0 X.ist) * X.ThetaOperator₂ n0 x0 0 o, ?_, ?_⟩
  · rw [H_index_eq_y_pow_mul hX, ← pow_mul]
    exact y_pow_mul_mem_Om hX n0 x0 D hC _ (Th_zero_mem_Om hX n0 x0 D La ho)
  · rw [← reduction_theta_eq_residueTheta hX, Th_i]

theorem exists_pow_mul_mem_reducedThetaImage (hG : X.Good n0 x0) {a : X.A} (ha : a ∈ TT hX n0 x0 D hC) :
    ∃ j : ℕ, X.red S ^ j * X.red (X.ThetaOperator₂ n0 x0 (x0 X.ist) a) ∈ ReducedThetaImage X n0 x0 D La := by
  obtain ⟨j, hj⟩ := ha
  obtain ⟨s, hs, rfl⟩ := s_ex hC
  set S := s ^ (X.q ^ (X.κ - 1)) with hSdef
  have hsiS : X.Dt.si (S ^ j) = (S ^ j) ^ X.q := by
    rw [hSdef, map_pow, PAdicIdealPowers.si_pow_q_pow_pred_eq_pow_q hX s]; ring
  have hq1 : 1 ≤ X.q ^ n0 := Nat.one_le_pow _ _ frobenius_exponent_pos
  refine ⟨j, X.H X.ist ^ (x0 X.ist) * ((S ^ j) ^ (X.q ^ n0 - 1) * (S ^ j * a)), ?_, ?_⟩
  · rw [H_index_eq_y_pow_mul hX, ← pow_mul, ← pow_mul]
    exact y_pow_mul_mem_Om hX n0 x0 D hC _ (S_pow_mul_mem_Om hX n0 x0 D hC _ hj)
  · rw [← map_pow, ← map_mul, ← theta_frobenius_iterate_mul n0 x0 _ a (S ^ j), frobenius_iterate_eq_pow_pow n0 _ hsiS, Th_i]
    congr 3
    rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hq1]

end

end Hzk
end G
end PadicSections
