import Gln.AnabelianGeometry.Foundations.Algebra.PsiTorsion.ThetaImageModule

noncomputable section

namespace PadicSections
namespace G
namespace Hzk
namespace FrobeniusIteratesInSpan

open FrobeniusLevelData NilpotenceDefinitions PsiThetaBasic ThetaIterateLinear

variable {X : FrobeniusLevelData}

section
variable {La : Finset X.A} {S : X.A} (hC : IsIntegralLiftChoice X La S)
include hC

theorem one_mem : (1 : X.A) ∈ R0 X La := hC.1
theorem mul_mem' {a b : X.A} (ha : a ∈ R0 X La) (hb : b ∈ R0 X La) : a * b ∈ R0 X La :=
  hC.2.1 a ha b hb
theorem s_ex : ∃ s ∈ R0 X La, S = s ^ (X.q ^ (X.κ - 1)) := hC.2.2.1
theorem pow_mem' {a : X.A} (ha : a ∈ R0 X La) (n : ℕ) : a ^ n ∈ R0 X La := by
  induction n with
  | zero => rw [pow_zero]; exact one_mem hC
  | succ n ih => rw [pow_succ]; exact mul_mem' hC ih ha
theorem y_mem : X.Dt.y ∈ R0 X La := by
  simpa using R0_y_mul (one_mem hC)
theorem S_mem : S ∈ R0 X La := by
  obtain ⟨s, hs, rfl⟩ := s_ex hC; exact pow_mem' hC hs _
end

theorem Th_zero_mem_Om (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) (La : Finset X.A)
    {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) : X.ThetaOperator₂ n0 x0 0 a ∈ ThetaIterateSpan X n0 x0 D La := by
  refine Submodule.span_induction (p := fun a _ => X.ThetaOperator₂ n0 x0 0 a ∈ ThetaIterateSpan X n0 x0 D La) ?_ ?_ ?_ ?_ ha
  · rintro z ⟨N, j, l, hl, rfl⟩
    rw [← Function.iterate_succ_apply' (X.ThetaOperator₂ n0 x0 0)]; exact gen_mem n0 x0 D _ j hl
  · have e : X.ThetaOperator₂ n0 x0 0 0 = 0 := (ThL hX n0 x0 0).map_zero
    rw [e]; exact zero_mem _
  · intro a b _ _ ha hb; rw [Th_add]; exact add_mem ha hb
  · intro c a _ ha; rw [Th_smul hX]; exact Submodule.smul_mem _ c ha

theorem Th_zero_iterate_mem_Om (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) (La : Finset X.A)
    (N : ℕ) {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) : (X.ThetaOperator₂ n0 x0 0)^[N] a ∈ ThetaIterateSpan X n0 x0 D La := by
  induction N with
  | zero => exact ha
  | succ N ih => rw [Function.iterate_succ_apply']; exact Th_zero_mem_Om hX n0 x0 D La ih

theorem mul_mem_theta_image_of_frobenius_stable (hX : X.IsFrobeniusLevelData) (n0 : ℕ) (x0 : Fin X.t → ℕ) (D : Polynomial X.Wk) {La : Finset X.A}
    {S : X.A} (hC : IsIntegralLiftChoice X La S) {b : X.A} (hb : ∀ m, X.Dt.si^[m] b ∈ R0 X La)
    {a : X.A} (ha : a ∈ ThetaIterateSpan X n0 x0 D La) : b * a ∈ ThetaIterateSpan X n0 x0 D La := by
  refine Submodule.span_induction (p := fun a _ => b * a ∈ ThetaIterateSpan X n0 x0 D La) ?_ ?_ ?_ ?_ ha
  · rintro z ⟨N, j, l, hl, rfl⟩
    rw [Th_iter_mul, show ∀ u v w x : X.A, u * (v * w * x) = v * (w * x * u) from
      fun u v w x => by ring]
    refine R0_mem hX n0 x0 D N (mul_mem' hC ?_ (hb _))
    exact Submodule.subset_span ⟨j, l, hl, rfl⟩
  · rw [mul_zero]; exact zero_mem _
  · intro a a' _ _ ha ha'; rw [mul_add]; exact add_mem ha ha'
  · intro c a _ ha; rw [mul_smul_comm]; exact Submodule.smul_mem _ c ha

theorem si_iterate_y_mem_R0 (hX : X.IsFrobeniusLevelData) {La : Finset X.A} {S : X.A} (hC : IsIntegralLiftChoice X La S) (m : ℕ) :
    X.Dt.si^[m] X.Dt.y ∈ R0 X La := by
  rw [frobenius_iterate_eq_pow_pow m _ (PAdicIdealPowers.si_y_eq_y_pow_q hX)]; exact pow_mem' hC (y_mem hC) _

theorem si_iterate_S_mem_R0 (hX : X.IsFrobeniusLevelData) {La : Finset X.A} {S : X.A} (hC : IsIntegralLiftChoice X La S) (m : ℕ) :
    X.Dt.si^[m] S ∈ R0 X La := by
  obtain ⟨s, hs, rfl⟩ := s_ex hC
  rw [frobenius_iterate_eq_pow_pow m _ (PAdicIdealPowers.si_pow_q_pow_pred_eq_pow_q hX s)]; exact pow_mem' hC (pow_mem' hC hs _) _

end FrobeniusIteratesInSpan
end Hzk
end G
end PadicSections
