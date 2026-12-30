import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.DivisibilityModPrime.TraceStatements

noncomputable section

namespace PadicSections
namespace G
namespace LFunctionModPrime

theorem oneProj_main (R : Type) [Field R] (V : Type) [AddCommGroup V] [Module R V]
    [FiniteDimensional R V] (G : Type) [Group G] [Fintype G] (ρ : G →* Module.End R V)
    (ch : G →* Rˣ) (_hc : (Fintype.card G : R) ≠ 0) (A : Module.End R V)
    (_hAρ : ∀ g, A * ρ g = ρ g * A) (U : Submodule R V)
    (hU : (U : Set V) = {x | ∀ g, ρ g x = (ch g : R) • x}) (hA : ∀ x ∈ U, A x ∈ U) :
    ∑ g, (ch g : R) * LinearMap.trace R V (A * ρ g⁻¹) =
      (Fintype.card G : R) * LinearMap.trace R U (A.restrict hA) := by
  set P : Module.End R V := ∑ g, (ch g : R) • ρ g⁻¹ with hP
  have hmemU : ∀ x, x ∈ U ↔ ∀ g, ρ g x = (ch g : R) • x := by
    intro x; rw [← SetLike.mem_coe, hU]; rfl
  have hPU : ∀ x, P x ∈ U := by
    intro x
    rw [hmemU]
    intro h
    simp only [hP, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.smul_sum]
    conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight h) _]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_mulRight]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_rev, mul_inv_cancel_left, map_mul,
      Units.val_mul, smul_smul, mul_comm]
  have hPfix : ∀ x ∈ U, P x = (Fintype.card G : R) • x := by
    intro x hx
    have hx' := (hmemU x).1 hx
    simp only [hP, LinearMap.sum_apply, LinearMap.smul_apply, hx', smul_smul, map_inv,
      Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero _), one_smul]
    simp [Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have h1 : ∑ g, (ch g : R) * LinearMap.trace R V (A * ρ g⁻¹) = LinearMap.trace R V (A * P) := by
    rw [hP, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [mul_smul_comm, map_smul, smul_eq_mul]
  have hAP : ∀ x, (A * P) x ∈ U := fun x => hA _ (hPU x)
  rw [h1, ← LinearMap.trace_restrict_eq_of_forall_mem U (A * P) hAP]
  have h2 : (A * P).restrict (fun x _ => hAP x) = (Fintype.card G : R) • A.restrict hA := by
    ext ⟨x, hx⟩
    simp [Module.End.mul_apply, hPfix x hx, map_smul]
  rw [h2, map_smul, smul_eq_mul]

theorem proj_holds : CharacterProjectionTrace := by
  intro R _ V _ _ _ G _ _ ρ ch hc A hAρ U hU hA
  exact oneProj_main R V G ρ ch hc A hAρ U hU hA

end LFunctionModPrime
end G
end PadicSections
