import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.JacobiSumStatements
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.IrreduciblesFinite
import Gln.AnabelianGeometry.Foundations.FieldTheory.GaussJacobiSums.PowerSumIdentity
import Gln.AnabelianGeometry.Foundations.LFunctions.EffectiveDivisorSums.NewtonIdentity
import Mathlib

noncomputable section

namespace PadicSections
namespace G

open Finset HasseDavenportLift

theorem hasseDavenportLifting_holds : PadicSections.G.HasseDavenportLifting := by
  intro F F' R _ _ _ _ _ _ _ χ ψ hψ
  obtain ⟨_, hrec⟩ := EffectiveDivisorNewtonIdentity.newton_holds R (MonicIrreducible F) (fun P => P.1.natDegree) (fun P => lam χ ψ P.1)
    MI_one_le_natDegree MI_finite_setOf_natDegree_eq
  simp_rw [effSum_eq] at hrec
  set s := EffectiveDivisorNewtonIdentity.powSum (fun P : MonicIrreducible F => P.1.natDegree) (fun P => lam χ ψ P.1) with hs
  have key : ∀ n : ℕ, -s (n + 1) = (-gaussSum χ ψ) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      have h1 := hrec 1 le_rfl
      rw [Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, A_zero, A_one] at h1
      simp only [Nat.cast_one, one_mul, mul_one] at h1
      rw [zero_add, pow_one, ← h1]
    | succ n ih =>
      have h2 := hrec (n + 2) (by omega)
      rw [A_ge_two χ ψ hψ (by omega : 2 ≤ n + 2), mul_zero,
        Finset.sum_eq_add (n + 2) (n + 1) (by omega)] at h2
      · rw [Nat.sub_self, A_zero, show n + 2 - (n + 1) = 1 by omega, A_one] at h2
        rw [pow_succ, ← ih]
        linear_combination h2
      · intro m hm hne
        rw [Finset.mem_Icc] at hm
        rw [A_ge_two χ ψ hψ (by omega), mul_zero]
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩) h
      · intro h; exact absurd (Finset.mem_Icc.mpr ⟨by omega, by omega⟩) h
  have : FiniteDimensional F F' := finiteDimensional_finite_field_extension
  have hm : 0 < Module.finrank F F' := Module.finrank_pos
  rw [lift_gauss, ← powSum_eq]
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank F F' = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  rw [hk]
  exact key k

end G
end PadicSections
