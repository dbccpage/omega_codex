import Mathlib
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.GeneratorOverPowers
import Gln.AnabelianGeometry.Foundations.FieldTheory.FunctionFieldBasics.InseparableDegreeBound
import Gln.AnabelianGeometry.Foundations.FieldTheory.ConstantExtension.Defs

noncomputable section

namespace PadicSections
namespace G
namespace KummerReductionSourceData

open Polynomial IntermediateField

theorem powOfSeparatingElement_holds : PowOfSeparatingElement := by
  classical
  intro p hp k M _ _ _ hk hc hF h hnc
  have := hk
  have : Fact p.Prime := ⟨hp⟩
  have htr : Transcendental k h := fun ha => hnc (hF.2.2 h ha)
  set D := Module.finrank (IntermediateField.adjoin k {h}) M
  let P : ℕ → Prop := fun b => ∃ z : M, z ^ (p ^ b) = h
  have hP0 : P (Nat.findGreatest P D) :=
    Nat.findGreatest_spec (P := P) (Nat.zero_le D) ⟨h, by simp⟩
  obtain ⟨y, hy⟩ := hP0
  have hytr : Transcendental k y := fun ha => htr (hy ▸ ha.pow _)
  have hnp : ¬ ∃ w : M, w ^ p = y := by
    rintro ⟨w, rfl⟩
    have hP1 : P (Nat.findGreatest P D + 1) := ⟨w, by rw [pow_succ', pow_mul]; exact hy⟩
    have hlt := lt_finrank_adjoin_of_pow_pow_eq hF h htr p hp.one_lt _ w (by rw [pow_succ', pow_mul]; exact hy)
    exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlt.le hP1
  exact ⟨Nat.findGreatest P D, y, hy, hytr, isSeparable_adjoin_of_not_pth_power p hF y hytr hnp⟩

end KummerReductionSourceData
end G
end PadicSections
