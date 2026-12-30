import Mathlib
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.GradedEquivalence
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.LevelMonotonicity
import Gln.AnabelianGeometry.Foundations.Combinatorics.BackAndForth.ForthStatement

namespace PadicSections
namespace G
namespace ForthExtensionProof

open GradedDefinability

private theorem e0_le {O : Type} (E0 : ℕ → O → O → Prop)
    (hE : ∀ j (o o' : O), E0 (j + 1) o o' → E0 j o o') {a b : ℕ} (hab : a ≤ b) (o o' : O)
    (h : E0 b o o') : E0 a o o' := by
  induction hab with
  | refl => exact h
  | step _ ih => exact ih (hE _ _ _ h)

theorem g1_holds : ForthExtension.ForthProperty := by
  intro O U hU Ext E0 hE hExt m o o' x hoo hx
  have key : ∀ i, ∃ y, Ext (o' i) y ∧ ∀ r, r ≤ i →
      Lev Ext (E0 (m + (r + 1))) (r + 1) (o i) (o' i) → Lev Ext (E0 (m + r)) r (x i) y := by
    intro i
    by_cases h : ∃ r, r ≤ i ∧ Lev Ext (E0 (m + (r + 1))) (r + 1) (o i) (o' i)
    · obtain ⟨r0, hr0, hP0⟩ := h
      classical
      let k := Nat.findGreatest (fun r => Lev Ext (E0 (m + (r + 1))) (r + 1) (o i) (o' i)) i
      have hk : Lev Ext (E0 (m + (k + 1))) (k + 1) (o i) (o' i) := Nat.findGreatest_spec (P := fun r => Lev Ext (E0 (m + (r + 1))) (r + 1) (o i) (o' i)) hr0 hP0
      obtain ⟨y, hy, hL⟩ := hk.2.1 (x i) (hx i)
      refine ⟨y, hy, fun r hr hP => ?_⟩
      have hrk : r ≤ k := Nat.le_findGreatest (P := fun r => Lev Ext (E0 (m + (r + 1))) (r + 1) (o i) (o' i)) hr hP
      have h1 : Lev Ext (E0 (m + (k + 1))) r (x i) y := LevelMonotonicity₂.lev_le Ext _ hrk _ _ hL
      exact LevelMonotonicity₂.lev_mono Ext (E0 (m + r)) (E0 (m + (k + 1)))
        (fun a b hab => e0_le E0 hE (by omega) a b hab) r _ _ h1
    · obtain ⟨y, hy⟩ := hExt (o' i)
      exact ⟨y, hy, fun r hr hP => absurd ⟨r, hr, hP⟩ h⟩
  choose x' hx' hx'L using key
  refine ⟨x', hx', fun r => ?_⟩
  have hge : ∀ᶠ i in (U : Filter ℕ), r ≤ i :=
    hU (by rw [Nat.cofinite_eq_atTop]; exact Filter.eventually_ge_atTop r)
  exact ((hoo (r + 1)).and hge).mono fun i hi => hx'L i r hi.2 hi.1

end ForthExtensionProof
end G
end PadicSections
