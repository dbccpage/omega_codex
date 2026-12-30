import Mathlib
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.FixedVector
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.StablePartOfLine
import Gln.AnabelianGeometry.Foundations.LinearAlgebra.LangLemma.FixedPointCount

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open scoped Classical

theorem card_fixed_eq_pow_stableRank_and_surjective (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [Fact p.Prime] [CharP k p] (n : ℕ) :
    ∀ (V : Type) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (T : V →+ V),
    (∀ (c : k) (v : V), T (c • v) = c ^ p • T v) → Module.finrank k V = n →
    Nat.card {v : V // T v = v} = p ^ stableRank k T ∧ Function.Surjective (fun v : V => T v - v) := by
  induction n with
  | zero =>
    intro V _ _ _ T hT hn
    have : Subsingleton V := Module.finrank_zero_iff.mp hn
    have hs : stableRank k T = 0 := by
      unfold stableRank; exact Nat.eq_zero_of_le_zero ((Submodule.finrank_le _).trans hn.le)
    refine ⟨?_, fun y => ⟨0, Subsingleton.elim _ _⟩⟩
    rw [hs, pow_zero]
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨⟨0, map_zero T⟩⟩⟩
  | succ n ih =>
    intro V _ _ _ T hT hn
    have : Nontrivial V := Module.nontrivial_of_finrank_eq_succ hn
    obtain ⟨w, hw, hfk⟩ := semilinearFixedOrKilled_holds k p V T hT inferInstance
    have hTσ : ∀ (c : k) (v : V), T (c • v) = ((frobeniusEquiv k p : k ≃+* k) : k →+* k) c • T v := by
      intro c v; rw [hT]; simp [frobeniusEquiv_apply, frobenius_def]
    have hL : ∀ v ∈ Submodule.span k {w}, T v ∈ Submodule.span k {w} := by
      intro v hv
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
      rw [hT]
      rcases hfk with h | h
      · rw [h]; exact Submodule.mem_span_singleton.mpr ⟨c ^ p, rfl⟩
      · rw [h, smul_zero]; exact Submodule.zero_mem _
    have hT' : ∀ (c : k) (x : V ⧸ Submodule.span k {w}),
        semilinearQuotientMap ((frobeniusEquiv k p : k ≃+* k) : k →+* k) T hTσ (Submodule.span k {w}) hL (c • x) =
          c ^ p • semilinearQuotientMap ((frobeniusEquiv k p : k ≃+* k) : k →+* k) T hTσ (Submodule.span k {w}) hL x := by
      intro c x; rw [semilinearQuotientMap_smul]; simp [frobeniusEquiv_apply, frobenius_def]
    have hnQ : Module.finrank k (V ⧸ Submodule.span k {w}) = n := by
      have := Submodule.finrank_quotient_add_finrank (Submodule.span k {w})
      rw [finrank_span_singleton hw] at this; omega
    obtain ⟨hcQ, hsQ⟩ := ih (V ⧸ Submodule.span k {w}) _ hT' hnQ
    refine ⟨?_, surjective_map_sub_self_of_quotient p _ T hT hTσ w hfk hL hsQ⟩
    obtain ⟨U, hU, hsrk⟩ := stableRank_eq_quotient_add_finrank (frobeniusEquiv k p) T hTσ (Submodule.span k {w}) hL
    have hdim := finrank_line_comap_stablePart p (frobeniusEquiv k p) T hT hTσ w hw U hU hL
    rw [card_fixed_eq_card_fixedAddSubgroup, card_fixedAddSubgroup_eq_quotient_mul p _ T hT hTσ w hw hfk hL, ← card_fixed_eq_card_fixedAddSubgroup, hcQ, hsrk]
    split_ifs with hfix
    · rw [hdim.1 hfix, pow_succ]
    · rw [hdim.2 (hfk.resolve_left hfix), add_zero, mul_one]

theorem semilinearLangTheorem_holds : SemilinearLangTheorem₂ := by
  intro k _ _ p _ _ V _ _ _ T hT
  exact card_fixed_eq_pow_stableRank_and_surjective k p _ V T hT rfl

end FunctionFieldLFunctionRoots
end G
end PadicSections
