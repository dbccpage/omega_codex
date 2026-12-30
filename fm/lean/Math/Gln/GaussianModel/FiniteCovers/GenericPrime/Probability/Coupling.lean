import Gln.GaussianModel.FiniteCovers.Entropy.Shannon
import Mathlib.Data.Finset.CastCard

noncomputable section
namespace FiniteCoverTheory.Generic
open Entropy Finset
variable {Ω α : Type*} [Fintype Ω] [Fintype α]

theorem exists_coupling (k k' : Ω → α) :
    ∃ γ : Equiv.Perm Ω, pr (fun x => k (γ x) ≠ k' x) ≤ ∑ a, max (pr (k' · = a) - pr (k · = a)) 0 := by
  classical
  obtain ⟨γ, least⟩ := Finite.exists_min fun γ : Equiv.Perm Ω => #{x | k (γ x) ≠ k' x}
  have key {x y} (a : k (γ x) ≠ k' x) (b : k (γ y) = k' x) : k' y = k' x := by
    by_contra c
    refine (least (γ * .swap x y)).not_gt (card_lt_card ⟨fun z => ?_, fun h => ?_⟩)
    · simp only [mem_filter, mem_univ, true_and, Equiv.Perm.mul_apply, Equiv.swap_apply_def]; grind
    · exact (mem_filter.1 (h (x := x) (by simpa))).2 (by simpa)
  have e (E : Ω → Prop) [DecidablePred E] : pr E = #{x | E x} / Fintype.card Ω := by
    rw [prob_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine ⟨γ, (prob_mono₇ (F := fun x => ∃ a, k' x = a ∧ k (γ x) ≠ a) fun x h => ⟨_, rfl, h⟩).trans
    ((prob_exists_le₃ _).trans (sum_le_sum fun a _ => ?_))⟩
  by_cases h : ∃ x, k' x = a ∧ k (γ x) ≠ a
  · obtain ⟨x, rfl, h⟩ := h
    refine le_max_of_le_left (le_of_eq ?_)
    rw [← (uniform_equiv γ).prob_comp_eq (k · = k' x), e, e, e, ← sub_div, ← cast_card_sdiff fun y m => by simpa using key h (by simpa using m)]
    congr 3; ext; simp
  · rw [e, filter_eq_empty_iff.2 fun x _ m => h ⟨x, m⟩]; simp

theorem exists_coupling_of_le {k k' : Ω → α} {ε : ℝ} (p : 0 ≤ ε) (h : ∀ a, pr (k' · = a) ≤ pr (k · = a) + ε) :
    ∃ γ : Equiv.Perm Ω, pr (fun x => k (γ x) ≠ k' x) ≤ Fintype.card α * ε :=
  (exists_coupling k k').imp fun _ l => l.trans ((sum_le_sum fun a _ => max_le (sub_le_iff_le_add'.2 (h a)) p).trans (by simp))

end FiniteCoverTheory.Generic
