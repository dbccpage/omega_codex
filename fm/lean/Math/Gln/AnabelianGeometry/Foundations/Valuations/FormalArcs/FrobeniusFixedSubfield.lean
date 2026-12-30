import Mathlib

noncomputable section
open Polynomial Classical

namespace PadicSections.G.FunctionFieldLanglands.ArcFiniteSubfield

variable (kb : Type) [Field kb] (p m : ℕ) [ExpChar kb p]

def sub : Subfield kb := (iterateFrobenius kb p m).eqLocusField (RingHom.id kb)

variable {kb} in
theorem mem_sub (x : kb) : x ∈ sub kb p m ↔ x ^ (p ^ m) = x := by
  show iterateFrobenius kb p m x = x ↔ _
  rw [iterateFrobenius_def]

theorem finite_sub (hp : 1 < p) (hm : 1 ≤ m) : Finite (sub kb p m) := by
  have h1 : 1 < p ^ m := Nat.one_lt_pow (by omega) hp
  let P : kb[X] := X ^ (p ^ m) - X
  have hP : P ≠ 0 := by
    intro h
    have h2 := congrArg natDegree h
    rw [natDegree_sub_eq_left_of_natDegree_lt (by simp [natDegree_X]; omega)] at h2
    simp at h2; omega
  have hs : (sub kb p m : Set kb) ⊆ (P.roots.toFinset : Set kb) := by
    intro x hx
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hP, IsRoot, P, eval_sub, eval_pow,
      eval_X]
    rw [(mem_sub p m x).1 hx, sub_self]
  exact Set.Finite.to_subtype ((P.roots.toFinset.finite_toSet).subset hs)

end PadicSections.G.FunctionFieldLanglands.ArcFiniteSubfield
