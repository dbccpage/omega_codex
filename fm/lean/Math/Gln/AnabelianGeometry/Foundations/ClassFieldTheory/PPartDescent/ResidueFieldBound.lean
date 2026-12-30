import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.PPartDescent.KernelField

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Polynomial

theorem finite_and_card_le_of_forall_pow_eq_self {k : Type} [Field k] (q : ℕ) (hq : 2 ≤ q) (h : ∀ r : k, r ^ q = r) :
    Finite k ∧ Nat.card k ≤ q := by
  set P : k[X] := X ^ q - X with hP
  have hdeg : P.natDegree = q := by
    rw [hP, natDegree_sub_eq_left_of_natDegree_lt] <;> simp <;> omega
  have hP0 : P ≠ 0 := by
    intro h0
    have := congrArg natDegree h0
    rw [hdeg, natDegree_zero] at this
    omega
  have hall : ∀ r : k, r ∈ P.roots.toFinset := by
    intro r
    rw [Multiset.mem_toFinset, mem_roots hP0]
    simp [hP, h r]
  let f : k → P.roots.toFinset := fun r => ⟨r, hall r⟩
  have hf : Function.Injective f := fun a b h => by simpa [f] using congrArg Subtype.val h
  refine ⟨Finite.of_injective f hf, ?_⟩
  calc Nat.card k ≤ Nat.card P.roots.toFinset := Nat.card_le_card_of_injective f hf
    _ = P.roots.toFinset.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    _ ≤ P.roots.card := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' P
    _ = q := hdeg

theorem residueField_pow_eq_self_of_valuation_lt_one {L : Type} [Field L] (W : ValuationSubring L) (q : ℕ)
    (h : ∀ a ∈ W, W.valuation (a ^ q - a) < 1) (r : IsLocalRing.ResidueField W) : r ^ q = r := by
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
  rw [← map_pow, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
    ValuationSubring.valuation_lt_one_iff]
  exact h a a.2

end FunctionFieldLFunctionRoots
end G
end PadicSections
