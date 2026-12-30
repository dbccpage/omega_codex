import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.BrauerInduction.Statements

namespace PadicSections
namespace G
namespace GreenBrauerCharacters

open BrauerInductionSpan

theorem inIntegralNilpotentInducedSpan_iff {G : Type} [Group G] [Finite G] (f : G → ℂ) :
    InIntegralNilpotentInducedSpan G f ↔ ∃ (n : ℕ) (a : Fin n → ℂ) (Ψ : Fin n → Σ E : Subgroup G, (E → ℂ)),
      (∀ i, IsIntegral ℤ (a i)) ∧ (∀ i, Group.IsNilpotent (Ψ i).1) ∧ (∀ i, IsVirtualCharacter₂ (Ψ i).2) ∧
      ∀ g, f g = ∑ i, a i * inducedClassFunction₂ (Ψ i).1 (Ψ i).2 g := by
  constructor
  · rintro ⟨n, a, E, φ, h1, h2, h3, h4⟩
    exact ⟨n, a, fun i => ⟨E i, φ i⟩, h1, h2, h3, h4⟩
  · rintro ⟨n, a, Ψ, h1, h2, h3, h4⟩
    exact ⟨n, a, fun i => (Ψ i).1, fun i => (Ψ i).2, h1, h2, h3, h4⟩

theorem inIntegralNilpotentInducedSpan_zero {G : Type} [Group G] [Finite G] : InIntegralNilpotentInducedSpan G (fun _ => 0) :=
  ⟨0, Fin.elim0, Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
    fun i => Fin.elim0 i, fun g => by simp⟩

theorem inIntegralNilpotentInducedSpan_add {G : Type} [Group G] [Finite G] (f h : G → ℂ) (hf : InIntegralNilpotentInducedSpan G f)
    (hh : InIntegralNilpotentInducedSpan G h) : InIntegralNilpotentInducedSpan G (fun g => f g + h g) := by
  obtain ⟨n1, a1, Ψ1, h11, h12, h13, h14⟩ := (inIntegralNilpotentInducedSpan_iff f).1 hf
  obtain ⟨n2, a2, Ψ2, h21, h22, h23, h24⟩ := (inIntegralNilpotentInducedSpan_iff h).1 hh
  refine (inIntegralNilpotentInducedSpan_iff _).2 ⟨n1 + n2, Fin.append a1 a2, Fin.append Ψ1 Ψ2, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact h11 j
    · rw [Fin.append_right]; exact h21 j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact h12 j
    · rw [Fin.append_right]; exact h22 j
  · intro i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]; exact h13 j
    · rw [Fin.append_right]; exact h23 j
  · intro g
    rw [Fin.sum_univ_add, h14 g, h24 g]
    congr 1
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [show Fin.append Ψ1 Ψ2 (Fin.castAdd n2 x) = Ψ1 x from Fin.append_left _ _ _, Fin.append_left]
    · refine Finset.sum_congr rfl (fun x _ => ?_)
      rw [show Fin.append Ψ1 Ψ2 (Fin.natAdd n1 x) = Ψ2 x from Fin.append_right _ _ _, Fin.append_right]

theorem inIntegralNilpotentInducedSpan_sum {G : Type} [Group G] [Finite G] {ι : Type} (s : Finset ι)
    (f : ι → G → ℂ) (hf : ∀ i, InIntegralNilpotentInducedSpan G (f i)) : InIntegralNilpotentInducedSpan G (fun g => ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (inIntegralNilpotentInducedSpan_zero (G := G))
  | insert i s hi ih =>
    have := inIntegralNilpotentInducedSpan_add (f i) _ (hf i) ih
    simpa [Finset.sum_insert hi] using this

end GreenBrauerCharacters
end G
end PadicSections
