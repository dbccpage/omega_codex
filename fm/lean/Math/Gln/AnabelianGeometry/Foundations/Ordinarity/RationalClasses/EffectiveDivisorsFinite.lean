import Mathlib
import Gln.AnabelianGeometry.Foundations.Ordinarity.RationalClasses.Lemmas

universe u

namespace PadicSections
namespace O
open PadicSections.B PadicSections.V

noncomputable section

variable {k F : Type u} [Field k] [Field F] [Algebra k F]

theorem support_periodic_and_le_of_effective_fixed (s : ConstantPreservingAut₃ k F) (hdeg : ∀ V : HPlace k F, V.deg = 1) (n : ℤ)
    (E : HDiv k F) (h1 : HDiv.push s E = E) (h2 : ∀ V, 0 ≤ E V) (h3 : E.deg = n) :
    (∀ V, E V ≠ 0 → ∃ i : ℕ, 0 < i ∧ (i : ℤ) ≤ n ∧ HPlace.push (ConstantPreservingAutPowers.pow s i) V = V) ∧
      ∀ V, E V ≤ n := by
  have hsum : E.deg = ∑ V ∈ E.support, E V := by
    unfold HDiv.deg Finsupp.sum
    simp [hdeg]
  have hcard : (E.support.card : ℤ) ≤ n := by
    rw [← h3, hsum]
    calc (E.support.card : ℤ) = ∑ V ∈ E.support, (1 : ℤ) := by simp
      _ ≤ ∑ V ∈ E.support, E V := Finset.sum_le_sum fun V hV => by
          have := Finsupp.mem_support_iff.1 hV
          have := h2 V
          omega
  have hstab : ∀ V ∈ E.support, HPlace.push s V ∈ E.support := by
    intro V hV
    rw [Finsupp.mem_support_iff] at hV ⊢
    have := HDiv.push_apply s E V
    rw [h1] at this
    rw [this]; exact hV
  refine ⟨fun V hV => ?_, fun V => ?_⟩
  · obtain ⟨i, hi, hic, h⟩ := exists_iterate_eq_self_le_card_of_injective (HPlace.push s) (HPlace.push_injective s)
      E.support hstab V (Finsupp.mem_support_iff.2 hV)
    refine ⟨i, hi, ?_, ?_⟩
    · have : (i : ℤ) ≤ E.support.card := by exact_mod_cast hic
      omega
    · rw [place_push_pow_eq_iterate_push]; exact h
  · by_cases hV : V ∈ E.support
    · rw [← h3, hsum]
      exact Finset.single_le_sum (fun W _ => h2 W) hV
    · rw [Finsupp.notMem_support_iff.1 hV]
      have : (0 : ℤ) ≤ E.support.card := by positivity
      omega

theorem finite_fixed_effective_divisors_of_deg (s : ConstantPreservingAut₃ k F) (hdeg : ∀ V : HPlace k F, V.deg = 1)
    (hfix : ∀ i : ℕ, 0 < i → {V : HPlace k F | HPlace.push (ConstantPreservingAutPowers.pow s i) V = V}.Finite)
    (n : ℤ) :
    {E : HDiv k F | HDiv.push s E = E ∧ (∀ V, 0 ≤ E V) ∧ E.deg = n}.Finite := by
  set Y : Set (HPlace k F) :=
    ⋃ i ∈ Set.Icc 1 n.toNat, {V | HPlace.push (ConstantPreservingAutPowers.pow s i) V = V} with hYdef
  have hY : Y.Finite :=
    Set.Finite.biUnion (Set.finite_Icc 1 n.toNat) fun i hi => hfix i (by have := hi.1; omega)
  have hmemY : ∀ E : HDiv k F, HDiv.push s E = E → (∀ V, 0 ≤ E V) → E.deg = n →
      ∀ V, V ∉ Y → E V = 0 := by
    intro E h1 h2 h3 V hV
    by_contra hE
    obtain ⟨i, hi, hin, h⟩ := (support_periodic_and_le_of_effective_fixed s hdeg n E h1 h2 h3).1 V hE
    apply hV
    rw [hYdef, Set.mem_iUnion₂]
    exact ⟨i, ⟨by omega, by omega⟩, h⟩
  have := hY.to_subtype
  refine Set.Finite.of_finite_image (f := fun (E : HDiv k F) (y : Y) => E y) ?_ ?_
  · apply Set.Finite.subset (Set.Finite.pi (t := fun _ : Y => Set.Icc (0 : ℤ) n)
      fun _ => Set.finite_Icc _ _)
    rintro _ ⟨E, ⟨h1, h2, h3⟩, rfl⟩
    simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
    intro y
    exact ⟨h2 y, (support_periodic_and_le_of_effective_fixed s hdeg n E h1 h2 h3).2 y⟩
  · intro E hE E' hE' h
    ext V
    by_cases hV : V ∈ Y
    · exact congrFun h ⟨V, hV⟩
    · rw [hmemY E hE.1 hE.2.1 hE.2.2 V hV, hmemY E' hE'.1 hE'.2.1 hE'.2.2 V hV]

end

end O
end PadicSections
