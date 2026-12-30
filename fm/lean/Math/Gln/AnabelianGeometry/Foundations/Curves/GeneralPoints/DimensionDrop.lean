import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GeneralPoints.PrincipalDivisor

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace GreedyPointDrop

open B _root_.PadicSections.V

variable {kb F : Type} [Field kb] [Field F] [Algebra kb F] [IsAlgClosed kb]

theorem drop (hF : IsFunField kb F) (M : HDiv kb F) (T : Finset (HPlace kb F)) (n : ℕ)
    (hM : Module.finrank kb (LSp M) ≤ n + 1) :
    ∃ Q : HPlace kb F, Q ∉ T ∧ Module.finrank kb (LSp (M - Finsupp.single Q 1)) ≤ n := by
  obtain ⟨⟨g, hg⟩, hu, hdiv, -, hinf, -, -⟩ := CBaseT_base kb F hF
  have : FiniteDimensional kb (LSp M) := (hg.1 M).1
  have hle : ∀ Q : HPlace kb F, LSp (M - Finsupp.single Q 1) ≤ LSp M := fun Q =>
    RiemannRochInterpolation.riemannRochSpace_mono (sub_le_self _ (Finsupp.single_nonneg.mpr zero_le_one))
  by_cases hn : Module.finrank kb (LSp M) ≤ n
  · obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset T
    exact ⟨Q, hQ, (Submodule.finrank_mono (hle Q)).trans hn⟩
  · have hpos : 0 < Module.finrank kb (LSp M) := by omega
    obtain ⟨⟨f, hfM⟩, hf0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := kb)).1 hpos
    have hf0' : f ≠ 0 := fun h => hf0 (by ext; simpa using h)
    obtain ⟨D, hD⟩ := hdiv f hf0'
    obtain ⟨Q, hQ⟩ := Infinite.exists_notMem_finset (T ∪ M.support ∪ D.support)
    simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hQ
    obtain ⟨⟨hQT, hMQ⟩, hDQ⟩ := hQ
    refine ⟨Q, hQT, ?_⟩
    have hlt : LSp (M - Finsupp.single Q 1) < LSp M := by
      refine lt_of_le_of_ne (hle Q) fun heq => ?_
      have h1 : f ∈ LSp (M - Finsupp.single Q 1) := heq ▸ hfM
      have h2 := (ResidueValueDivisor.inL_iff_neg_le_of_isDivOf hu hD _).1 ((K.mem_riemannRochSpace_iff_inL₇ _ f).1 h1) Q
      simp [hMQ, hDQ] at h2
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

theorem greedy (hF : IsFunField kb F) : ∀ (n : ℕ) (M : HDiv kb F) (T : Finset (HPlace kb F)),
    Module.finrank kb (LSp M) ≤ n → ∃ P : Fin n → HPlace kb F, Function.Injective P ∧
      (∀ i, P i ∉ T) ∧ Module.finrank kb (LSp (M - ∑ i, Finsupp.single (P i) 1)) = 0 := by
  intro n
  induction n with
  | zero =>
    intro M T hM
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, by rw [Fin.sum_univ_zero, sub_zero]; omega⟩
  | succ n ih =>
    intro M T hM
    obtain ⟨Q, hQT, hQ⟩ := drop hF M T n hM
    obtain ⟨P, hPi, hPT, hP0⟩ := ih (M - Finsupp.single Q 1) (insert Q T) hQ
    refine ⟨Fin.cons Q P, ?_, ?_, ?_⟩
    · rw [Fin.cons_injective_iff]
      refine ⟨fun ⟨i, hi⟩ => hPT i (by rw [hi]; exact Finset.mem_insert_self _ _), hPi⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using hQT
      · have := hPT j
        simp only [Finset.mem_insert, not_or] at this
        simpa using this.2
    · rw [Fin.sum_univ_succ, ← sub_sub]
      have e1 : (Fin.cons Q P : Fin (n + 1) → HPlace kb F) 0 = Q := rfl
      have e2 : ∀ i : Fin n, (Fin.cons Q P : Fin (n + 1) → HPlace kb F) i.succ = P i := fun _ => rfl
      exact hP0

end GreedyPointDrop
end G
end PadicSections
