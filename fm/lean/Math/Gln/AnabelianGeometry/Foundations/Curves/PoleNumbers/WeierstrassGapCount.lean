import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleOrderDivisors

noncomputable section

namespace PadicSections
namespace G
namespace WeierstrassGapCount

open B PoleOrderAtPlace PoleOrderDivisor Classical

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

theorem riemannRoch_at_place (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) (n : ℤ)
    (hn : 2 * (g : ℤ) - 1 ≤ n) : (Module.finrank k (LSp (PlaceMultipleDivisor₄ c n)) : ℤ) = n + 1 - g := by
  have h := PadicSections.K.finrank_LSp_of_large_degree PadicSections.V.CBaseT_base riemannRoch_all_function_fields hF hg (PlaceMultipleDivisor₄ c n)
  rw [Dj_eq_single, FunctionFieldNonGapPole.deg_single hF] at h
  rw [Dj_eq_single]
  exact h hn

theorem poleNum (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) (j : ℕ)
    (hj : 2 * g ≤ j) : ∃ f : F, HR.PoleEx c j f := by
  by_contra hno
  push Not at hno
  have hle : LSp (PlaceMultipleDivisor₄ c (j : ℤ)) ≤ LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) := fun f hf => by
    by_contra h; exact hno f ⟨hf, h⟩
  have h1 := riemannRoch_at_place hF hg c (j : ℤ) (by omega)
  have h2 := riemannRoch_at_place hF hg c ((j : ℤ) - 1) (by omega)
  have hfd : FiniteDimensional k (LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1))) := (hg.1 _).1
  have := Submodule.finrank_mono hle
  omega

theorem finrank_count (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) :
    ∀ n : ℕ, Module.finrank k (LSp (PlaceMultipleDivisor₄ c (n : ℤ))) =
      ((Finset.range (n + 1)).filter (fun j => ∃ f : F, HR.PoleEx c j f)).card := by
  intro n
  induction n with
  | zero =>
    obtain ⟨-, -, -, h1, -⟩ := PadicSections.V.CBaseT_base k F hF
    have hP : ∃ f : F, HR.PoleEx c 0 f := ⟨1, by
      refine ⟨?_, fun h => one_ne_zero (riemannRochSpace_neg_one hF c (by simpa using h))⟩
      simpa [PlaceMultipleDivisor₄] using one_mem_zero (k := k) hF⟩
    simp only [zero_add, Finset.range_one, Finset.filter_singleton, if_pos hP,
      Finset.card_singleton]
    rw [PlaceMultipleDivisor₄, Nat.cast_zero, zero_smul]; exact h1
  | succ n ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hfd : FiniteDimensional k (LSp (PlaceMultipleDivisor₄ c (n : ℤ))) := (hg.1 _).1
    have hmono : LSp (PlaceMultipleDivisor₄ c (n : ℤ)) ≤ LSp (PlaceMultipleDivisor₄ c ((n + 1 : ℕ) : ℤ)) := mono c (by omega)
    have hnm : n + 1 ∉ (Finset.range (n + 1)).filter (fun j => ∃ f : F, HR.PoleEx c j f) := by simp
    have e : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    split_ifs with hP
    · rw [Finset.card_insert_of_notMem hnm, ← ih]
      obtain ⟨f, hf1, hf2⟩ := hP
      rw [e] at hf2
      have hlt : LSp (PlaceMultipleDivisor₄ c (n : ℤ)) < LSp (PlaceMultipleDivisor₄ c ((n + 1 : ℕ) : ℤ)) :=
        lt_of_le_of_ne hmono (fun h => hf2 (h ▸ hf1))
      have _ : FiniteDimensional k (LSp (PlaceMultipleDivisor₄ c ((n + 1 : ℕ) : ℤ))) := (hg.1 _).1
      have h1 := Submodule.finrank_lt_finrank_of_lt hlt
      have h2 := finrank_step hF c ((n + 1 : ℕ) : ℤ)
      rw [e] at h2
      omega
    · rw [← ih]
      have hle : LSp (PlaceMultipleDivisor₄ c ((n + 1 : ℕ) : ℤ)) ≤ LSp (PlaceMultipleDivisor₄ c (n : ℤ)) := fun f hf => by
        by_contra h; exact hP ⟨f, hf, by rw [e]; exact h⟩
      rw [le_antisymm hle hmono]

theorem gapCount (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) :
    ((Finset.range (2 * g)).filter (fun j => ¬ ∃ f : F, HR.PoleEx c j f)).card = g := by
  rcases Nat.eq_zero_or_pos g with h0 | hpos
  · subst h0; simp
  have hc := finrank_count hF hg c (2 * g - 1)
  have hr := riemannRoch_at_place hF hg c ((2 * g - 1 : ℕ) : ℤ) (by omega)
  have e : 2 * g - 1 + 1 = 2 * g := by omega
  rw [e] at hc
  have hs := Finset.card_filter_add_card_filter_not (s := Finset.range (2 * g))
    (fun j => ∃ f : F, HR.PoleEx c j f)
  rw [Finset.card_range] at hs
  push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * g)] at hr
  omega

end WeierstrassGapCount
end G
end PadicSections
