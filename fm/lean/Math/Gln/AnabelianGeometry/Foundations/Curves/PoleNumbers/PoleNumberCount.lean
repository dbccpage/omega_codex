import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleOrders

noncomputable section

namespace PadicSections
namespace G
namespace PoleNumberCount

open B PadicSections.G.PoleOrderAtPlace

set_option linter.unusedSectionVars false

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F]

def IsPoleNumber (c : HPlace k F) (j : ℕ) : Prop := ∃ f : F, HR.PoleEx c j f

theorem one_mem_zero (c : HPlace k F) : (1 : F) ∈ LSp (PlaceMultipleDivisor₄ c 0) :=
  mem_riemannRochSpace_iff_inL₃.2 fun V t _ => by simp

theorem one_not_mem_neg (hF : IsFunField k F) (c : HPlace k F) : (1 : F) ∉ LSp (PlaceMultipleDivisor₄ c (-1)) := by
  intro h
  obtain ⟨-, hu, -⟩ := PadicSections.V.CBaseT_base k F hF
  obtain ⟨t, ht⟩ := hu c
  have a := (mem_riemannRochSpace_iff_inL₃.1 h) c t ht
  rw [smul_single_apply, if_pos rfl, map_one, neg_neg, zpow_one] at a
  exact absurd (lt_of_le_of_lt a ht.1) (lt_irrefl 1)

theorem riemannRochSpace_neg_one (hF : IsFunField k F) (c : HPlace k F) : LSp (PlaceMultipleDivisor₄ c (-1)) = ⊥ := by
  have hfr : Module.finrank k (LSp (PlaceMultipleDivisor₄ c 0)) = 1 := by
    have e : PlaceMultipleDivisor₄ c 0 = 0 := zero_smul _ _
    rw [e]; exact (PadicSections.V.CBaseT_base k F hF).2.2.2.1
  have h0 : FiniteDimensional k (LSp (PlaceMultipleDivisor₄ c 0)) := Module.finite_of_finrank_eq_succ hfr
  have hlt : LSp (PlaceMultipleDivisor₄ c (-1)) < LSp (PlaceMultipleDivisor₄ c 0) :=
    lt_of_le_of_ne (mono c (by norm_num)) (fun h => one_not_mem_neg hF c (h ▸ one_mem_zero c))
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  have h2 : FiniteDimensional k (LSp (PlaceMultipleDivisor₄ c (-1))) := Submodule.finiteDimensional_of_le hlt.le
  exact Submodule.finrank_eq_zero.1 (by omega)

theorem isPoleNumber_iff_finrank (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) (j : ℕ) :
    IsPoleNumber c j ↔ Module.finrank k (LSp (PlaceMultipleDivisor₄ c (j : ℤ))) = Module.finrank k (LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1))) + 1 := by
  have hU : FiniteDimensional k (LSp (PlaceMultipleDivisor₄ c (j : ℤ))) := (hg.1 _).1
  have hle : LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) ≤ LSp (PlaceMultipleDivisor₄ c (j : ℤ)) := mono c (by omega)
  have hs := finrank_step hF c (j : ℤ)
  constructor
  · rintro ⟨f, hf⟩
    have hlt : LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) < LSp (PlaceMultipleDivisor₄ c (j : ℤ)) :=
      lt_of_le_of_ne hle (fun h => hf.2 (by rw [h]; exact hf.1))
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  · intro h
    by_contra hn
    have heq : LSp (PlaceMultipleDivisor₄ c (j : ℤ)) = LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) := by
      refine le_antisymm (fun f hf => ?_) hle
      by_contra hf'
      exact hn ⟨f, hf, hf'⟩
    rw [heq] at h
    omega

open Classical in
theorem rk_ite (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) (j : ℕ) :
    Module.finrank k (LSp (PlaceMultipleDivisor₄ c (j : ℤ))) =
      Module.finrank k (LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1))) + if IsPoleNumber c j then 1 else 0 := by
  split_ifs with h
  · exact (isPoleNumber_iff_finrank hF hg c j).1 h
  · have heq : LSp (PlaceMultipleDivisor₄ c (j : ℤ)) = LSp (PlaceMultipleDivisor₄ c ((j : ℤ) - 1)) := by
      refine le_antisymm (fun f hf => ?_) (mono c (by omega))
      by_contra hf'
      exact h ⟨f, hf, hf'⟩
    rw [heq, add_zero]

open Classical in
theorem finrank_card (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) (n : ℕ) :
    Module.finrank k (LSp (PlaceMultipleDivisor₄ c (n : ℤ))) = ((Finset.range (n + 1)).filter (IsPoleNumber c)).card := by
  induction n with
  | zero =>
    have h := rk_ite hF hg c 0
    have e : ((0 : ℕ) : ℤ) - 1 = -1 := by norm_num
    rw [e, riemannRochSpace_neg_one hF c, finrank_bot, zero_add] at h
    rw [h, Finset.range_one, Finset.filter_singleton]
    split_ifs <;> simp only [Finset.card_singleton, Finset.card_empty]
  | succ n ih =>
    have h := rk_ite hF hg c (n + 1)
    have e : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [e, ih] at h
    have hr : Finset.range (n + 1 + 1) = insert (n + 1) (Finset.range (n + 1)) := Finset.range_add_one
    rw [h, hr, Finset.filter_insert]
    split_ifs with hp
    · rw [Finset.card_insert_eq_ite, if_neg (fun hm => by have := (Finset.mem_filter.1 hm).1; simp at this)]
    · rw [add_zero]

theorem deg_placeMultiple (hF : IsFunField k F) (c : HPlace k F) (m : ℤ) : HDiv.deg (PlaceMultipleDivisor₄ c m) = m := by
  rw [Dj_eq_single]; exact FunctionFieldNonGapPole.deg_single hF c m

theorem rk_large (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) (m : ℤ)
    (hm : 2 * (g : ℤ) - 1 ≤ m) : (Module.finrank k (LSp (PlaceMultipleDivisor₄ c m)) : ℤ) = m + 1 - g := by
  have h := PadicSections.K.finrank_LSp_of_large_degree PadicSections.V.CBaseT_base riemannRoch_all_function_fields hF hg (PlaceMultipleDivisor₄ c m) (by rw [deg_placeMultiple hF]; exact hm)
  rwa [deg_placeMultiple hF] at h

theorem isPoleNumber_of_two_mul_genus_le (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) {j : ℕ}
    (hj : 2 * g ≤ j) : IsPoleNumber c j := by
  refine (isPoleNumber_iff_finrank hF hg c j).2 ?_
  have h1 := rk_large hF hg c (j : ℤ) (by omega)
  have h2 := rk_large hF hg c ((j : ℤ) - 1) (by omega)
  omega

open Classical in
theorem card_filter_isPoleNumber (hF : IsFunField k F) {g : ℕ} (hg : IsGenus k F (g : ℤ)) (c : HPlace k F) :
    ((Finset.range (2 * g + 1)).filter (IsPoleNumber c)).card = g + 1 := by
  rw [← finrank_card hF hg c (2 * g)]
  have h := rk_large hF hg c ((2 * g : ℕ) : ℤ) (by push_cast; omega)
  omega

end PoleNumberCount
end G
end PadicSections
