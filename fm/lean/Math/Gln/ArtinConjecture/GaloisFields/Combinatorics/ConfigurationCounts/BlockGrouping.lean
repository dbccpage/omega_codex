import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BlockLabelling
import Gln.ArtinConjecture.GaloisFields.Combinatorics.ConfigurationCounts.MultinomialCount
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Group
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly
variable {B : Base}

theorem blk_inj {r : ℕ} (s : Finset (Fin r)) : Function.Injective (blk s) := by
  intro j j' hjj
  unfold blk at hjj
  by_cases h : (j : ℕ) = 0 <;> by_cases h' : (j' : ℕ) = 0 <;>
    simp only [h, h', dite_true, dite_false, reduceCtorEq] at hjj
  · exact Fin.ext (h.trans h'.symm)
  · have := (List.Nodup.getElem_inj_iff (Finset.sort_nodup s (· ≤ ·))).1 (Option.some.inj hjj)
    exact Fin.ext (by omega)

theorem vg_blk_comp {r m : ℕ} (s : Finset (Fin r)) (h : Fin m → Fin (s.card + 1)) : IsAdmissibleGroupMap s (blk s ∘ h) := by
  intro a l hl
  simp only [Function.comp_apply, blk] at hl
  split_ifs at hl with h0
  obtain rfl := Option.some.inj hl
  exact (Finset.mem_sort _).1 (List.getElem_mem _)

theorem blk_surj {r m : ℕ} (s : Finset (Fin r)) {g : Fin m → Option (Fin r)} (hg : IsAdmissibleGroupMap s g) (a : Fin m) :
    ∃ j, blk s j = g a := by
  rcases hga : g a with _ | l
  · exact ⟨0, by simp [blk]⟩
  · have hl : l ∈ s.sort := (Finset.mem_sort _).2 (hg a l hga)
    obtain ⟨k, hk, hkl⟩ := List.getElem_of_mem hl
    have hk' : k < s.card := by simpa [Finset.length_sort] using hk
    refine ⟨⟨k + 1, by omega⟩, ?_⟩
    simp only [blk, Nat.add_eq_zero_iff, one_ne_zero, and_false, dite_false, Nat.add_sub_cancel]
    rw [hkl]

theorem sum_filter_vg_eq_sum_blk_comp {r m : ℕ} (s : Finset (Fin r)) (F : (Fin m → Option (Fin r)) → ℂ) :
    ∑ g ∈ Finset.univ.filter (fun g : Fin m → Option (Fin r) => IsAdmissibleGroupMap s g), F g =
      ∑ h : Fin m → Fin (s.card + 1), F (blk s ∘ h) := by
  symm
  refine Finset.sum_nbij (fun h => blk s ∘ h) (fun h _ => Finset.mem_filter.2 ⟨Finset.mem_univ _, vg_blk_comp s h⟩)
    (fun h _ h' _ hh => funext fun a => blk_inj s (congrFun hh a)) (fun g hg => ?_) (fun _ _ => rfl)
  have hg' := (Finset.mem_filter.1 hg).2
  refine ⟨fun a => (blk_surj s hg' a).choose, Finset.mem_coe.2 (Finset.mem_univ _), funext fun a => ?_⟩
  exact (blk_surj s hg' a).choose_spec

theorem U_zero (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) {r n m : ℕ} (e₂ : ℝ) (M : Set B.Form) (a₀ : B.P → ℂ)
    (med : Fin n → B.P → ℂ) (lg : Fin r → B.P → ℂ) (hrank : ∀ π : B.Form, 1 ≤ B.rank π)
    (s : Finset (Fin r)) (g : Fin m → Option (Fin r)) (hm : c.R < m) : U W c i e₂ M a₀ med lg s g = 0 := by
  have hne : ∀ κ : Fin m → Kind B, ¬ ((∀ a, IsAdmissibleKind W c i M (κ a)) ∧ ∑ a, kindRank (κ a) ≤ c.R) := by
    rintro κ ⟨-, hk⟩
    have h1 : ∀ a, 1 ≤ kindRank (κ a) := fun a => by
      rcases κ a with π | ⟨π, π', z⟩
      · exact hrank π
      · simp only [kindRank]; have := hrank π; omega
    have := Finset.sum_le_sum (fun a (_ : a ∈ Finset.univ) => h1 a)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at this
    omega
  unfold U
  simp only [finsum_eq_if, hne, if_false, finsum_zero, mul_zero, MeasureTheory.integral_zero]
end ArtinGaloisProofs.A6Group

open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.MeanValueIntermediateSteps ArtinGalois.ExpansionCollapseAssembly ArtinGalois.GroupPermutationAssembly ArtinGaloisProofs.A6Group in
theorem ArtinGalois.GroupPermutationAssembly.gAsm_holds : ArtinGalois.GroupPermutationAssembly.GroupOfUnnestingPerm := by
  intro hU hP tools l61 l63 c
  obtain ⟨f₁, H⟩ := hU tools l61 l63 c
  obtain ⟨f₁', H'⟩ := hP tools l61 l63 c
  refine ⟨max f₁ f₁', fun e₁ he₁ => ?_⟩
  obtain ⟨f₂, H⟩ := H e₁ (le_of_max_le_left he₁)
  obtain ⟨f₂', H'⟩ := H' e₁ (le_of_max_le_right he₁)
  refine ⟨max f₂ f₂', fun e₂ he₂ => ?_⟩
  obtain ⟨N₀, H⟩ := H e₂ (le_of_max_le_left he₂)
  obtain ⟨N₀', H'⟩ := H' e₂ (le_of_max_le_right he₂)
  refine ⟨max N₀ N₀', fun B W hN hAx nB => ?_⟩
  obtain ⟨K, T, -, H⟩ := H B W (le_of_max_le_left hN) hAx nB
  obtain ⟨K', T', -, H'⟩ := H' B W (le_of_max_le_right hN) hAx nB
  refine ⟨1, max T T', one_pos, fun i hi M hM a₀ n r med lg hlegs s => ?_⟩
  rw [H i (le_of_max_le_left hi) M hM a₀ n r med lg hlegs s]
  have hperm := H' i (le_of_max_le_right hi) M hM a₀ n r med lg hlegs s
  have hrank : ∀ π : B.Form, 1 ≤ B.rank π := fun π => (hAx.a4.rank π).1
  have key := comb (fun m h => U W c i e₂ M a₀ med lg s (blk s ∘ h))
    (fun m h σ => hperm m (blk s ∘ h) σ (vg_blk_comp s h)) c.R
    (fun m h hm => U_zero W c i e₂ M a₀ med lg hrank s _ hm)
  unfold Mid
  refine key.trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [sum_filter_vg_eq_sum_blk_comp]
