import Mathlib
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.SumsOfLinearCharacters.Statements

namespace PadicSections.G

open scoped BigOperators

theorem freeL2_holds : FreeL2 := by
  classical
  intro F _ _ φ m w₀ w₁ c hq hm hidx hw
  set S : Finset F := Finset.univ \ {0, w₀, w₁} with hS
  have hSc : Fintype.card F - 3 ≤ S.card := by
    have h1 : S.card = Fintype.card F - ({0, w₀, w₁} : Finset F).card := by
      rw [hS, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ]
    have h2 : ({0, w₀, w₁} : Finset F).card ≤ 3 := by
      refine (Finset.card_insert_le _ _).trans ?_
      have := Finset.card_insert_le w₀ ({w₁} : Finset F)
      simp only [Finset.card_singleton] at this
      omega
    omega
  let P1 : F → Prop := fun a => ∃ u : Fˣ, (u : F) = a ∧ φ u = c
  let P2 : F → Prop := fun a => ∃ u : Fˣ, u ∈ φ.ker ∧ (u : F) * (w₁ - a) = w₀ - a
  by_contra hne
  have hbad : ∀ a ∈ S, P1 a ∨ P2 a := by
    intro a haS
    have ha : a ∉ ({0, w₀, w₁} : Finset F) := (Finset.mem_sdiff.mp haS).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
    obtain ⟨ha0, haw0, haw1⟩ := ha
    have h0 : w₀ - a ≠ 0 := sub_ne_zero.mpr (Ne.symm haw0)
    have h1 : w₁ - a ≠ 0 := sub_ne_zero.mpr (Ne.symm haw1)
    by_contra hn
    simp only [not_or, P1, P2, not_exists, not_and] at hn
    apply hne
    refine ⟨a, ha0, h0, h1, ?_, ?_⟩
    · exact hn.1 (Units.mk0 a ha0) rfl
    · intro heq
      apply hn.2 (Units.mk0 (w₀ - a) h0 / Units.mk0 (w₁ - a) h1) (MonoidHom.mem_ker.mpr heq)
      rw [Units.val_div_eq_div_val, Units.val_mk0, Units.val_mk0, div_mul_cancel₀ _ h1]
  obtain ⟨KF, hKF, hKc⟩ : ∃ KF : Finset Fˣ, (∀ u, u ∈ KF ↔ u ∈ φ.ker) ∧ KF.card = Nat.card φ.ker :=
    ⟨Finset.univ.filter (fun u => u ∈ φ.ker), fun u => by simp,
      by rw [Nat.card_eq_fintype_card, Fintype.card_subtype]⟩
  have hB1 : (S.filter P1).card ≤ KF.card := by
    by_cases hu : ∃ u0 : Fˣ, φ u0 = c
    · obtain ⟨u0, hu0⟩ := hu
      have hsub : S.filter P1 ⊆ KF.image (fun k => ((u0 * k : Fˣ) : F)) := by
        intro a ha
        obtain ⟨u, rfl, hu⟩ := (Finset.mem_filter.mp ha).2
        refine Finset.mem_image.mpr ⟨u0⁻¹ * u, (hKF _).mpr ?_, ?_⟩
        · rw [MonoidHom.mem_ker, map_mul, map_inv, hu, hu0, inv_mul_cancel]
        · simp
      exact (Finset.card_le_card hsub).trans Finset.card_image_le
    · have : S.filter P1 = ∅ := by
        refine Finset.filter_eq_empty_iff.mpr ?_
        rintro a - ⟨u, -, hu'⟩
        exact hu ⟨u, hu'⟩
      rw [this, Finset.card_empty]; exact Nat.zero_le _
  have hB2 : (S.filter P2).card ≤ KF.card := by
    have hsub : S.filter P2 ⊆ KF.image (fun k : Fˣ => (w₀ - (k : F) * w₁) / (1 - (k : F))) := by
      intro a ha
      obtain ⟨u, huk, hu⟩ := (Finset.mem_filter.mp ha).2
      refine Finset.mem_image.mpr ⟨u, (hKF _).mpr huk, ?_⟩
      have hu1 : (1 : F) - (u : F) ≠ 0 := by
        intro h1
        have : (u : F) = 1 := by linear_combination -h1
        rw [this, one_mul] at hu
        exact hw (by linear_combination -hu)
      show (w₀ - (u : F) * w₁) / (1 - (u : F)) = a
      rw [div_eq_iff hu1]
      linear_combination -hu
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  have hcover : S ⊆ S.filter P1 ∪ S.filter P2 := by
    intro a ha
    rcases hbad a ha with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨ha, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨ha, h⟩)
  have hScard : S.card ≤ 2 * KF.card :=
    (Finset.card_le_card hcover).trans ((Finset.card_union_le _ _).trans (by omega))
  have hKm : KF.card * m = Fintype.card F - 1 := by
    have h := Subgroup.card_mul_index φ.ker
    rw [hidx, Nat.card_units] at h
    rw [hKc]
    simpa [Nat.card_eq_fintype_card] using h
  have h4 : KF.card * 4 ≤ KF.card * m := Nat.mul_le_mul_left _ hm
  omega

end PadicSections.G
