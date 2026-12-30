import Mathlib

set_option autoImplicit false

open Finset MvPolynomial

namespace MainClauses.AnabelianReciprocity.ProP.Bound.Weight

variable {σ A : Type} [Fintype σ] [CommRing A] {M W h : ℕ}

noncomputable def boxExponent (μ : σ → Fin M) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => μ i

theorem boxExponent_injective : Function.Injective (boxExponent (σ := σ) (M := M)) :=
  fun _ _ e => funext fun i => Fin.ext (DFunLike.congr_fun e i)

theorem eval₂Hom_monomial_boxExponent {R : Type} [CommRing R] (f : A →+* R) (t : σ → R)
    (μ : σ → Fin M) (c : A) :
    eval₂Hom f t (monomial (boxExponent μ) c) = f c * ∏ i, t i ^ (μ i : ℕ) := by
  rw [eval₂Hom_monomial, Finsupp.prod_pow]
  rfl

variable [DecidableEq σ]

theorem coeff_sum_monomial_boxExponent (c : (σ → Fin M) → A) (μ : σ → Fin M) :
    (∑ ν, monomial (boxExponent ν) (c ν)).coeff (boxExponent μ) = c μ := by
  simp [coeff_sum, coeff_monomial, boxExponent_injective.eq_iff]

theorem sum_monomial_boxExponent {Q : MvPolynomial σ A} (hQ : ∀ i, Q.degreeOf i < M) :
    ∑ μ : σ → Fin M, monomial (boxExponent μ) (Q.coeff (boxExponent μ)) = Q := by
  rw [← sum_image (f := fun ν => monomial ν (Q.coeff ν)) boxExponent_injective.injOn]
  refine (Q.as_sum.trans (sum_subset (fun ν hν => ?_) (by simp))).symm
  exact mem_image.2 ⟨fun i => ⟨ν i, (monomial_le_degreeOf i hν).trans_lt (hQ i)⟩, mem_univ _,
    Finsupp.ext fun _ => rfl⟩

theorem exists_boundary (hM : h * (Fintype.card σ * W) ≤ M) :
    ∃ B : Finset (σ → Fin M), h * #B ≤ M ^ Fintype.card σ ∧ ∀ μ ∉ B, ∀ i, μ i + W < M := by
  rcases isEmpty_or_nonempty σ with _ | _
  · exact ⟨∅, by simp⟩
  let T : Finset (Fin M) := {x | M ≤ x + W}
  have hT : #T ≤ W := by
    refine (card_le_card_of_injOn (t := Ico (M - W) M) Fin.val (fun x hx => ?_)
      Fin.val_injective.injOn).trans (by rw [Nat.card_Ico]; omega)
    simpa [T] using hx
  refine ⟨(univ ×ˢ T).biUnion fun z => {μ | μ z.1 = z.2}, ?_, fun μ hμ i => ?_⟩
  · calc _ ≤ h * (#((univ : Finset σ) ×ˢ T) * M ^ (Fintype.card σ - 1)) :=
          Nat.mul_le_mul_left _ (card_biUnion_le_card_mul _ _ _ fun z _ => by
            simpa using (Fintype.card_filter_piFinset_const_eq_of_mem univ z.1 (mem_univ z.2)).le)
      _ ≤ M * M ^ (Fintype.card σ - 1) := by
          rw [← mul_assoc, card_product, card_univ]
          exact Nat.mul_le_mul_right _ (le_trans (by gcongr) hM)
      _ = _ := mul_pow_sub_one Fintype.card_ne_zero M
  · by_contra! hle
    exact hμ (mem_biUnion.2 ⟨(i, μ i), by simp [T, hle]⟩)

end MainClauses.AnabelianReciprocity.ProP.Bound.Weight
