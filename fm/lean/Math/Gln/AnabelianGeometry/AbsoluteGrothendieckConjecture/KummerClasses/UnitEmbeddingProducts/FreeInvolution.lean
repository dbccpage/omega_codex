import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.IntermediateStatements

namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
open Finset

variable {α M : Type*} [Fintype α] [CommMonoid M]

noncomputable def involutionPairReps (f : α → α) : Finset α :=
  univ.filter fun a => (Fintype.equivFin α a : ℕ) < Fintype.equivFin α (f a)

theorem filter_not_eq_image_involutionPairReps [DecidableEq α] (f : α → α) (hf : ∀ a, f (f a) = a) (hne : ∀ a, f a ≠ a) :
    univ.filter (fun a => ¬ ((Fintype.equivFin α a : ℕ) < Fintype.equivFin α (f a))) =
      (involutionPairReps f).image f := by
  ext a
  simp only [involutionPairReps, mem_filter, mem_univ, true_and, mem_image, not_lt]
  constructor
  · intro h
    refine ⟨f a, ?_, hf a⟩
    rw [hf a]
    have h2 : (Fintype.equivFin α (f a) : ℕ) ≠ Fintype.equivFin α a := by
      intro h3
      exact hne a ((Fintype.equivFin α).injective (Fin.ext h3))
    omega
  · rintro ⟨b, hb, rfl⟩
    rw [hf b]
    exact hb.le

theorem prod_eq_prod_involutionPairReps (f : α → α) (hf : ∀ a, f (f a) = a) (hne : ∀ a, f a ≠ a) (g : α → M) :
    ∏ a, g a = ∏ a ∈ involutionPairReps f, (g a * g (f a)) := by
  classical
  rw [prod_mul_distrib, ← prod_filter_mul_prod_filter_not univ
    (fun a => (Fintype.equivFin α a : ℕ) < Fintype.equivFin α (f a)), filter_not_eq_image_involutionPairReps f hf hne,
    prod_image]
  · rfl
  · intro x _ y _ h
    simpa [hf] using congrArg f h

theorem two_mul_card_involutionPairReps (f : α → α) (hf : ∀ a, f (f a) = a) (hne : ∀ a, f a ≠ a) :
    2 * (involutionPairReps f).card = Fintype.card α := by
  classical
  have hinj : Function.Injective f := fun x y h => by simpa [hf] using congrArg f h
  have h := card_filter_add_card_filter_not (s := (univ : Finset α))
    (fun a => (Fintype.equivFin α a : ℕ) < Fintype.equivFin α (f a))
  rw [filter_not_eq_image_involutionPairReps f hf hne, card_image_of_injective _ hinj, card_univ] at h
  change (involutionPairReps f).card + (involutionPairReps f).card = _ at h
  omega

end AbsoluteGrothendieck.DegreeOnePrimeRigidity.UnitEmbeddingProducts
