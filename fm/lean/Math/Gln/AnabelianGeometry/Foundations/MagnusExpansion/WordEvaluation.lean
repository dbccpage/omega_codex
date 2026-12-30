import Gln.AnabelianGeometry.Foundations.MagnusExpansion.FreeGroupSymbols


namespace PadicSections
namespace MagnusFiltration

open TrivSqZeroExt
open Classical

theorem freeAlgebra_lift_eq_sum_coeff {R : Type} [CommSemiring R] {A : Type} [Semiring A] [Algebra R A]
    {X : Type} (g : X → A) (P : FreeAlgebra R X) :
    FreeAlgebra.lift R g P =
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid P).coeff.sum
        (fun w c => c • FreeMonoid.lift g w) := by
  have h : FreeAlgebra.lift R g =
      (MonoidAlgebra.lift R A (FreeMonoid X) (FreeMonoid.lift g)).comp
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := R) (X := X)).toAlgHom := by
    ext x
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid]
  rw [h, AlgHom.comp_apply, MonoidAlgebra.lift_apply]
  rfl

theorem freeAlgebra_lift_word {R : Type} [CommSemiring R] {A : Type} [Semiring A] [Algebra R A]
    {X : Type} (g : X → A) (w : FreeMonoid X) :
    FreeAlgebra.lift R g (word R w) = FreeMonoid.lift g w := by
  rw [word, map_list_prod, List.map_map, FreeMonoid.lift_apply]
  congr 1
  apply List.map_congr_left
  intro a _
  simp

theorem prod_map_inr_cons {S : Type} [CommRing S] {X : Type} (s : X → S) (a : X) (l : List X) :
    ((a :: l).map (fun j => (inr (s j) : TrivSqZeroExt S S))).prod = inr (if l = [] then s a else 0) := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.prod_cons, ih b]
    simp

theorem snd_freeMonoid_lift_inr {S : Type} [CommRing S] (s : Bool → S) (w : FreeMonoid Bool) :
    (FreeMonoid.lift (fun j => (inr (s j) : TrivSqZeroExt S S)) w).snd =
      (if w = FreeMonoid.of true then s true else 0) +
        (if w = FreeMonoid.of false then s false else 0) := by
  suffices h : ∀ l : List Bool, (FreeMonoid.lift (fun j => (inr (s j) : TrivSqZeroExt S S))
      (FreeMonoid.ofList l)).snd =
      (if FreeMonoid.ofList l = FreeMonoid.of true then s true else 0) +
        (if FreeMonoid.ofList l = FreeMonoid.of false then s false else 0) by
    have h' := h w.toList
    rwa [FreeMonoid.ofList_toList] at h'
  intro l
  rw [FreeMonoid.lift_apply, FreeMonoid.toList_ofList, ← FreeMonoid.ofList_singleton,
    ← FreeMonoid.ofList_singleton]
  simp only [EmbeddingLike.apply_eq_iff_eq]
  rcases l with _ | ⟨a, l⟩
  · simp
  · rw [prod_map_inr_cons, snd_inr]
    by_cases hl : l = []
    · subst hl; cases a <;> simp
    · simp [hl]

theorem freeMonoidWordWeight_of {X : Type} (j : X) : freeMonoidWordWeight (fun _ => 1) (FreeMonoid.of j) = 1 := by
  simp [freeMonoidWordWeight]

end MagnusFiltration
end PadicSections
