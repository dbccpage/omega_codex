import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles

private theorem isLocallyConstant_fun_sub {X R : Type} [TopologicalSpace X] [AddCommGroup R] {f g : X → R} (hf : IsLocallyConstant f) (hg : IsLocallyConstant g) :
    IsLocallyConstant fun x => f x - g x := (hf.prodMk hg).comp fun z => z.1 - z.2

theorem measure_product_lemma_seven : IteratedDifferencePermutation := by
  intro P _ _ _ R _ N l l' Φ h hl hl'
  have c (k : P) (l : List P) (g : P) : IteratedDifference₃ (k :: l) Φ g = IteratedDifference₃ l Φ (g * k) - IteratedDifference₃ l Φ g := rfl
  have h1 (l : List P) : IsLocallyConstant (IteratedDifference₃ l Φ) := by
    induction l with
    | nil => exact h.1
    | cons k l ih => exact isLocallyConstant_fun_sub (ih.comp_continuous (f := fun g => g * k) (by fun_prop)) ih
  have h2 (l : List P) : ∀ g, IsLocallyConstant fun k => IteratedDifference₃ (l ++ k :: l') Φ g := by
    induction l with
    | nil => exact fun g => isLocallyConstant_fun_sub ((h1 l').comp_continuous (f := fun k => g * k) (by fun_prop)) (IsLocallyConstant.const _)
    | cons k l ih => exact fun g => isLocallyConstant_fun_sub (ih _) (ih _)
  have h3 (k k' : P) (l : List P) : ∀ g, IteratedDifference₃ (l ++ (k * k') :: l') Φ g =
      IteratedDifference₃ (l ++ k :: l') Φ g + IteratedDifference₃ (l ++ k' :: l') Φ g + IteratedDifference₃ (l ++ k :: k' :: l') Φ g := by
    induction l with
    | nil => intro g; simp only [List.nil_append, c, mul_assoc]; abel
    | cons a l ih => intro g; simp only [List.cons_append, c, ih]; abel
  refine ⟨h2 l 1, fun k hk k' hk' => ?_⟩
  rw [h3, h.2 (l ++ k :: k' :: l') (by simp; omega) ?_ 1 (one_mem _), add_zero]
  intro a ha
  simp only [List.mem_append, List.mem_cons] at ha
  rcases ha with ha | rfl | rfl | ha
  exacts [hl _ ha, hk, hk', hl' _ ha]
end ProPGrothendieck.MeasureValuedCocycles
