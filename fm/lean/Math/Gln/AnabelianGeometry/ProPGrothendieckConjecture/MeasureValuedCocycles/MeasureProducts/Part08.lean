import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem ps_aux {P R X : Type} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [AddCommGroup R] [TopologicalSpace X] {Φ : P → R}
    (hΦ : IsLocallyConstant Φ) (j : ℕ) (k : Fin j → X → P) (hk : ∀ i, Continuous (k i)) (g : X → P) (hg : Continuous g) :
    IsLocallyConstant fun z => IteratedDifference₃ (List.ofFn fun i => k i z) Φ (g z) := by
  induction j generalizing g with
  | zero => exact hΦ.comp_continuous hg
  | succ j ih =>
    simp only [List.ofFn_succ]
    exact (ih _ (fun i => hk i.succ) _ (hg.mul (hk 0))).sub (ih _ (fun i => hk i.succ) _ hg)

theorem measure_product_lemma_eight : PS := by
  intro p _ P _ _ _ A R _ j Φ hΦ
  refine ps_aux hΦ j (fun i (t : Fin j → ℤ_[p]) => A.Y (t i) 1) (fun i => ?_) _ continuous_const
  unfold FreePair₂.Y
  fun_prop
end ProPGrothendieck.MeasureValuedCocycles
