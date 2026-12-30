import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Measures.PadicContinuity

noncomputable section
namespace ProPGrothendieck.MeasureValuedCocycles
open Multiplicative NumberField

theorem padic_measure_lemma_seven_of_lemmas : PadicMeasureScalingProperty → FX := by
  intro hMS p _ B _ la Γ a σ j ha hσ
  induction j with
  | zero => intro _; rw [zero_add, Γ.one]; exact ha
  | succ j ih =>
    intro h
    have h1 := ih (Γ.anti _ h)
    rw [Γ.ker _ a h1]
    refine hMS p j (Γ.pr (j + 1) a) (la σ) (Γ.ms _ a h1) hσ fun k φ ψ hT => ?_
    rw [← Γ.cj σ _ a h1 k φ ψ hT]
    have h2 := (Γ.no (j + 1)).conj_mem a h1 σ
    have h3 := Γ.mul _ k φ _ (Γ.anti _ h) _ h2
    rw [(Γ.ker _ _ (Γ.anti _ h)).1 h, zero_add] at h3
    rw [← h3]
    congr 1
    group
end ProPGrothendieck.MeasureValuedCocycles
