import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.Tensorisation
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.Hypercontractivity.ProductBasisExpansion
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.FourthMomentBound

theorem tens_fintype (V : Type) [Fintype V] [DecidableEq V] (G : V → Type) [∀ v, MeasurableSpace (G v)] (μ : ∀ v, Measure (G v))
    [∀ v, IsProbabilityMeasure (μ v)] (d : V → ℕ) (e : ∀ v, Fin (d v) → G v → ℂ) (w : ∀ v, Fin (d v) → ℂ)
    (A : V → ℝ) (Mb : ℝ) (hMb0 : 0 ≤ Mb) (he : ∀ v a, Measurable (e v a)) (hMb : ∀ v a x, ‖e v a x‖ ≤ Mb)
    (hA : ∀ v, 0 ≤ A v)
    (hL : ∀ v (β : Fin (d v) → ℂ), ∫ x, ‖∑ a, w v a * β a * e v a x‖ ^ 4 ∂μ v ≤ A v * (∑ a, ‖β a‖ ^ 2) ^ 2)
    (c : (∀ v, Fin (d v)) → ℂ) :
    ∫ x, ‖∑ a, c a * ∏ v, (w v (a v) * e v (a v) (x v))‖ ^ 4 ∂Measure.pi μ ≤
      (∏ v, A v) * (∑ a, ‖c a‖ ^ 2) ^ 2 := by
  set σ : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  have hmp := measurePreserving_piCongrLeft (α := G) μ σ
  rw [← hmp.integral_comp']
  have key : ∀ y : (∀ i, G (σ i)), (∑ a, c a * ∏ v, (w v (a v) * e v (a v) ((MeasurableEquiv.piCongrLeft G σ y) v))) =
      ∑ a', c (Equiv.piCongrLeft (fun v => Fin (d v)) σ a') * ∏ i, (w (σ i) (a' i) * e (σ i) (a' i) (y i)) := by
    intro y
    rw [← (Equiv.piCongrLeft (fun v => Fin (d v)) σ).sum_comp]
    refine Finset.sum_congr rfl fun a' _ => ?_
    congr 1
    rw [← σ.prod_comp]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Equiv.piCongrLeft_apply_apply, MeasurableEquiv.piCongrLeft_apply_apply]
  simp only [key]
  have h := tens_fin (Fintype.card V) (fun i => G (σ i)) (fun i => μ (σ i)) (fun i => d (σ i)) (fun i => e (σ i))
    (fun i => w (σ i)) (fun i => A (σ i)) Mb hMb0 (fun i => he (σ i)) (fun i => hMb (σ i)) (fun i => hA (σ i))
    (fun i => hL (σ i)) (fun a' => c (Equiv.piCongrLeft (fun v => Fin (d v)) σ a'))
  refine h.trans (le_of_eq ?_)
  rw [σ.prod_comp (fun v => A v), (Equiv.piCongrLeft (fun v => Fin (d v)) σ).sum_comp (fun a => ‖c a‖ ^ 2)]
end ArtinGaloisProofs.FourthMomentBound
