import Gln.ArtinConjecture.GaloisFields.TraceFormula.SplitOrbitalIntegrals.ColumnMove
import Gln.ArtinConjecture.GaloisFields.TraceFormula.ColumnMove.UnipotentGluing
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.ColumnReductionJoin
open ArtinGalois.EllipticWhittakerLocal LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal.QS

theorem join3 : XRedC3 := by
  intro F k _ _ _ _ _ hCM hCI hF hMI hO hOJ G Q n r j h1 h2 h3 h4 h5 hN
  obtain ⟨e, he⟩ := hF G Q n r j h1 h2 h3 h4 h5 hN
  refine ⟨e, fun ω Φ hΦ η hη1 hη2 g₁ g₂ h => ?_⟩
  obtain ⟨hI1, hI2⟩ := hMI hO hOJ G Q n r j h1 h2 h3 h4 h5 hN ω Φ hΦ η hη1 hη2 g₁ g₂ h
  have ha : 0 < j - 1 + r - n + 1 := Nat.succ_pos _
  rw [ArtinGaloisProofs.ColumnReduction.split Q _ _ h _ hI1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hI2] with U₀ hU₀
  have hI2' : Integrable (fun x : MixedParameterSpace Q n r j × (Fin (j - 1 + r - n + 1) → Q.x.K) =>
      MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U₀) x.1 *
        ColumnMoveWeight Q n r j h η g₁.val g₂.val U₀ (lastRow Q x.1.1) (firstColumn Q x.1.2.2.1.2) (firstColumn Q x.1.2.2.2.2) x.2)
      ((MixedParameterMeasure Q n r j).prod (Measure.pi fun _ => Q.splitQuotientMeasure)) := by
    have := hCI G Q n r j h1 h2 h3 h4 h5 Φ g₁.val g₂.val h U₀
      (fun c z₁ z₂ => SR Q n r j η g₁.val g₂.val (extendByColumn Q h U₀ c) z₁ z₂ *
        conj (if hc : 0 < j - 1 + r - n + 1 then (Q.D.ψ (c ⟨j - 1 + r - n, by omega⟩) : ℂ) else 1)) hU₀
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [ColumnMoveWeight]
    ring
  have step : ∀ c, (∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByColumn Q h U₀ c) q *
      SR Q n r j η g₁.val g₂.val (extendByColumn Q h U₀ c) (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) ∂MixedParameterMeasure Q n r j) *
        conj (Q.splitUnipotentCharacter (extendByColumn Q h U₀ c)) = conj (Q.splitUnipotentCharacter U₀) * ∫ q, MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U₀) q *
      ColumnMoveWeight Q n r j h η g₁.val g₂.val U₀ (lastRow Q q.1) (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) c ∂MixedParameterMeasure Q n r j := by
    intro c
    rw [hCM G Q n r j h1 h2 h3 h4 h5 Φ g₁.val g₂.val h U₀ c
      (fun z₁ z₂ => SR Q n r j η g₁.val g₂.val (extendByColumn Q h U₀ c) z₁ z₂)]
    rw [ArtinGaloisProofs.ColumnReduction.unitriangularChar_glue Q (j - 1 + r - n) _ h U₀ c, map_mul, ← integral_mul_const, ← integral_const_mul]
    congr 1
    funext q
    simp only [ColumnMoveWeight, dif_pos ha]
    ring
  simp_rw [step]
  rw [integral_const_mul]
  have hsw := integral_integral_swap (f := fun q c => MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U₀) q *
      ColumnMoveWeight Q n r j h η g₁.val g₂.val U₀ (lastRow Q q.1) (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) c) hI2'
  rw [← hsw]
  have h3' : ∀ q, (∫ c, MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U₀) q *
      ColumnMoveWeight Q n r j h η g₁.val g₂.val U₀ (lastRow Q q.1) (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2) c ∂Measure.pi fun _ => Q.splitQuotientMeasure) =
      ((‖(2 : Q.x.K) * Q.dv‖ ^ ((e : ℝ) - (j + r - n : ℕ) / 2) : ℝ) : ℂ) * (MixedIntegrand Q n r j Φ g₁.val g₂.val (extendByZeroColumn Q h U₀) q *
        SL Q n r j η g₁.val g₂.val U₀ (lastRow Q q.1) (firstColumn Q q.2.2.1.2) (firstColumn Q q.2.2.2.2)) := by
    intro q
    rw [integral_const_mul, he η hη1 hη2 g₁ g₂ h U₀]
    ring
  simp_rw [h3']
  rw [integral_const_mul]
  ring

end ArtinGaloisProofs.ColumnReductionJoin

theorem ArtinGalois.EllipticWhittakerLocal.xRedC3_holds : ArtinGalois.EllipticWhittakerLocal.XRedC3 := ArtinGaloisProofs.ColumnReductionJoin.join3
