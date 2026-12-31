import Gln.ArtinConjecture.GaloisFields.TraceFormula.LevelReduction.Constant
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option synthInstance.maxSize 2000
open MeasureTheory Matrix Filter
open scoped ENNReal ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.StepLeftSideReduction
open ArtinGalois.EllipticWhittakerLocal

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]

set_option maxHeartbeats 800000 in
theorem joint_L {G : Glob F k} (hI : SplitOrbitalIntegrable (F := F) (k := k)) (Q : QS G) (n r j : ℕ) (H : IsLevelReductionRange n r j) (hr0 : 0 < r)
    (ω : Q.x.Kˣ →* ℂˣ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (hΦ : Q.Test ω Φ)
    (η : (Fin r → Q.x.K) × (Fin r → Q.x.K) → ℂ) (h1 : IsLocallyConstant η) (h2 : HasCompactSupport η)
    (g₁ g₂ : Q.x.G r) (U : QL.Tri (j - 1 + r - n + 1) → Q.x.K) :
    Integrable (fun q : ((Fin (j - 1 - r) × Fin r → Q.x.K) × ((QL.TYd n r (j - 1) → Q.x.K) ×
        (((QL.TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K)) ×
          ((QL.TYk n r (j - 1) → Q.x.K) × (Fin r × Fin (n - (j - 1) - 1) → Q.x.K))))) ×
        ((Fin r → Q.x.K) × (Fin r → Q.x.K)) =>
      η q.2 * (Φ ((lowerUnipotentRow n r j q.2.1)⁻¹ *
        ((Q.factoredUnipotentSection n r (j - 1) q.1.1 q.1.2.1 q.1.2.2.1.1 q.1.2.2.1.2 *
          upperLeftBlockEmbed n (Q.upperLeftEmbedSplit (j - 1 + r - n + 1) r (Q.uT U) * g₁.val))⁻¹ * Q.sX n r (Q.shiftedIndicatorMatrix n r (j - 1)) *
          (Q.factoredUnipotentSection n r (j - 1) 0 0 q.1.2.2.2.1 q.1.2.2.2.2 * upperLeftBlockEmbed n g₂.val)) * lowerUnipotentRow n r j q.2.2) *
        (conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) q.1.1 q.1.2.1 q.1.2.2.1.1 q.1.2.2.1.2)) *
          Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection n r (j - 1) 0 0 q.1.2.2.2.1 q.1.2.2.2.2))))
      ((Q.FactoredOrbitalMeasure n r (j - 1)).prod (mu2 Q r)) := by
  obtain ⟨h2r, hrj, hjn, hl⟩ := H
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  have : Q.D.dx.IsAddHaarMeasure := Q.D.haar
  have : Q.splitQuotientMeasure.IsAddHaarMeasure := splitQuotientMeasure_haar' Q
  have : SigmaFinite (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) (j - 1)) := by unfold QS.FactoredOrbitalMeasure; infer_instance
  obtain ⟨V, hV, hinv⟩ := hΦ.1
  exact joint_int2 Q (Q.FactoredOrbitalMeasure (m + 1) (r' + 1) (j - 1)) (muP Q.D (r' + 1)) Φ V hV hinv
    (fun p => (Q.factoredUnipotentSection (m + 1) (r' + 1) (j - 1) p.1 p.2.1 p.2.2.1.1 p.2.2.1.2 *
          upperLeftBlockEmbed (m + 1) (Q.upperLeftEmbedSplit (j - 1 + (r' + 1) - (m + 1) + 1) (r' + 1) (Q.uT U) * g₁.val))⁻¹ *
        Q.sX (m + 1) (r' + 1) (Q.shiftedIndicatorMatrix (m + 1) (r' + 1) (j - 1)) *
          (Q.factoredUnipotentSection (m + 1) (r' + 1) (j - 1) 0 0 p.2.2.2.1 p.2.2.2.2 * upperLeftBlockEmbed (m + 1) g₂.val))
    (fun p => conj (Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection (m + 1) (r' + 1) (j - 1) p.1 p.2.1 p.2.2.1.1 p.2.2.1.2)) *
          Q.splitOrbitalSuperdiagonalCharacter (Q.factoredUnipotentSection (m + 1) (r' + 1) (j - 1) 0 0 p.2.2.2.1 p.2.2.2.2))
    (fun x => lowerUnipotentRow (m + 1) (r' + 1) j x.1) (fun x => lowerUnipotentRow (m + 1) (r' + 1) j x.2)
    ((continuous_rowUnipotent _ _ _).comp continuous_fst) ((continuous_rowUnipotent _ _ _).comp continuous_snd)
    (fun _ => isUnit_det_rowUnipotent _ _ _ hrj _) (fun _ => isUnit_det_rowUnipotent _ _ _ hrj _) η
    (h1.continuous.integrable_of_hasCompactSupport h2) h2 (fun b => by
      have ht := test_translate Q ω Φ hΦ (lowerUnipotentRow (m + 1) (r' + 1) j b.1) (lowerUnipotentRow (m + 1) (r' + 1) j b.2)
        (isUnit_det_rowUnipotent _ _ _ hrj _) (isUnit_det_rowUnipotent _ _ _ hrj _)
      have := (hI G m r' h2r Q ω _ ht (j - 1) (by omega) (by omega) g₁ g₂).1 U
      refine this.congr (Filter.Eventually.of_forall fun p => ?_)
      simp only [QS.FactoredOrbitalIntegrand]
      ring)

end ArtinGaloisProofs.StepLeftSideReduction
