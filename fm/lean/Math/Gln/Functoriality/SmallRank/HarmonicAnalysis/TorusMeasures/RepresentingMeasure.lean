import Gln.Functoriality.SmallRank.Statements.SatoTate.MeasureClassification
import Gln.Functoriality.SmallRank.Algebra.LaurentPolynomials.MassAndWeights
open Filter MeasureTheory Topology
open scoped Classical
noncomputable section
namespace SchurFunctorLifts
namespace TorusMeasureAssembly
variable {n : ℕ}
theorem intOn (μ : Measure (T n)) [IsFiniteMeasure μ] (Z : Set (T n)) (f : IntLaurentPolynomialRing n) :
    IntegrableOn (fun t => ‖ev t f‖) Z μ :=
  ((continuous_ev f).norm.continuousOn.integrableOn_compact isCompact_univ).mono_set (Set.subset_univ Z)
end TorusMeasureAssembly
theorem measureDeterminesStructure_of_hypotheses (hs : SymMu) (hk : KeyT) (ha : Avg) (hd : DensitySetExists) (hg : UnimodularRecurrenceVanishing₂) (hr : DifferenceOperatorsAnnihilate) (hc : DeepBasisMassDecay) (he : VanishingIntegralsImplication) :
    MeasureDeterminesStructure := by
  intro n R B _ D hn g hmu
  obtain ⟨μ, hμ⟩ := hs R B D n g hn hmu
  haveI : IsProbabilityMeasure μ := hμ.1
  obtain ⟨F, hF⟩ := hk ipF ha R B D n g hn μ hμ
  obtain ⟨Z, hZ⟩ := hd R B D n g hn μ F hμ hF
  refine he ipF R B D n g hn μ Z hμ hZ fun β => ?_
  let p : IntLaurentPolynomialRing n → ℝ := fun f => ∫ t in Z, ‖ev t f‖ ∂μ
  have h0 := hg n p (fun f => integral_nonneg fun _ => norm_nonneg _)
    (fun f f' => by
      show ∫ t in Z, ‖ev t (f + f')‖ ∂μ ≤ (∫ t in Z, ‖ev t f‖ ∂μ) + ∫ t in Z, ‖ev t f'‖ ∂μ
      rw [← integral_add (TorusMeasureAssembly.intOn μ Z f) (TorusMeasureAssembly.intOn μ Z f')]
      exact integral_mono (TorusMeasureAssembly.intOn μ Z _) ((TorusMeasureAssembly.intOn μ Z f).add (TorusMeasureAssembly.intOn μ Z f'))
        fun t => by simp only [map_add]; exact norm_add_le _ _)
    (fun f => by simp [p, map_neg, norm_neg])
    (fun w f => by simp [p, map_mul, norm_mul, norm_evalTorus_monomial])
    (fun _ => List.finRange n) g.Φ
    (fun r M => by
      have := hr R B D n g hn r
      simp only [p]; rw [this]; simp)
    (hc ipF R B D n g hn μ Z hμ hZ)
  exact h0 β
end SchurFunctorLifts
