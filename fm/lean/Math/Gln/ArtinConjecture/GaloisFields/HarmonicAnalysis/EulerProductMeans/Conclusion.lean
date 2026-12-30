import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.EulerProductMeans.LocalMeanOfMoments
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate Topology
noncomputable section
namespace ArtinGaloisProofs.FactorizationOverPlaces
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.GaussianLocalMoments

section abstract
variable {B : Base} (W : TowerWithFamilies B)

theorem mean_bound_of_localMeanExpansion [∀ v, IsProbabilityMeasure (W.hμ v)] (hAx : B.toPlaces.HasBoundedNormMultiplicity) (c : Consts)
    (hn : 4 < ((W.n : ℝ) + 1) * c.ϑ) (hmom : LocalMeanExpansion W) (hcs : GaussianMomentBallBound W c) :
    ∀ M : ℝ, ∃ K, ∀ i, let ball := {a : B.P → ℂ | ∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)}
      (∀ a ∈ ball, ‖W.placewiseMean i 1 a‖ ≤ K) ∧ ∀ l, 1 ≤ l → ∀ f ∈ W.LenK i l,
        TendstoUniformlyOn (fun t a => W.meanTr i f t a) (W.placewiseMean i f) atTop ball ∧
        ∀ a ∈ ball, ∀ x ≥ (0 : ℝ), Summable (fun p => ‖sh a x p‖ ^ 2) →
          ‖W.placewiseMean i f a‖ ≤ K * W.integralLpNorm 2 f * l ^ x * Real.exp (nsq (sh a x) / 2) := by
  have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  intro M
  obtain ⟨K1, h1⟩ := mean_bounded_and_tendstoUniformlyOn W hAx c (moment_locMean_of_localMeanExpansion W hAx hϑ hn hmom) M
  obtain ⟨K2, h2⟩ := hcs M
  refine ⟨max K1 K2, fun i => ⟨fun a ha => ((h1 i).1 a ha).trans (le_max_left _ _), fun l hl f hf =>
    ⟨(h1 i).2 l hl f hf, fun a ha x hx hs => ((h2 i) l hl f hf a ha x hx hs).trans ?_⟩⟩⟩
  have h0 : 0 ≤ W.integralLpNorm 2 f * l ^ x * Real.exp (nsq (sh a x) / 2) :=
    mul_nonneg (mul_nonneg (ArtinGaloisProofs.A6Poly.compactNorm_nonneg W 2 f) (Real.rpow_nonneg (by linarith) x)) (Real.exp_pos _).le
  have := mul_le_mul_of_nonneg_right (le_max_right K1 K2) h0
  simpa only [mul_assoc] using this

end abstract

open ArtinGalois.PW DworkFamily.St ArtinGalois.FieldTowers NumberField

theorem secondCompactGroupLemmaClause_of_parts (hP : LocalHaarProbabilities) (hM : LowDegreeMomentsGaussian) (hC : LargeRankCauchySchwarzBound) : SecondCompactGroupLemmaClause := by
  intro hPl k k' L K _ _ _ _ hS T c
  obtain ⟨N₀, hN₀⟩ := hC k k' L K hS T c
  have hϑ : 0 < c.ϑ := by unfold Consts.ϑ; positivity
  obtain ⟨m, hm⟩ := exists_nat_gt (8 / c.ϑ)
  refine ⟨max N₀ m, fun Tw n gc D hB hN hle => ?_⟩
  haveI := hP k k' L K hS T Tw n gc D
  have hn : 4 < (((worldOfWeightMass T Tw n gc D).n : ℝ) + 1) * c.ϑ := by
    change 4 < ((n : ℝ) + 1) * c.ϑ
    have h1 : (m : ℝ) ≤ 2 * n + 1 := by exact_mod_cast (le_max_right N₀ m).trans (hN ▸ hle)
    have h2 : 8 < (m : ℝ) * c.ϑ := by rwa [div_lt_iff₀ hϑ] at hm
    nlinarith
  exact mean_bound_of_localMeanExpansion (worldOfWeightMass T Tw n gc D) (hPl k) c hn (hM k k' L K hS T Tw n gc D (hP k k' L K hS T Tw n gc D))
    (hN₀ Tw n gc D hB hN ((le_max_left N₀ m).trans hle))

end ArtinGaloisProofs.FactorizationOverPlaces
