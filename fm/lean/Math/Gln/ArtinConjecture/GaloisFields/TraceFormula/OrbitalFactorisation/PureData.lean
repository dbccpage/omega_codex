import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitalFactorisation.Statement
import Gln.ArtinConjecture.GaloisFields.HarmonicAnalysis.CompactGroupPolynomials.HaarProbability
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField MeasureTheory Matrix Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalOrbitalIntegrals
open ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AsaiFamilyMasses ArtinGalois.SliceCentralCharacter ArtinGalois.EllipticWhittakerLocal DworkFamily.St ArtinGalois.FieldTowers ArtinGalois.AW ArtinGalois.PW ArtinGalois.AW.Places ArtinGalois.AutomorphicHeckeAnalysis.OrbL ArtinGalois.AutomorphicHeckeAnalysis.L8
variable {k : Fld} [NumberField k] [IsCMField k] {k' L K : Fld} [NumberField K] [NumberField L] {hS : Setting k k' L K}

theorem isProbabilityMeasure_localMeasure (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (v : (places k).V) :
    IsProbabilityMeasure ((W0 T Tw n gc).hμ v) := by
  have h := ArtinGaloisProofs.CompactGroupHaarGrading.haar_exists n ((places k).split v)
  show IsProbabilityMeasure (if h : ∃ μ : Measure (grp n ((places k).split v)),
    IsProbabilityMeasure μ ∧ μ.IsMulLeftInvariant then h.choose else 0)
  rw [dif_pos h]; exact h.choose_spec.1

theorem int_one {α : Type*} [MeasurableSpace α] (ν : Measure α) (h : IsProbabilityMeasure ν) :
    ∫ _ : α, (1 : ℂ) ∂ν = 1 := by simp

theorem pure_data (T : ArtinGalois.TwistedNonvanishingTowers₂.Twist k k' L K hS) (Tw : Tower2 k) (n : ℕ) (gc : ArtinGalois.TwistedNonvanishingTowers₂.GoodnessConstants) (g : GlobalChoices k)
    (i : ArtinGalois.PW.Fam Tw) (f : ∀ v : (places k).V, grp n ((places k).split v) → ℂ) (Φf : RamanujanSelberg.G k (2 * n + 1) → ℂ)
    (Φs : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qs v h).x.K → ℂ)
    (Φi : ∀ v h, Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) (g.Qi v h).x.K → ℂ)
    (hP : IsUniformPureDatum T Tw n gc g i f Φf Φs Φi) (hS1 : ∀ v ∈ (W0 T Tw n gc).S, ∀ y, f v y = 1) :
    ∃ (Ω : (places k).V → Type) (mΩ : ∀ v, MeasurableSpace (Ω v))
      (ν : ∀ v, Measure (Ω v)) (p : ∀ v, Ω v → grp n ((places k).split v)), (∀ v, IsProbabilityMeasure (ν v)) ∧
      (∀ v, Measurable (p v)) ∧ (∀ v, (ν v).map (p v) = (W0 T Tw n gc).hμ v) ∧
      ∀ v, LocalWhittakerValue₂ g n Φs Φi v = ∫ o, f v (p v o) ∂ν v := by
  obtain ⟨-, -, h3, h4⟩ := hP
  have hv : ∀ v, ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ν : Measure Ω) (p : Ω → grp n ((places k).split v)),
      IsProbabilityMeasure ν ∧ Measurable p ∧ ν.map p = (W0 T Tw n gc).hμ v ∧
        LocalWhittakerValue₂ g n Φs Φi v = ∫ o, f v (p o) ∂ν := by
    intro v
    by_cases hsp : (places k).split v
    · obtain ⟨ω, E, -, -, -, hE⟩ := h3 v hsp
      have := E.prob
      have hW : LocalWhittakerValue₂ g n Φs Φi v = ∫ o, E.f o ∂E.μ := by
        rw [LocalWhittakerValue₂, dif_pos hsp, E.mean]
        refine integral_congr_ae (Eventually.of_forall fun o => ?_)
        simp [(E.one o).1, (E.one o).2]
      by_cases hvS : v ∈ (W0 T Tw n gc).S
      · rw [if_pos hvS] at hE
        have := isProbabilityMeasure_localMeasure T Tw n gc v
        refine ⟨_, inferInstance, (W0 T Tw n gc).hμ v, id, inferInstance, measurable_id, Measure.map_id, ?_⟩
        rw [hW]
        have e1 : ∀ o, E.f o = 1 := fun o => (hE o).1
        simp only [e1, id]
        rw [integral_const, probReal_univ, one_smul]
        show (1 : ℂ) = ∫ o : grp n ((places k).split v), f v o ∂(W0 T Tw n gc).hμ v
        simp only [hS1 v hvS]
        exact (int_one _ (isProbabilityMeasure_localMeasure T Tw n gc v)).symm
      · rw [if_neg hvS] at hE
        obtain ⟨p, hp, hmap, hf⟩ := hE
        exact ⟨E.Ω, E.ms, E.μ, p, E.prob, hp, hmap, by
          rw [hW]; exact integral_congr_ae (Eventually.of_forall fun o => (hf o).1)⟩
    · obtain ⟨ω, E, -, -, p, hp, hmap, hf⟩ := h4 v hsp
      refine ⟨E.Ω, E.ms, E.μ, p, E.prob, hp, hmap, ?_⟩
      rw [LocalWhittakerValue₂, dif_neg hsp, E.mean]
      exact integral_congr_ae (Eventually.of_forall fun o => by simp [E.one o, (hf o).1])
  choose Ω mΩ ν p hν hp hmap hW using hv
  exact ⟨Ω, mΩ, ν, p, hν, hp, hmap, hW⟩
end ArtinGaloisProofs.LocalOrbitalIntegrals
