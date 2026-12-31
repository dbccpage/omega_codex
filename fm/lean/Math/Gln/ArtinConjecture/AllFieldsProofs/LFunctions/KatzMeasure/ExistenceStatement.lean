import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzUniqueness.Statement
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.KroneckerClass
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.KatzMeasure.PartialFourierDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open NumberField IsDedekindDomain Filter
open scoped Classical
namespace ArtinAllFieldsProofs.Z.X
open ArtinAllFieldsProofs.Z

def SignedInterpolatingMeasure : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K] (S : Set (FinitePlaceType K)), IsLevel ι E ιE K S →
      ∃ (Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S)) (ε : ℤˣ), ∀ (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ),
        Cont χ → IsCrit ι E ιE χ k → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ᶠ s in far, F s = bracket ι E ιE S χ k s) ∧
          val Θ χ = ((ε : ℤ) : ℂ_[p]) * (Per ι E ιE k * ι (F 0))

theorem joinExist (h61 : SignedInterpolatingMeasure) (hpf : U.HeadProfinite) (hv : U.HeadVal) : HeadExist := by
  intro p _ ι E _ _ ιE hs K _ _ _ S hS
  obtain ⟨Θ, ε, hΘ⟩ := h61 p ι E ιE hs K S hS
  obtain ⟨h1, h2, h3⟩ := hpf K S
  refine ⟨((ε : ℤ) : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S)) * Θ, fun χ k hχ hk => ?_⟩
  obtain ⟨F, hF, hF', hv'⟩ := hΘ χ k hχ hk
  refine ⟨F, hF, hF', ?_⟩
  obtain ⟨-, hmul, -, hneg, hone, -, -⟩ := hv p (Gal K S) (Gal K S) χ hχ
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simpa using hv'
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul] at hv' ⊢
    rw [hneg, hv', neg_neg]

section facts
variable {p : ℕ} [Fact p.Prime]

def cm (j : ℂ ≃+* PadicAlgCl p) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ) (odd : p ≠ 2)
    (hcm : IsCMField E) (unr : ¬ (p : ℤ) ∣ discr E)
    (type : ∀ σ : E →+* ℂ, ComplexEmbedding.conjugate σ ∈ ({ιE} : Finset (E →+* ℂ)) ↔ σ ∉ ({ιE} : Finset (E →+* ℂ))) :
    ArtinSoluble.Z.K.CMTypeData E p :=
  ⟨odd, hcm, unr, j, {ιE}, type, 1⟩

end facts

def HeadFacts : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (j : ℂ ≃+* PadicAlgCl p) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ),
    Std ((algebraMap (PadicAlgCl p) ℂ_[p]).comp j.toRingHom) E ιE →
    ∃ (hcm : IsCMField E) (unr : ¬ (p : ℤ) ∣ discr E)
      (type : ∀ σ : E →+* ℂ, ComplexEmbedding.conjugate σ ∈ ({ιE} : Finset (E →+* ℂ)) ↔ σ ∉ ({ιE} : Finset (E →+* ℂ))),
      ∀ odd, (cm j E ιE odd hcm unr type).mixed = ∅

def HeadCocycle1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K],
      ArtinSoluble.X.Katz.Cocycle ι (Φ E ιE K) (P ι E ιE K) 1 (fun _ => Ω ι E ιE)

def InterpolatingMeasureOfCocycle : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (ι : ℂ →+* ℂ_[p]) (E : Type) [Field E] [NumberField E] (ιE : E →+* ℂ), Std ι E ιE →
    ∀ (K : Type) [Field K] [NumberField K] [Algebra E K],
      ArtinSoluble.X.Katz.Cocycle ι (Φ E ιE K) (P ι E ιE K) 1 (fun _ => Ω ι E ιE) →
      ∀ S : Set (FinitePlaceType K), IsLevel ι E ιE K S →
      ∃ (Θ : ArtinSoluble.Iwasawa (ArtinSoluble.Z.K.Witt p) (Gal K S)) (ε : ℤˣ), ∀ (χ : Gal K S →* ℂ_[p]ˣ) (k : (K →+* ℂ) → ℤ),
        Cont χ → IsCrit ι E ιE χ k → ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ᶠ s in far, F s = bracket ι E ιE S χ k s) ∧
          val Θ χ = ((ε : ℤ) : ℂ_[p]) * (Per ι E ιE k * ι (F 0))

theorem signed_interpolating_measure_of_cocycle (hc : HeadCocycle1) (ho : InterpolatingMeasureOfCocycle) : SignedInterpolatingMeasure := fun p _ ι E _ _ ιE hs K _ _ _ S hS =>
  ho p ι E ιE hs K (hc p ι E ιE hs K) S hS

end ArtinAllFieldsProofs.Z.X
