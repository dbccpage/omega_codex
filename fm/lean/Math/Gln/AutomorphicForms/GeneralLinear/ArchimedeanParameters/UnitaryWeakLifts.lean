import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RealGammaFactors

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound

def WeakLiftUnitary : Prop := ∀ (k K : Type) [Field k] [NumberField k] [Field K] [NumberField K] [Algebra k K] (f : Form k) (D : RealIsobaricSum K), Eigen f →
  (∀ᶠ w in cofinite, ∃ a, Sat (w.under (𝓞 k)) f.φ a ∧ D.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 k)))) → D.Unitary
def St_vec : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (μ : Measure ℝ) (p : Form F → (F →+* ℂ) → Multiset ℂ), IsSelfDualMeasure μ →
  (∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e) →
  (∀ f g : Form F, (∀ᶠ v in cofinite, ∃ a, Sat v f.φ a ∧ Sat v g.φ a) → p f = p g) →
  (∀ S (ε : ℝ) f a l, 0 < ε → Par f S a → Lvl S ε f.φ → (∀ τ, HasInfinitesimalCharacter τ f.φ (l τ)) → p f = l) →
  ∀ f L τ, Eigen f → IsArchimedeanParameterList μ A f L → p f τ = (L τ : Multiset CharacterEntry).map Prod.snd
def QuadraticCMThetaSeriesExponents : Prop := LiftsAndProducts → PrimeInduction → PrimeBaseChange → ExponentsAdd → ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ : Measure ℝ) (μ' : Measure ℂ) π t, IsSelfDualMeasure μ → IsSelfDualMeasure μ' → Module.finrank F K = 2 →
  (∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e) → RealPlaceParameters A A' μ μ' π t →
  ∀ (χ : Form K) (l : ℕ), 0 < l → χ.n = 1 → Eigen χ → χ.IsTemperedAtAlmostAllPlaces → IsArchimedeanParameterList μ' A' χ (fun _ => [((l : ℤ), 0)]) →
  ∃ (θ : Form F) (L : (F →+* ℂ) → List CharacterEntry), IsArchimedeanParameterList μ A θ L ∧ (∀ τ, (L τ : Multiset CharacterEntry).map Prod.snd = {(l : ℂ) / 2, -(l : ℂ) / 2}) ∧
    ∀ᶠ v in cofinite, ∃ e : Pl K → ℂ, (∀ w, w.under (𝓞 F) = v → Sat w χ.φ {e w}) ∧ Sat v θ.φ (ind K (SatakeSystemBackground.ch e) v)

end GeneralLinearForms.ArchimedeanParameters
