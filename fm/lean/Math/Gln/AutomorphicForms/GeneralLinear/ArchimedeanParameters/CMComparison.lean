import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.RamifiedTwist
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Uniqueness
import Gln.AutomorphicForms.GeneralLinear.WhittakerExponentBound.InducedParameters
import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.RankinSelbergConvergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanParameters
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.WhittakerExponentBound

def ComplexGammaQuotientDeterminesShifts : Prop := ∀ (T T' : Multiset ℂ) (c b : ℂ), c ≠ 0 → (∀ s : ℂ, (T.map fun p => (Gammaℂ (s + p))⁻¹).prod * (T'.map fun p => (Gammaℂ (1 - s - p))⁻¹).prod =
  c * exp (b * s) * ((T'.map fun p => (Gammaℂ (s + p))⁻¹).prod * (T.map fun p => (Gammaℂ (1 - s - p))⁻¹).prod)) → T = T'
def ComplexRealGammaQuotientComparison : Prop := ∀ (C R : Multiset CharacterEntry) (c b : ℂ), c ≠ 0 → (∀ s : ℂ, GaussianGammaProductRight ℂ C s ^ 2 * (GaussianGammaProductLeft ℝ R s * GaussianGammaProductLeft ℝ (R.map (· + (1, 0))) s) = c * exp (b * s) * (GaussianGammaProductLeft ℂ C s ^ 2 * (GaussianGammaProductRight ℝ R s * GaussianGammaProductRight ℝ (R.map (· + (1, 0))) s))) →
  R.map Prod.snd = C.map (rA ℂ) + C.map (rB ℂ)
def ShiftedMultisetSeparation : Prop := ∀ A B p : Multiset ℂ, (∀ᶠ l : ℕ in atTop, A.map (· + (l : ℂ) / 2) + B.map (· - (l : ℂ) / 2) = p.map (· + (l : ℂ) / 2) + p.map (· - (l : ℂ) / 2)) → A = p ∧ B = p
def RankOneArchimedeanLists : Prop := ∀ (k : Type) [Field k] [NumberField k] [TrivialFieldCondition k] [AdeleTopologyProperties k] (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (ι : Type) [Fintype ι] (A : UniformInfinitePlaces k 𝕜 ι) (μ : Measure 𝕜) (χ : Form k) (x : ι → CharacterEntry), IsSelfDualMeasure μ → χ.n = 1 →
  (∀ i (t : GL (Fin χ.n) 𝕜) g, χ.φ (g * jA A i t) = ch (x i) (dt t) * χ.φ g) → IsArchimedeanParameterList μ A χ fun i => [x i]
def TwistedFormSatakeParameters : Prop := ∀ (k : Type) [Field k] [NumberField k] (f χ : Form k), χ.n = 1 → ∃ g : Form k, g.n = f.n ∧ ∀ v a e, Sat v f.φ a → Sat v χ.φ {e} → Sat v g.φ (a.map (· * e))
def St_sum : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ : Measure ℝ) (μ' : Measure ℂ), IsSelfDualMeasure μ → IsSelfDualMeasure μ' → Module.finrank F K = 2 →
  ∀ (M : ℕ) (T : Finset (Pl F)) (T' : Finset (Pl K)) (η : Form F) (κ : Pl F → ℂ) (e : Form K) (b : Sys K) (Y : RealIsobaricSum F) (L' : InfinitePlace K → List CharacterEntry) (L : Fin Y.r → (F →+* ℂ) → List CharacterEntry),
  DeepCharacters.IsPlacesOverModulus M T → DeepCharacters.IsPlacesOverModulus M T' → Over T T' → Par η T (SatakeSystemBackground.ch κ) → QuadLaw K κ T → IsArchimedeanParameterList μ A η (fun _ => [(1, 0)]) → Par e T' b → (∀ v ∉ T, Y.HasIsobaricSatakeParameters v (ind K b v)) → IsArchimedeanParameterList μ' A' e L' → (∀ j, IsArchimedeanParameterList μ A (Y.f j) (L j)) →
  ∑ τ, ∑ j, (L j τ : Multiset CharacterEntry).map (fun y => y.2 + (Y.x j : ℂ)) = ∑ w, ((L' w : Multiset CharacterEntry).map (rA ℂ) + (L' w : Multiset CharacterEntry).map (rB ℂ))
structure RealPlaceParameters {F K : Type} [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [AdeleTopologyProperties K] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ : Measure ℝ) (μ' : Measure ℂ)
    (π : (F →+* ℂ) ≃ InfinitePlace K) (t : (F →+* ℂ) → ℝ) : Prop where
  inj : Function.Injective t
  ex : ∀ N : ℕ, ∃ (θ : Form F) (θ' : Form K) (κ : Pl F → ℂ), θ.n = 1 ∧ θ'.n = 1 ∧ (∀ v, Sat v θ.φ {κ v}) ∧ (∀ᶠ w in cofinite, Sat w θ'.φ {characterBaseChange K κ w}) ∧
    IsArchimedeanParameterList μ A θ (fun τ => [(0, I * ((N : ℝ) * t τ : ℝ))]) ∧ IsArchimedeanParameterList μ' A' θ' fun w => [(0, I * ((N : ℝ) * t (π.symm w) : ℝ))]
def St_pi : Prop := LiftsAndProducts → PrimeInduction → PrimeBaseChange → ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ : Measure ℝ) (μ' : Measure ℂ), IsSelfDualMeasure μ → IsSelfDualMeasure μ' → Module.finrank F K = 2 → ∃ π t, RealPlaceParameters A A' μ μ' π t
def InductionPlaceByPlaceComparison : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ : Measure ℝ) (μ' : Measure ℂ) π t, IsSelfDualMeasure μ → IsSelfDualMeasure μ' → Module.finrank F K = 2 → RealPlaceParameters A A' μ μ' π t →
  ∀ (η : Form F) (κ : Pl F → ℂ) (T₀ : Finset (Pl F)) (e : Form K) (Y : RealIsobaricSum F) (L' : InfinitePlace K → List CharacterEntry) (L : Fin Y.r → (F →+* ℂ) → List CharacterEntry), Par η T₀ (SatakeSystemBackground.ch κ) → QuadLaw K κ T₀ → IsArchimedeanParameterList μ A η (fun _ => [(1, 0)]) →
  (∀ᶠ v in cofinite, ∃ b : Sys K, (∀ w, w.under (𝓞 F) = v → Sat w e.φ (b w)) ∧ Y.HasIsobaricSatakeParameters v (ind K b v)) → IsArchimedeanParameterList μ' A' e L' → (∀ j, IsArchimedeanParameterList μ A (Y.f j) (L j)) →
  ∀ τ, ∑ j, (L j τ : Multiset CharacterEntry).map (fun y => y.2 + (Y.x j : ℂ)) = (L' (π τ) : Multiset CharacterEntry).map (rA ℂ) + (L' (π τ) : Multiset CharacterEntry).map (rB ℂ)
def ExistsCMCharacterOfWeights : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K] [AdeleTopologyProperties K] (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ' : Measure ℂ) (l : InfinitePlace K → ℤ), IsSelfDualMeasure μ' →
  ∃ χ : Form K, χ.n = 1 ∧ Eigen χ ∧ χ.IsTemperedAtAlmostAllPlaces ∧ IsArchimedeanParameterList μ' A' χ fun w => [(l w, 0)]
def RealInfinitesimalCharacterUnique : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (μ : Measure ℝ) (f : Form F) (L : (F →+* ℂ) → List CharacterEntry) (τ : F →+* ℂ) (l : Multiset ℂ), IsSelfDualMeasure μ →
  (∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e) → Eigen f → IsArchimedeanParameterList μ A f L → HasInfinitesimalCharacter τ f.φ l → l = (L τ : Multiset CharacterEntry).map Prod.snd
def St_ab : Prop := LiftsAndProducts → PrimeInduction → PrimeBaseChange → ExponentsAdd → ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K] (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ : Measure ℝ) (μ' : Measure ℂ) π t Φ, IsSelfDualMeasure μ → IsSelfDualMeasure μ' → Module.finrank F K = 2 →
  (∀ (n : ℕ) (τ : F →+* ℂ) (e : (InfinitePlace.mk τ).Completion ≃+* ℝ), (jA A τ : GL (Fin n) ℝ →* G F n) = infinitePlaceEmbedding _ e) → RealPlaceParameters A A' μ μ' π t → ComplexPlaceParameterProperties A' μ' Φ →
  ∀ (f : Form F) (D : RealIsobaricSum K) (L : (F →+* ℂ) → List CharacterEntry), Eigen f → IsArchimedeanParameterList μ A f L → (∀ᶠ w in cofinite, ∃ a, Sat (w.under (𝓞 F)) f.φ a ∧ D.HasIsobaricSatakeParameters w (a.map (· ^ w.asIdeal.inertiaDeg (𝓞 F)))) →
  D.Unitary ∧ ∀ τ, (∑ i, Φ (D.f i) (π τ)).map (rA ℂ) = (L τ : Multiset CharacterEntry).map Prod.snd ∧ (∑ i, Φ (D.f i) (π τ)).map (rB ℂ) = (L τ : Multiset CharacterEntry).map Prod.snd

end GeneralLinearForms.ArchimedeanParameters
