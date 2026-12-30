import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.FiniteFunctionalEquation
import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WeakProductsAndTheta

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

def ArePlacesDividing {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] (N : ℕ) (S : Finset (Pl F)) (S' : Finset (Pl K)) : Prop :=
  N ≠ 0 ∧ 6 * discr F ∣ N ∧ 6 * discr K ∣ N ∧ (∀ v, v ∈ S ↔ (N : 𝓞 F) ∈ v.asIdeal) ∧ ∀ w, w ∈ S' ↔ (N : 𝓞 K) ∈ w.asIdeal
def dbl {F : Type} [Field F] [NumberField F] (κ : Pl F → ℂ) (a : Sys F) : Sys F := fun u => a u + (a u).map (· * κ u)

def InducedWhittakerFunctionGrowth : Prop := ∀ (n : ℕ) (c : ℝ) (L : List CharacterEntry), c ≠ 0 → ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n) L, IsWhittakerModerateUnderCentre c (Wf volume c L f)
def QuadraticBaseChangeEulerProduct : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (T S : Finset (Pl F)) (S' : Finset (Pl K)) (κ : Pl F → ℂ) (a b : Sys F) (ι ι' : Type) [Fintype ι] [Fintype ι']
  (α : ι → Sys K) (β : ι' → Sys K) (Λ : ι → ι' → ℂ → ℂ), QuadLaw K κ T → T ⊆ S → Over S S' → (∀ w ∉ S', (a (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = ∑ i, α i w) →
  (∀ w ∉ S', (b (w.under (𝓞 F))).map (· ^ w.asIdeal.inertiaDeg (𝓞 F)) = ∑ j, β j w) → (∀ i j, IsEuler S' (fun w => eulerFactorPolynomial (ten (α i w) (β j w))) (Λ i j)) →
  IsEuler S (fun u => eulerFactorPolynomial (ten (dbl κ a u) (b u))) fun s => ∏ i, ∏ j, Λ i j s
def CompletedLFunctionZerosViaCM : Prop := LiftsAndProducts → PrimeBaseChange → ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [AdeleTopologyProperties F] [Field K] [NumberField K] [Algebra F K] [IsTotallyComplex K] [IsCMField K] [IsGalois F K] [AdeleTopologyProperties K]
  (A : UniformInfinitePlaces F ℝ (F →+* ℂ)) (A' : UniformInfinitePlaces K ℂ (InfinitePlace K)) (μ' : Measure ℂ) Φ π P T η κ N (S : Finset (Pl F)) (S' : Finset (Pl K)) (c d e : Form F) ac ad ae (Λ za Le : ℂ → ℂ), Module.finrank F K = 2 → IsSelfDualMeasure μ' → ComplexPlaceParameterProperties A' μ' Φ → PP A volume Φ π P → Top P →
  IsOddCharacterWithParameters T η κ → QuadLaw K κ T → T ⊆ S → ArePlacesDividing N S S' → Par c S ac → Par d S ad → Par e S ae → e.IsTemperedAtAlmostAllPlaces → Differentiable ℂ Λ → Differentiable ℂ za →
  IsEuler S (fun u => eulerFactorPolynomial (ten (dbl κ (fun u => ten (ac u) (ad u)) u) (ae u))) Le → (∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Λ s = za s * Le s) → ∀ s₁ : ℂ, 1 / 2 ≤ s₁.re →
  ((∑ τ, (tR (tR (P c τ) (P d τ)) (P e τ)).count (0, -s₁) : ℕ) : ℕ∞) ≤ analyticOrderAt Λ s₁
def St_ent : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (ν : Measure (GL (Fin m) ℝ)) (h0 : 0 < m) φ hφ (S : Finset (Pl k)) M b κ' (sh : G k (m + 1) → ℂ) a₁ b₁ ZA ZB β L
  (R : (k →+* ℂ) → List (ℤ × ℂ)) (p : (k →+* ℂ) → Multiset (ℤ × ℂ)) Λ Λ', NuK ν → ZetaIntegralFiniteParts₃ A ν h0 φ hφ S M b κ' sh a₁ b₁ ZA ZB → IsEntireWithFunctionalEquation (m := m) β L ZA ZB Λ → IsEntireFiniteOrderInStrips Λ' → (∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Λ' s = ZB s) →
  (∀ τ, 2 * (R τ).length = m + 1 ∧ IsSignSymmetricList (R τ : Multiset (ℤ × ℂ)) ∧ (L τ).length = m ∧ (β τ : Multiset CharacterEntry).map (fun x => (x.1 % 2, x.2)) = (pR (R τ)).bind fun z => {(0, z), (1, z)}) →
  (∀ τ, pR (p τ) = (L τ : Multiset CharacterEntry).map Prod.snd ∧ IsSignSymmetricList (p τ) ∧ ∀ x ∈ p τ, |x.2.re| < 1 / 2) →
  (∀ τ, ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := m) (L τ), IsWeightedSquareIntegrable volume ν (Wf volume (-1) (L τ) f) ∧ IsWeightedSquareIntegrable volume ν fun g => Wf volume (-1) (L τ) f (wl m * transposeInverse₃ g)) →
  (∀ s : ℂ, 1 / 2 ≤ s.re → analyticOrderAt (rg (∑ τ, lR (tR (R τ) (p τ)))) s ≤ analyticOrderAt Λ s) → (∀ s : ℂ, 1 / 2 ≤ s.re → analyticOrderAt (rg (∑ τ, lR (dualParameter (tR (R τ) (p τ))))) s ≤ analyticOrderAt Λ' s) →
  ∀ v (F : (k →+* ℂ) → GL (Fin m) ℝ → ℂ) (f₀ : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ), IsFormWithFactoredWhittaker A ⟨m, h0, φ, hφ⟩ S M b κ' v (fun τ => Wf volume (-1) (L τ) (F τ)) → (∀ τ, F τ ∈ NormalisedPrincipalSeries (L τ)) → (∀ τ, f₀ τ ∈ NormalisedPrincipalSeries (bL (R τ))) → ∃ (E : ℂ → ℂ) (σ : ℝ), IsEntireFiniteOrderInStrips E ∧ ∀ s : ℂ, σ < s.re →
    zt (-1) (rs (WhittakerProduct₂ (fun τ => Wf volume 1 (bL (R τ)) (f₀ τ)) sh) a₁) v s = E s ∧ zt 1 (rs (du (WhittakerProduct₂ (fun τ => Wf volume 1 (bL (R τ)) (f₀ τ)) sh)) b₁) (v ∘ transposeInverse₃) s = E (-s)

end GeneralLinearForms.ArchimedeanConverse
