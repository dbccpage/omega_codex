import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerProducts

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

def Cta (ε : ℝ) (a : GL (Fin m) ℝ → ℂ) : Prop := Continuous a ∧ a 1 = 1 ∧ (∀ u h, Uni u → a (u * h) = ek ((1 : ℝ) * sup 0 u) * a h) ∧
  ∀ h, a h ≠ 0 → ∃ u σ, ∃ t : ℝ, Uni u ∧ (∀ i j, ‖(σ.val - 1) i j‖ ≤ ε) ∧ h = u * σ ∧ 0 ≤ t ∧ a σ = t
structure TestFamilyConditions (β : (k →+* ℂ) → List CharacterEntry) (𝒢 : Set ((k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ)) : Prop where
  len : ∀ τ, (β τ).length = m + 1
  wc : ∀ w ∈ 𝒢, ∀ τ, IsWhittakerModerateUnderCentre 1 (w τ) ∧ GG volume (MonoidHom.id _) (β τ) (w τ)
  cut : ∀ ε : ℝ, 0 < ε → ∃ w ∈ 𝒢, ∃ a : (k →+* ℂ) → GL (Fin m) ℝ → ℂ, ∀ τ, Cta ε (a τ) ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ h, w τ (up m.le_succ h) = c * a τ h
  existsRestrictionEq : ∀ ε : ℝ, 0 < ε → ∃ w ∈ 𝒢, ∃ a : (k →+* ℂ) → GL (Fin m) ℝ → ℂ, ∀ τ, Cta ε (a τ) ∧ ∃ c : ℂ, c ≠ 0 ∧ ∀ h, dl (w τ) (up m.le_succ h) = c * conj (a τ h)
section
variable [IsTotallyReal k] [AdeleTopologyProperties k]
def FEg (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (f : Form k) (S : Finset (Pl k)) (M : (Ad k)ˣ) (b : Sys k) (κ' : G k f.n → ℂ) (sh : G k (f.n + 1) → ℂ) (a₁ b₁ : G k f.n → ℂ)
    (𝒢 : Set ((k →+* ℂ) → GL (Fin (f.n + 1)) ℝ → ℂ)) : Prop := ∀ w ∈ 𝒢, ∀ v W', IsFormWithFactoredWhittaker A f S M b κ' v W' → ∃ (E : ℂ → ℂ) (σ : ℝ), IsEntireBoundedInStrips E ∧ ∀ s : ℂ, σ < s.re →
  E s = zt (-1) (rs (WhittakerProduct₂ w sh) a₁) v (s - 1 / 2) ∧ E (1 - s) = zt 1 (rs (du (WhittakerProduct₂ w sh)) b₁) (v ∘ transposeInverse₃) (s - 1 / 2)
def IsEntireWithFunctionalEquation (β L : (k →+* ℂ) → List CharacterEntry) (ZA ZB Λ : ℂ → ℂ) : Prop := IsEntireFiniteOrderInStrips Λ ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Λ s = ZA s ∧
  Λ (1 - s) * ∏ τ, (characterSignPow ℝ (m + 1) (L τ) * GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s)) = (∏ τ, GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums (β τ) (L τ)) (1 - s)) * ZB s
end

def CutoffWhittakerIntegral : Prop := ∀ (m : ℕ) (ν : Measure (GL (Fin m) ℝ)), NuK ν → ∀ (W' : GL (Fin m) ℝ → ℂ) (s₁ : ℂ), Continuous W' → (∀ u h, Uni u → W' (u * h) = ek ((-1 : ℝ) * sup 0 u) * W' h) → W' 1 ≠ 0 → ∃ ε : ℝ, 0 < ε ∧
  ∀ a, Cta ε a → (∀ s, INi volume ν fun h => a h * W' h * mp h.val.det s) ∧ Differentiable ℂ (fun s => UnipotentQuotientIntegral₄ volume ν fun h => a h * W' h * mp h.val.det s) ∧
    (∃ C : ℝ, ∀ s, ‖UnipotentQuotientIntegral₄ volume ν fun h => a h * W' h * mp h.val.det s‖ ≤ C * Real.exp (C * ‖s‖)) ∧ UnipotentQuotientIntegral₄ volume ν (fun h => a h * W' h * mp h.val.det s₁) ≠ 0
def FinitePartFunctionalEquation : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (ν : Measure (GL (Fin m) ℝ)) (h0 : 0 < m) φ hφ (S : Finset (Pl k)) M b κ' (sh : G k (m + 1) → ℂ) a₁ b₁ ZA ZB β L 𝒢
  (𝒰 : Submodule ℂ (AdelicBoundedContinuous k m)), NuK ν → ZetaIntegralFiniteParts₃ A ν h0 φ hφ S M b κ' sh a₁ b₁ ZA ZB → TestFamilyConditions β 𝒢 → FEg A ⟨m, h0, φ, hφ⟩ S M b κ' sh a₁ b₁ 𝒢 → (∀ τ, (L τ).length = m) → IsClosedInvariantFormSpace ⟨m, h0, φ, hφ⟩ M 𝒰 → (∀ v ∈ 𝒰, ∀ u ∉ S, Sat u v (b u)) →
  MdK A L 𝒰 κ' → ∃ Λ Λ', IsEntireWithFunctionalEquation (m := m) β L ZA ZB Λ ∧ IsEntireFiniteOrderInStrips Λ' ∧ ∃ σ : ℝ, ∀ s : ℂ, σ < s.re → Λ' s = ZB s
def GammaQuotientOfSymmetricExponents : Prop := ∀ (R : List (ℤ × ℂ)) (β X : List CharacterEntry), IsSignSymmetricList (R : Multiset (ℤ × ℂ)) → (β : Multiset CharacterEntry).map (fun x => (x.1 % 2, x.2)) = (pR R).bind (fun p => {(0, p), (1, p)}) →
  ∀ s, GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums (bL R) X) s * GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums β X) s = GaussianGammaProductLeft ℝ (ArchimedeanWhittaker.entrySums β X) s * GaussianGammaProductRight ℝ (ArchimedeanWhittaker.entrySums (bL R) X) s
def EntireContinuationOfFiniteOrder : Prop := ∀ (μ μ' : Multiset ℂ) (Λ Λ' U : ℂ → ℂ), IsEntireFiniteOrderInStrips Λ → IsEntireFiniteOrderInStrips Λ' → Differentiable ℂ U → (∀ s, U s ≠ 0) → (∀ s, Λ s * rg μ' (1 - s) = U s * Λ' (1 - s) * rg μ s) →
  (∀ s : ℂ, 1 / 2 ≤ s.re → analyticOrderAt (rg μ) s ≤ analyticOrderAt Λ s) → (∀ s : ℂ, 1 / 2 ≤ s.re → analyticOrderAt (rg μ') s ≤ analyticOrderAt Λ' s) → ∃ Q, IsEntireFiniteOrderInStrips Q ∧ ∀ s, Λ s = Q s * rg μ s
end GeneralLinearForms.ArchimedeanConverse
