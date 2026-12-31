import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.HeckeTranslateVanishing

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

section
variable [IsTotallyReal k] [AdeleTopologyProperties k]
def HasLocalGodementJacquetData (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (S : Finset (Pl k)) (a : Sys k) (β : (k →+* ℂ) → List CharacterEntry) (Φ : G k n → ℂ) : Prop := AA 1 S a Φ ∧ ∀ τ, GG volume (jA A τ) (β τ) Φ
structure ConverseTheoremData₂ (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (S : Finset (Pl k)) (a : Sys k) (β : (k →+* ℂ) → List CharacterEntry) (sh : G k (m + 1) → ℂ) (a₁ b₁ : G k m → ℂ) (𝒢 : Set ((k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ))
    (u₀ : Pl k) (δ ϖ₀ : (u₀.adicCompletion k)ˣ) : Prop where
  un : IsUnramifiedCharacterOff (1 : k) S
  hs : IsSphericalWhittakerOff 1 S a sh
  wa : IsWhittakerTypeWeight S 1 a₁ ∧ a₁ 1 ≠ 0
  wb : IsWhittakerTypeWeight S (-1) b₁
  gf : TestFamilyConditions β 𝒢
  fe : ∀ h0 φ hφ M b κ', FEg A ⟨m, h0, φ, hφ⟩ S M b κ' sh a₁ b₁ 𝒢
  ty : u₀ ∈ S ∧ HasAddCharConductorMaximalIdeal u₀ δ ∧ Unif u₀ ϖ₀ ∧ ‖δ.val‖ * ‖ϖ₀.val‖ = 1 ∧ HasTypeOnDetOne u₀ δ ϖ₀ a₁ ∧ HasTypeOnDetOne u₀ δ ϖ₀ (b₁ ∘ transposeInverse₃)
def Nic (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (h0 : 0 < m) (S : Finset (Pl k)) (W : G k (m + 1) → ℂ) (a₁ b₁ : G k m → ℂ) : Prop :=
  ∀ φ hφ M (𝒰 : Submodule ℂ (AdelicBoundedContinuous k m)) L (b : Sys k) κ', (⟨m, h0, φ, hφ⟩ : Form k).IsTemperedAtAlmostAllPlaces → IsClosedInvariantFormSpace ⟨m, h0, φ, hφ⟩ M 𝒰 → (∀ v ∈ 𝒰, ∀ u ∉ S, Sat u v (b u)) → IsArchimedeanParameterList volume A ⟨m, h0, φ, hφ⟩ L → HasPrincipalSeriesWhittakerModel volume A (-1) L 𝒰 → MdK A L 𝒰 κ' →
    ∀ v ∈ 𝒰, ∀ F, WhittakerFactorisation₂ A L v κ' F → ∃ (E : ℂ → ℂ) (σ : ℝ), IsEntireFiniteOrderInStrips E ∧ ∀ s : ℂ, σ < s.re → zt (-1) (rs W a₁) v s = E s ∧ zt 1 (rs (du W) b₁) (v ∘ transposeInverse₃) s = E (-s)
end

def ConverseDataPreparation : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (S : Finset (Pl k)) (u₀ : Pl k) a β (Φ₀ : G k (m + 1) → ℂ), 2 ≤ m →
  (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → u₀ ∈ S → (S.erase u₀).Nonempty → IsUnramifiedCharacterOff (1 : k) (S.erase u₀ : Finset (Pl k)) → (∀ τ, (β τ).length = m + 1) → (∀ u ∉ S.erase u₀, ∀ z ∈ a u, (q u ^ 2)⁻¹ ≤ ‖z‖ ∧ ‖z‖ ≤ q u ^ 2) →
  HasLocalGodementJacquetData A (S.erase u₀) a β Φ₀ → ∃ sh a₁ b₁ 𝒢 δ ϖ₀, ConverseTheoremData₂ (m := m) A S a β sh a₁ b₁ 𝒢 u₀ δ ϖ₀
def ConverseDataAutomorphy : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m : ℕ) (h0 : 0 < m) (S : Finset (Pl k)) a β sh a₁ b₁ 𝒢 u₀ δ ϖ₀ u u' ϖ ϖ' p f f' P d (R : (k →+* ℂ) → List (ℤ × ℂ)), 2 ≤ m → ProductsExactOff S →
  ConverseTheoremData₂ (m := m) A S a β sh a₁ b₁ 𝒢 u₀ δ ϖ₀ → Two (m := m) S u u' ϖ ϖ' p f f' P d → (∀ τ, 2 * (R τ).length = m + 1) →
  (∀ f₀ : (k →+* ℂ) → GL (Fin (m + 1)) ℝ → ℂ, (∀ τ, f₀ τ ∈ NormalisedPrincipalSeries (bL (R τ))) → Nic A h0 S (WhittakerProduct₂ (fun τ => Wf volume 1 (bL (R τ)) (f₀ τ)) sh) a₁ b₁) →
  ∃ (shT : G k (m + 1) → ℂ) (af : G k m → ℂ), IsSphericalWhittakerOff 1 (insert u (insert u' S)) a shT ∧ IsWhittakerTypeWeight (insert u (insert u' S)) 1 af ∧ af 1 ≠ 0 ∧ Aut (insert u (insert u' S)) af (FaT R shT)
def AutomorphicFamilyModerateGrowth : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (m : ℕ) (T : Finset (Pl k)) a (shT : G k (m + 1) → ℂ) af (R : (k →+* ℂ) → List (ℤ × ℂ)), IsUnramifiedCharacterOff (1 : k) T → IsSphericalWhittakerOff 1 T a shT → (∀ τ, 2 * (R τ).length = m + 1) →
  IsWhittakerTypeWeight T 1 af → af 1 ≠ 0 → Aut T af (FaT R shT) → GodementJacquet.WeightedInvariantFamily T af (FaT R shT)
def WhittakerSpaceInclusion : Prop := ∀ (L₀ : List (ℤ × ℂ)) (z : ℂ) (j : ℕ), Sub volume (2 * (L₀.length + j)) (1 : ℝ) (bL L₀ ++ List.replicate j ((1 : ℤ), z) ++ List.replicate j ((0 : ℤ), z)) (bL (L₀ ++ List.replicate j ((0 : ℤ), z)))
def WhittakerFunctionalComparison : Prop := ∀ (n : ℕ) (L : List CharacterEntry) (c : ℕ → ℕ × ℂ) (l : (GL (Fin n) ℝ → ℂ) →ₗ[ℂ] ℂ), L.length = n → (∀ i < n, ((c i).1 : ℤ) = (L.getD i 0).1 ∧ (c i).2 = (L.getD i 0).2) → IsBoundedByDerivativesOnOrthogonal (GodementJacquet.SmoothRealPrincipalSeries n c) l →
  (∀ f ∈ GodementJacquet.SmoothRealPrincipalSeries n c, ∀ y, Uni y → l (fun x => f (x * y)) = exp (2 * Real.pi * I * (sup 0 y : ℝ)) * l f) → GodementJacquet.SmoothRealPrincipalSeries n c = NormalisedPrincipalSeries L ∧ ∃ e : ℂ, ∀ f ∈ NormalisedPrincipalSeries L, ∀ g, l (fun x => f (x * g)) = e * Wf volume 1 L f g
end GeneralLinearForms.ArchimedeanConverse
