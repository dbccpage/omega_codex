import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.UnipotentTranslation
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Topology Filter
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.EllipticWhittakerLocal
open LocalCorrespondence (lf)

section loc
variable {x : LocalCorrespondence.LF}
def MirabolicSet (n : ℕ) : Set (x.G n) := {g | ∀ i j : Fin n, i.val + 1 = n → g.val i j = if i = j then 1 else 0}
def UTs (n : ℕ) : Set (x.G n) := {u | u.val.BlockTriangular id ∧ ∀ i, u.val i i = 1}
def superdiagonalCharacterValue (ψ : AddChar x.K Circle) {n : ℕ} (g : x.G n) : ℂ :=
  (ψ (∑ i : Fin n, ∑ j : Fin n, if i.val + 1 = j.val then g.val i j else 0) : ℂ)
def IsCompactMirabolicDatum (ψ : AddChar x.K Circle) {n : ℕ} (V₀ : Set (Matrix (Fin n) (Fin n) x.K)) (P0 : Subgroup (x.G n))
    (ψ0 : x.G n → ℂ) : Prop :=
  IsCompact (P0 : Set (x.G n)) ∧ (∃ O : Set (x.G n), IsOpen O ∧ (P0 : Set (x.G n)) = O ∩ MirabolicSet n) ∧
  (∀ κ : x.G n, κ.val ∈ V₀ → κ ∈ MirabolicSet n → κ ∈ P0) ∧
  (∀ p ∈ P0, ∃ u κ : x.G n, u ∈ UTs n ∧ u ∈ P0 ∧ κ.val ∈ V₀ ∧ κ ∈ P0 ∧ p = u * κ) ∧
  Continuous ψ0 ∧ (∀ p ∈ P0, ∀ q ∈ P0, ψ0 (p * q) = ψ0 p * ψ0 q) ∧ (∀ p ∈ P0, ‖ψ0 p‖ = 1) ∧
  (∀ u ∈ P0, u ∈ UTs n → ψ0 u = superdiagonalCharacterValue ψ u) ∧ (∀ κ ∈ P0, κ.val ∈ V₀ → ψ0 κ = 1) ∧
  ∀ f : x.G n → ℂ, (∀ u ∈ UTs n, ∀ g, f (u * g) = (superdiagonalCharacterValue ψ u)⁻¹ * f g) → (∀ g, ∀ p ∈ P0, f (g * p) = (ψ0 p)⁻¹ * f g) →
    ∀ m ∈ MirabolicSet n, f m ≠ 0 → ∃ u ∈ UTs n, ∃ p ∈ P0, m = u * p
def IsHaarProbabilityOnSubgroup {n : ℕ} (P0 : Subgroup (x.G n)) (μ0 : Measure (x.G n)) : Prop :=
  IsProbabilityMeasure μ0 ∧ μ0 (P0 : Set (x.G n))ᶜ = 0 ∧ (∀ p ∈ P0, μ0.map (fun g => p * g) = μ0) ∧
    μ0.map (fun g => g⁻¹) = μ0
def characterAverageSubgroup {n : ℕ} (μ0 : Measure (x.G n)) (ψ0 : x.G n → ℂ) (W : x.G n → ℂ) (g : x.G n) : ℂ :=
  ∫ p, ψ0 p * W (g * p) ∂μ0
def characterAverageAdjoint {n : ℕ} (μ0 : Measure (x.G n)) (ψ0 : x.G n → ℂ) (h : x.G n → ℂ) (g : x.G n) : ℂ :=
  ∫ p, (ψ0 p)⁻¹ * h (g * p) ∂μ0
def characterAverageTwoVariables {n : ℕ} (μ0 : Measure (x.G n)) (ψ1 ψ2 : x.G n → ℂ) (K2 : x.G n → x.G n → ℂ) (c₁ c₂ : x.G n) : ℂ :=
  characterAverageSubgroup μ0 ψ1 (fun a₁ => characterAverageSubgroup μ0 ψ2 (fun a₂ => K2 a₁ a₂) c₂) c₁
end loc

def CompactMirabolicDatumExists : Prop := ∀ (x : LocalCorrespondence.LF) (ψ : AddChar x.K Circle), Continuous ψ → ψ ≠ 1 → ∀ (r' : ℕ)
  (V : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K)), V ∈ 𝓝 1 → IsCompact V → (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) →
  ∃ (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K)) (P0 : Subgroup (x.G (r' + 1))) (ψ0 : x.G (r' + 1) → ℂ),
    V₀ ⊆ V ∧ V₀ ∈ 𝓝 1 ∧ IsCompact V₀ ∧ (∀ p ∈ V₀, ∀ q ∈ V₀, p * q ∈ V₀) ∧ IsCompactMirabolicDatum ψ V₀ P0 ψ0 ∧
    IsCompactMirabolicDatum ψ⁻¹ V₀ P0 (fun g => (ψ0 g)⁻¹)

def SpecialVectorNormalisation : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (r' : ℕ) (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K))
  (P0 : Subgroup (x.G (r' + 1))) (ψ0 : x.G (r' + 1) → ℂ), IsCompactMirabolicDatum D.ψ V₀ P0 ψ0 →
  ∀ (σ : LocalCorrespondence.Irr x (r' + 1)), ∀ W ∈ σ.Wh D.ψ⁻¹, (∀ g, ∀ p ∈ P0, W (g * p) = (ψ0 p)⁻¹ * W g) → W 1 ≠ 0 →
    ∃ c : ℂ, c ≠ 0 ∧ SpecialD D V₀ (c • W)

def MirabolicAverageSpecial : Prop := ∀ (x : LocalCorrespondence.LF) (D : LocalCorrespondence.Ms x) (r' : ℕ) (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K))
  (P0 : Subgroup (x.G (r' + 1))) (ψ0 : x.G (r' + 1) → ℂ), IsCompactMirabolicDatum D.ψ V₀ P0 ψ0 →
  ∀ μ0 : Measure (x.G (r' + 1)), IsHaarProbabilityOnSubgroup P0 μ0 → ∀ σ : LocalCorrespondence.Irr x (r' + 1), σ.Generic → ∀ W ∈ σ.Wh D.ψ⁻¹,
    characterAverageSubgroup μ0 ψ0 W = 0 ∨ ∃ (C : ℂ) (W' : x.G (r' + 1) → ℂ), W' ∈ σ.Wh D.ψ⁻¹ ∧ SpecialD D V₀ W' ∧ characterAverageSubgroup μ0 ψ0 W = C • W'
def MirabolicAverageOfNormalisation : Prop := SpecialVectorNormalisation → MirabolicAverageSpecial

def MirabolicKernelSpecialSplit : Prop := ∀ (x : LocalCorrespondence.LF) (D₁ D₂ : LocalCorrespondence.Ms x) (r' : ℕ) (V₀ : Set (Matrix (Fin (r' + 1)) (Fin (r' + 1)) x.K))
  (P0 : Subgroup (x.G (r' + 1))) (ψ1 ψ2 : x.G (r' + 1) → ℂ), IsCompactMirabolicDatum D₁.ψ V₀ P0 ψ1 → IsCompactMirabolicDatum D₂.ψ V₀ P0 ψ2 →
  ∀ μ0 : Measure (x.G (r' + 1)), IsHaarProbabilityOnSubgroup P0 μ0 → ∀ σ₁ σ₂ : LocalCorrespondence.Irr x (r' + 1), σ₁.Generic → σ₂.Generic →
  ∀ K2 : x.G (r' + 1) → x.G (r' + 1) → ℂ, (∀ c₂, (fun c₁ => K2 c₁ c₂) ∈ σ₁.Wh D₁.ψ⁻¹) →
    (∀ c₁, (fun c₂ => K2 c₁ c₂) ∈ σ₂.Wh D₂.ψ⁻¹) →
    (∃ U₁ U₂ : Subgroup (x.G (r' + 1)), IsOpen (U₁ : Set (x.G (r' + 1))) ∧ IsOpen (U₂ : Set (x.G (r' + 1))) ∧
      ∀ c₁ c₂, ∀ p₁ ∈ U₁, ∀ p₂ ∈ U₂, K2 (c₁ * p₁) (c₂ * p₂) = K2 c₁ c₂) →
    (∀ c₁ c₂, characterAverageTwoVariables μ0 ψ1 ψ2 K2 c₁ c₂ = 0) ∨ ∃ (C : ℂ) (W₁ W₂ : x.G (r' + 1) → ℂ), W₁ ∈ σ₁.Wh D₁.ψ⁻¹ ∧
      W₂ ∈ σ₂.Wh D₂.ψ⁻¹ ∧ SpecialD D₁ V₀ W₁ ∧ SpecialD D₂ V₀ W₂ ∧ ∀ c₁ c₂, characterAverageTwoVariables μ0 ψ1 ψ2 K2 c₁ c₂ = C * W₁ c₁ * W₂ c₂
def MirabolicKernelOfNormalisation : Prop := SpecialVectorNormalisation → MirabolicKernelSpecialSplit

def LocAdjP : Prop := ∀ (x : LocalCorrespondence.LF) (ψ : AddChar x.K Circle) (n : ℕ) (V₀ : Set (Matrix (Fin n) (Fin n) x.K))
  (P0 : Subgroup (x.G n)) (ψ0 : x.G n → ℂ), IsCompactMirabolicDatum ψ V₀ P0 ψ0 →
  ∀ μ0 : Measure (x.G n), IsHaarProbabilityOnSubgroup P0 μ0 → ∀ μ : Measure (x.G n), μ.IsHaarMeasure → μ.IsMulRightInvariant →
  ∀ h W : x.G n → ℂ, IsLocallyConstant h → HasCompactSupport h → IsLocallyConstant W →
    ∫ g, characterAverageAdjoint μ0 ψ0 h g * W g ∂μ = ∫ g, h g * characterAverageSubgroup μ0 ψ0 W g ∂μ

def RightAvg : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j : ℕ, ∀ (Sg T : Finset (RamanujanSelberg.Pl k)) (h₀ : RamanujanSelberg.G k r → ℂ) (w : T)
  (V₀ : Set (Matrix (Fin r) (Fin r) (lf w.1).K)) (P0 : Subgroup ((lf w.1).G r)) (ψ0 : (lf w.1).G r → ℂ)
  (μ0 : Measure ((lf w.1).G r)) (h : GT T r → ℂ),
  T ⊆ Sg → Z.Unr Sg → Measurable h₀ → (∀ w' ∈ T, ∀ y g, h₀ (g * RamanujanSelberg.finitePlaceEmbedding w' y) = h₀ g) →
  IsCompactMirabolicDatum (Z.ψl w.1) V₀ P0 ψ0 → IsHaarProbabilityOnSubgroup P0 μ0 → IsLocallyConstant h → HasCompactSupport h →
  (∀ y (κ : (lf w.1).G r), κ.val ∈ V₀ → κ ∈ P0 → h (Function.update y w (y w * κ)) = h y) →
  (∀ h' : GT T r → ℂ, IsLocallyConstant h' → HasCompactSupport h' → ∃ L B, 0 < L ∧ 0 ≤ B ∧
    Z.InPoincareClosure Sg (Z.P fun g => h₀ g * h' (prT T g)) ∧ Lev L (Z.P fun g => h₀ g * h' (prT T g)) ∧
    Z.Sob j B (Z.P fun g => h₀ g * h' (prT T g)) ∧
    ∀ g, IntegrableOn (fun u : AdelicUpperUnipotent k r => ∑' a : RationalGeneralLinear k r, ‖h₀ (u.1⁻¹ * a.1 * g) * h' (prT T (u.1⁻¹ * a.1 * g))‖) Z.DU Z.μU ∧
      ∀ u : AdelicUpperUnipotent k r, Summable fun a : RationalGeneralLinear k r => ‖h₀ (u.1⁻¹ * a.1 * g) * h' (prT T (u.1⁻¹ * a.1 * g))‖) →
  ∀ ν d ν' d', Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g * h (prT T g)) ν d →
    Z.IsWhittakerSpectralMeasure Sg (Z.P fun g => h₀ g *
      (fun y : GT T r => ∫ p, (ψ0 p)⁻¹ * h (Function.update y w (y w * p)) ∂μ0) (prT T g)) ν' d' →
    ∀ F : Dat k → ℂ, IsBoundedMeasurable₃ F → ∫ x, F x * d' x ∂ν' = ∫ x, F x * d x ∂ν
def NRightAvg : Prop := SMa' → RightAvg

end ArtinGalois.AutomorphicHeckeAnalysis.CompactMirabolicSubgroup
