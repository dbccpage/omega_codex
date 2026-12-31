import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Topology Complex MeasureTheory Matrix
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] {r : ℕ}
def jJ (p : InfinitePlace k) (cj : Bool) : GL (Fin r) ℂ →* RamanujanSelberg.G k r :=
  if cj then (complexPlaceInclusion₂ p).comp (GeneralLinearGroup.map (starRingEnd ℂ)) else complexPlaceInclusion₂ p
def cap (p : InfinitePlace k) (cj : Bool) (u : ℂ) (w : RamanujanSelberg.G k r → ℂ) : RamanujanSelberg.G k r → ℂ := RamanujanSelberg.capelli (jJ p cj) u w
def HasContinuousRightDerivatives (j : ℕ) (w : RamanujanSelberg.G k r → ℂ) : Prop := ∀ l : List (LieAlgebraBasisIndex k r), l.length ≤ j → Continuous (der l w) ∧
  (l.length < j → ∀ (a : LieAlgebraBasisIndex k r) g, DifferentiableAt ℝ (fun t : ℝ => der l w (g * complexPlaceInclusion₂ a.1 (Matrix.isUnit_exp ((t : ℂ) • a.X)).unit)) 0)
def Good (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (j L : ℕ) (B : ℝ) (v : RamanujanSelberg.G k r → ℂ) : Prop :=
  Z.InPoincareClosure Sg v ∧ Lev L v ∧ 0 ≤ B ∧ Z.Sob j B v
def CapReg : Prop := SpaceStableUnderDerivatives → ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j₂ : ℕ, ∀ (p : InfinitePlace k) (cj : Bool) (u : ℂ), ∃ C : ℝ, 0 ≤ C ∧
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w : RamanujanSelberg.G k r → ℂ) (L j : ℕ) (B : ℝ), Z.InPoincareClosure Sg w → Lev L w → 0 ≤ B → Z.Sob (j + j₂) B w →
    Z.InPoincareClosure Sg (cap p cj u w) ∧ Lev L (cap p cj u w) ∧ Z.Sob j (C * B) (cap p cj u w)
def CapelliIntegrationByParts : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j₃ : ℕ, ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (p : InfinitePlace k) (cj : Bool) (u : ℂ)
  (α : RamanujanSelberg.G k r → ℂ), IsAdelicTestFunction₂ Sg α → ∃ β, IsAdelicTestFunction₂ Sg β ∧ ∀ f, HasContinuousRightDerivatives j₃ f → Continuous (cap p cj u f) ∧ Z.R β f = Z.R α (cap p cj u f)
def Comp : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (α β₁ β₂ : RamanujanSelberg.G k r → ℂ) (c : ℂ), IsAdelicTestFunction₂ Sg α →
  IsAdelicTestFunction₂ Sg β₁ → IsAdelicTestFunction₂ Sg β₂ → ∃ δ, IsAdelicTestFunction₂ Sg δ ∧ ∀ φ : RamanujanSelberg.G k r → ℂ, Continuous φ →
    Z.R (fun g => star (β₁ g⁻¹)) (Z.R α φ) + c • Z.R (fun g => star (β₂ g⁻¹)) (Z.R α φ) = Z.R δ φ
def ApproximateIdentityWithVectors : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (L : ℕ), 0 < L → Z.Unr Sg →
  ∃ α κ : ℕ → RamanujanSelberg.G k r → ℂ, (∀ i, IsAdelicTestFunction₂ Sg (α i) ∧ Z.L2 Sg (κ i)) ∧ ∀ (v : RamanujanSelberg.G k r → ℂ) (B : ℝ), Good Z Sg j L B v →
    (∃ B' : ℝ, ∀ᶠ i in atTop, Good Z Sg j L B' (Z.R (α i) v)) ∧
    (∀ᶠ i in atTop, ∀ ν d ν' d', Z.IsMixedSpectralMeasure Sg v (κ i) ν d → Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) v) ν' d' → ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G →
      ∫ x, G x * d' x ∂ν' = ∫ x, G x * d x ∂ν) ∧
    ∀ ν d, Z.IsWhittakerSpectralMeasure Sg v ν d → ∀ G : Dat k → ℂ, IsBoundedMeasurable₃ G → ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ ν' d',
      Z.IsWhittakerSpectralMeasure Sg (Z.R (α i) v) ν' d' → ‖∫ x, G x * d' x ∂ν' - ∫ x, G x * d x ∂ν‖ ≤ ε
def XApprG : Prop := Appr → SMa' → BilinearSpectralMeasure → SpectralMeasureNoShiftsEmbedded → ApproximateIdentityWithVectors
section cv
variable {k' : Type} [Field k'] [NumberField k'] {r' : ℕ}
def conv (Z : Fix k' r') (γ α : RamanujanSelberg.G k' r' → ℂ) (h : RamanujanSelberg.G k' r') : ℂ := ∫ y, γ y * α (y⁻¹ * h) ∂Z.μ
end cv
def ConvolutionIsTestFunction : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (α β₁ β₂ : RamanujanSelberg.G k r → ℂ) (c : ℂ), IsAdelicTestFunction₂ Sg α →
  IsAdelicTestFunction₂ Sg β₁ → IsAdelicTestFunction₂ Sg β₂ → IsAdelicTestFunction₂ Sg (conv Z (fun g => star (β₁ g⁻¹) + c * star (β₂ g⁻¹)) α)
def IntegrationByPartsSingle : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (α F : RamanujanSelberg.G k r → ℂ) (a : LieAlgebraBasisIndex k r), IsAdelicTestFunction₂ Sg α →
  HasContinuousRightDerivatives 1 F → Z.R α (der [a] F) = Z.R (fun h => -(der [a] α h)) F
def TDL : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (α : RamanujanSelberg.G k r → ℂ) (s : List (ℂ × List (LieAlgebraBasisIndex k r))),
  IsAdelicTestFunction₂ Sg α → IsAdelicTestFunction₂ Sg (fun g => (s.map fun q => q.1 * der q.2 α g).sum)
def InHLin : Prop := ForallEmbeddedCMFieldData fun k _ _ _ r Z => ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (w₁ w₂ : RamanujanSelberg.G k r → ℂ) (c : ℂ),
  Z.InPoincareClosure Sg w₁ → Z.InPoincareClosure Sg w₂ → Z.InPoincareClosure Sg (w₁ + c • w₂)
def J : Prop := CapReg → CapelliIntegrationByParts → Comp → XApprG → ArtinGalois.BaseChangeLemmaOfInputs.ThirdSpectralMeasureComparison
end ArtinGalois.AutomorphicHeckeAnalysis.CapelliSmoothingStatements
