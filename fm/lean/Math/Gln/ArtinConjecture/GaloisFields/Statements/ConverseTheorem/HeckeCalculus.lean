import Gln.ArtinConjecture.GaloisFields.Statements.SpectralTheory.SpectralComparison
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Filter Complex MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities

variable {k : Type} [Field k] [NumberField k] {r : ℕ}

abbrev FundamentalDomainL2 (Z : Fix k r) : Type := Lp ℂ 2 (Z.μ.restrict Z.D)

def indicatorNeZero (F : Dat k → ℂ) : Dat k → ℂ := fun x => if F x = 0 then 0 else 1

def IsCalc [IsTotallyComplex k] (Z : Fix k r) (Sg : Finset (RamanujanSelberg.Pl k)) (Φ : (Dat k → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z)
    (Rop : (RamanujanSelberg.G k r → ℂ) → FundamentalDomainL2 Z →L[ℂ] FundamentalDomainL2 Z) : Prop :=
  (∀ G G', IsBoundedMeasurable₃ G → IsBoundedMeasurable₃ G' → Φ (G * G') = Φ G * Φ G') ∧
  (∀ G, IsBoundedMeasurable₃ G → Φ (star G) = star (Φ G)) ∧
  (∀ β G, IsAdelicTestFunction₂ Sg β → IsBoundedMeasurable₃ G → Commute (Rop β) (Φ G)) ∧
  (∀ (β u : RamanujanSelberg.G k r → ℂ) (hu : Z.L2 Sg u) (hv : MemLp (Z.R β u) 2 (Z.μ.restrict Z.D)), IsAdelicTestFunction₂ Sg β →
    Rop β (hu.2.2.2.toLp u) = hv.toLp (Z.R β u)) ∧
  ∀ (u u' : RamanujanSelberg.G k r → ℂ) ν d G (hu : Z.L2 Sg u) (hu' : Z.L2 Sg u'), Z.IsMixedSpectralMeasure Sg u u' ν d → IsBoundedMeasurable₃ G →
    ∫ x, G x * d x ∂ν = inner ℂ (hu'.2.2.2.toLp u') (Φ G (hu.2.2.2.toLp u))

def Calc : Prop := SpecThm → SatakeG → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ Sg : Finset (RamanujanSelberg.Pl k), ∃ Φ Rop, IsCalc Z Sg Φ Rop

def Eig : Prop := SpecThm → SatakeG → GE1 → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ)
  (F : Dat k → ℂ), IsBoundedMeasurable₃ F → (∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) →
  (∀ x, F x ≠ 0 → ∀ (f : RamanujanSelberg.G k r → ℂ) (τ : ℂ), IsSmoothAutomorphicModerateGrowth f → IsHeckeEigenfunctionAt Sg x f → f ≠ 0 →
    (∑ j, star (m j x) • Z.R (fun g => star (β j g⁻¹)) (∑ i, m i x • Z.R (β i) f)) = τ • f → τ = 0) →
  ∀ Φ Rop, IsCalc Z Sg Φ Rop → ∀ (w : RamanujanSelberg.G k r → ℂ) (hw : Z.L2 Sg w),
    ∑ i, Φ (m i) (Rop (β i) (Φ (indicatorNeZero F) (hw.2.2.2.toLp w))) = 0

def GenEig : Prop := SpecThm → SatakeG → GE1 → BilinearSpectralMeasure → Ker → ApproximateIdentityL2 → ForallCMFieldData fun k _ _ _ r Z =>
  ∀ (Sg : Finset (RamanujanSelberg.Pl k)) (n : ℕ) (m : Fin n → Dat k → ℂ) (β : Fin n → RamanujanSelberg.G k r → ℂ)
  (F : Dat k → ℂ), IsBoundedMeasurable₃ F → (∀ i, IsBoundedMeasurable₃ (m i) ∧ IsAdelicTestFunction₂ Sg (β i)) →
  ∀ Φ Rop, IsCalc Z Sg Φ Rop → ∀ (w : RamanujanSelberg.G k r → ℂ) (hw : Z.L2 Sg w),
    ∑ i, Φ (m i) (Rop (β i) (Φ (indicatorNeZero F) (hw.2.2.2.toLp w))) ≠ 0 →
    ∃ x, F x ≠ 0 ∧ ∃ (f : RamanujanSelberg.G k r → ℂ) (τ : ℂ), IsSmoothAutomorphicModerateGrowth f ∧ IsHeckeEigenfunctionAt Sg x f ∧ f ≠ 0 ∧
      (∑ j, star (m j x) • Z.R (fun g => star (β j g⁻¹)) (∑ i, m i x • Z.R (β i) f)) = τ • f ∧ τ ≠ 0

def HeckeCalculusInput : Prop := Calc
def J : Prop := HeckeCalculusInput → ArtinGalois.BaseChangeLemmaOfInputs.CKey
end ArtinGalois.AutomorphicHeckeAnalysis.HeckeFunctionalCalculus
