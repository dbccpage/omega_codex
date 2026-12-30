import Gln.ArtinConjecture.GaloisFields.Statements.RelativeTraceFormula.WeylIntegration
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField MeasureTheory Complex Filter Topology
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGalois.AutomorphicHeckeAnalysis.L6
open ArtinGalois.AsaiFamilyMasses ArtinGalois.PW ArtinGalois.AW ArtinGalois.AW.Places DworkFamily.St ArtinGalois.FieldTowers

section defs
variable {B : Base} (W : TowerWithFamilies B)
def LocalExponentialFactor₂ (i : W.Fam) (v : B.V) (a : B.P → ℂ) (g : W.K) : ℂ :=
  exp (∑' p : {p : B.P // pl p = v}, a p * W.x i p g - (∑' p : {p : B.P // pl p = v}, a p * a (bar p)) / 2)
def LocalFactorMean (i : W.Fam) (v : B.V) (a : B.P → ℂ) : ℂ := ∫ g, LocalExponentialFactor₂ W i v a g ∂W.μK
def TruncatedProductMean (i : W.Fam) (l : ℝ) (f : W.K → ℂ) (a : B.P → ℂ) : ℂ :=
  ∫ g, f g * ∏ᶠ (v : B.V) (_ : (B.q v : ℝ) ≤ l), LocalExponentialFactor₂ W i v a g ∂W.μK
def dz {m m' : ℕ} (π : Fin m → B.Form) (ρ : Fin m' → B.Form) (z : (Fin m → ℂ) × (Fin m' → ℂ)) : B.P → ℂ :=
  ∑ j, sh (W.dat (ρ j)) (z.2 j) - ∑ a, sh (W.dat (π a)) (z.1 a)
end defs
abbrev Big (B : Base) (l : ℝ) : Type := {v : B.V // l < (B.q v : ℝ)}
def Uset (ϑ : ℝ) (m m' : ℕ) : Set ((Fin m → ℂ) × (Fin m' → ℂ)) := {z | ∃ σ ≥ (0 : ℝ), Reg ϑ σ z}

def MeanFactorsOverPlaces : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → PlAx → CompactGroupMomentBounds → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ c : Consts, ∃ N₀ : ℕ,
  ∀ (Tw : Tower2 k) (n : ℕ), Tw.N = 2 * n + 1 → N₀ ≤ Tw.N → ∀ (M : ℝ) i (l : ℝ), 1 ≤ l →
    ∀ f ∈ (W0 T Tw n gc).LenK i l, ∀ a : (base T).P → ℂ, (∀ p, ‖a p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2)) →
      Multipliable (fun v : Big (base T) l => LocalFactorMean (W0 T Tw n gc) i v.1 a) ∧
      (W0 T Tw n gc).placewiseMean i f a = TruncatedProductMean (W0 T Tw n gc) i l f a * ∏' v : Big (base T) l, LocalFactorMean (W0 T Tw n gc) i v.1 a

def SmallPlacesMeanContinuation : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → SatakeBoundAndDual → PlAx → CompactGroupMomentBounds → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∃ O : ℝ,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∀ σ₀ : ℝ, ∃ K₁ : ℝ, ∀ i l, 1 ≤ l → ∀ f ∈ (W0 T Tw n gc).LenK i l,
    ∀ (m m' : ℕ) (π : Fin m → (base T).Form) (ρ : Fin m' → (base T).Form),
    ∑ a, (base T).rank (π a) ≤ R → ∑ a, (base T).rank (ρ a) ≤ 2 * R →
    ∃ F : (Fin m → ℂ) × (Fin m' → ℂ) → ℂ, DifferentiableOn ℂ F (Uset (th R) m m') ∧
      (∀ z, Reg (th R) 0 z → F z = TruncatedProductMean (W0 T Tw n gc) i l f (dz (W0 T Tw n gc) π ρ z)) ∧
      ∀ σ z, 0 ≤ σ → σ ≤ σ₀ → Reg (th R) σ z → ‖F z‖ ≤ K₁ * l ^ (σ + O) * (W0 T Tw n gc).integralLpNorm 2 f

def LocalMeanContinuation₂ : Prop := ArtinGalois.BaseChangeLemmaOfInputs.WeylSU → ArtinGalois.BaseChangeLemmaOfInputs.WeylIntegrationSymplectic → SatakeBoundAndDual → PlAx → CompactGroupMomentBounds → ForallTwistData fun k _ _ _ _ _ _ _ _ T gc => ∀ R : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀,
  ∀ Tw : Tower2 k, Tw.N = 2 * n + 1 → ∃ K₁ : ℝ,
    ∀ i (m m' : ℕ) (π : Fin m → (base T).Form) (ρ : Fin m' → (base T).Form),
    ∑ a, (base T).rank (π a) ≤ R → ∑ a, (base T).rank (ρ a) ≤ 2 * R →
    ∃ h : (base T).V → (Fin m → ℂ) × (Fin m' → ℂ) → ℂ,
      (∀ v, DifferentiableOn ℂ (h v) (Uset (th R) m m') ∧
        ∀ z, Reg (th R) 0 z → h v z = LocalFactorMean (W0 T Tw n gc) i v (dz (W0 T Tw n gc) π ρ z)) ∧
      ∀ v σ z, 0 ≤ σ → Reg (th R) σ z → ‖h v z - 1‖ ≤ K₁ * ((base T).q v : ℝ) ^ (-2 - σ)

def PProd : Prop := ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] (ι : Type) (U : Set E) (h : ι → E → ℂ)
  (c : ι → ℝ), IsOpen U → Summable c → (∀ v, DifferentiableOn ℂ (h v) U) → (∀ v, ∀ z ∈ U, ‖h v z - 1‖ ≤ c v) →
    DifferentiableOn ℂ (fun z => ∏' v, h v z) U ∧ ∀ z ∈ U, ‖∏' v, h v z‖ ≤ Real.exp (∑' v, c v)

def MeanFactorizationInput : Prop := MeanFactorsOverPlaces
def H6 : Prop := MeanFactorsOverPlaces → LocalMeanContinuation₂ → PProd → ArtinGalois.BaseChangeLemmaOfInputs.GroupMomentMeanOfWeylIntegration
def MeanProductInput : Prop := PProd

def LocalMeanFormula : Prop := LocalMeanContinuation₂
def FiniteProductMeanFormula : Prop := SmallPlacesMeanContinuation
def J : Prop := LocalMeanFormula → FiniteProductMeanFormula → ArtinGalois.BaseChangeLemmaOfInputs.GroupMomentLemmaOfWeylIntegration
end ArtinGalois.AutomorphicHeckeAnalysis.L6
