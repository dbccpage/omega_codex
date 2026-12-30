import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.StrongMultiplicityOne.Main
import Gln.AutomorphicForms.GeneralLinear.NumberFields.HarmonicAnalysis.KunzeStein.Statement
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CuspidalSpectrum.Statement
open NumberField NumberField.InfinitePlace.Completion Filter RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate InnerProductSpace ENNReal GeneralLinearForms.MultOne
noncomputable section
namespace GeneralLinearForms.Spectrum
open GeneralLinearForms.MultOne (gen IsInvariant generatedCuspForms CuspRep Agree IsEigenform)
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

def St_abs : Prop := ∀ (Γ H ι : Type) [Group Γ] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [SecondCountableTopology H]
  (U : Γ →* H ≃ₗᵢ[ℂ] H) (S : ι → Submodule ℂ H), (∀ i, IsSubrep U (S i) ∧ S i ≠ ⊥) → Pairwise (fun i j => S i ⟂ S j) →
  (∀ W, IsSubrep U W → W ≠ ⊥ → ∃ i, S i ≤ W) → Decomposes U S
def St_ram : Prop := ∀ (k : Type) [Field k] [NumberField k], KunzeStein.Plain k → Tempered k
open GeneralLinearForms.RankinSelbergDefinitions (IsCuspidalFunction₂ IsInvariantRationalUnipotentFromRow AdeleTopologyProperties)
open GeneralLinearForms.ConverseTheoremPreliminaries (mu0)
open GeneralLinearForms.GodementJacquet (ct)
variable [AdeleTopologyProperties k]
def pr (g : G k n) : G k n ⧸ RationalTimesCentre k n := ((g⁻¹ : G k n) : G k n ⧸ RationalTimesCentre k n)
variable (k n) in
def m1 : Measure (G k n) := (mu0 k n Set.univ)⁻¹ • mu0 k n
def IsMeasurableCentralInvariant {Y : Type} [MeasurableSpace Y] (F : G k n → Y) : Prop := Measurable F ∧ IsInvariantRationalUnipotentFromRow n F ∧ ∀ z g, F (blockScalarDiagonal n z * g) = F g
def sc (f f' : G k n → ℂ) : ℂ := ∫ g, f g * conj (f' g) ∂m1 k n
def IsContinuousCompactSupport₄ (β : G k n → ℂ) : Prop := Continuous β ∧ HasCompactSupport β
def rightConvolution₆ (β f : G k n → ℂ) (g : G k n) : ℂ := ∫ y, β y * f (g * y) ∂Measure.haar
variable (μ : Measure (G k n ⧸ RationalTimesCentre k n)) (η : (Ad k)ˣ →* ℂ)
def IsSquareIntegrableAutomorphic (f : G k n → ℂ) : Prop := Measurable f ∧ IsInvariantRationalUnipotentFromRow n f ∧ Central η f ∧ MemLp f 2 (m1 k n)
def LL (f : G k n → ℂ) : Prop := IsSquareIntegrableAutomorphic η f ∧ ∀ i, 0 < i → i < n → ct i f =ᵐ[Measure.haar] 0
variable (k n) in
def St_cl : Prop := IsClosed (RationalTimesCentre k n : Set (G k n)) ∧ ∀ S : Set (G k n ⧸ RationalTimesCentre k n), MeasurableSet (pr ⁻¹' S) → MeasurableSet S
def QuotientProbabilityMeasure : Prop := IsProbabilityMeasure (m1 k n) ∧ m1 k n ≪ Measure.haar ∧
  (∀ F : G k n → ℝ≥0∞, IsMeasurableCentralInvariant F → ∫⁻ y, F y.out⁻¹ ∂μ = ∫⁻ g, F g ∂m1 k n ∧ ∀ y, ∫⁻ g, F (g * y) ∂m1 k n = ∫⁻ g, F g ∂m1 k n) ∧
  (∀ F : G k n → ℂ, IsMeasurableCentralInvariant F → (Integrable F (m1 k n) → Integrable (fun y => F y.out⁻¹) μ) ∧ ∫ y, F y.out⁻¹ ∂μ = ∫ g, F g ∂m1 k n) ∧
  ∀ C : Set (G k n), IsCompact C → ∃ c < ∞, ∀ F : G k n → ℝ≥0∞, IsMeasurableCentralInvariant F → ∫⁻ g in C, F g ∂Measure.haar ≤ c * ∫⁻ g, F g ∂m1 k n
variable (n) in
def SquareIntegrableConstantTerms : Prop := (∀ f : G k n → ℂ, IsSquareIntegrableAutomorphic η f → LocallyIntegrable f Measure.haar ∧ (f =ᵐ[m1 k n] 0 → f =ᵐ[Measure.haar] 0) ∧
    ∀ y, IsSquareIntegrableAutomorphic η (fun g => f (g * y)) ∧ eLpNorm (fun g => f (g * y)) 2 (m1 k n) = eLpNorm f 2 (m1 k n)) ∧
  ∀ i, ∃ ν : Measure (G k n), IsProbabilityMeasure ν ∧ (∀ f : G k n → ℂ, Measurable f → ∀ g, ct i f g = ∫ u, f (u * g) ∂ν) ∧
    (∀ f : G k n → ℂ, IsSquareIntegrableAutomorphic η f → ∀ᵐ g ∂Measure.haar, Integrable (fun u => f (u * g)) ν ∧
      ∀ (ν' : Measure (Blk n i → Ad k)) D, IsCell ν' D → IntegrableOn (fun x => f (uni x * g)) D ν') ∧
    ∀ C : Set (G k n), IsCompact C → ∃ c < ∞, ∀ f : G k n → ℂ, IsSquareIntegrableAutomorphic η f → ∫⁻ g in C, ∫⁻ u, ‖f (u * g)‖ₑ ∂ν ∂Measure.haar ≤ c * eLpNorm f 2 (m1 k n)
def CuspSpaceDictionary : Prop := Sound μ η ∧ (∀ f, IsL2Cusp μ η f ↔ LL η f) ∧ (∀ P : G k n → Prop, AlmostAll P ↔ ∀ᵐ g ∂Measure.haar, P g) ∧
  ∀ f f', IsSquareIntegrableAutomorphic η f → IsSquareIntegrableAutomorphic η f' → ∫ y, f y.out⁻¹ * star (f' y.out⁻¹) ∂μ = sc f f'
variable (n) in
def CuspidalSquareIntegrableComplete : Prop := (∃ P : Submodule ℂ (G k n → ℂ), ∀ f, f ∈ P ↔ LL η f) ∧ (∀ (f : G k n → ℂ) y, LL η f → LL η fun g => f (g * y)) ∧
  IsClosed {ξ : Lp ℂ 2 (m1 k n) | ∃ f, LL η f ∧ ⇑ξ =ᵐ[m1 k n] f}
def St_mod : Prop := ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (_ : SecondCountableTopology H)
  (U : G k n →* H ≃ₗᵢ[ℂ] H) (J : (G k n → ℂ) →ₗ[ℂ] H), IsCuspidalSpace μ η U J
variable (n) in
def CuspidalSmoothing : Prop := ∀ f β : G k n → ℂ, LL η f → IsContinuousCompactSupport₄ β → Continuous (rightConvolution₆ β f) ∧ IsCuspidalFunction₂ (rightConvolution₆ β f) ∧ LL η (rightConvolution₆ β f) ∧
  ∀ f', IsSquareIntegrableAutomorphic η f' → sc (rightConvolution₆ β f) f' = ∫ y, β y * sc (fun g => f (g * y)) f' ∂Measure.haar
variable (n) in
def St_bd : Prop := ∀ f : G k n → ℂ, LL η f → ¬ f =ᵐ[Measure.haar] 0 → ∃ β β', IsContinuousCompactSupport₄ β ∧ IsContinuousCompactSupport₄ β' ∧ IsCuspForm (rightConvolution₆ β' (rightConvolution₆ β f))
variable (n) in
def St_or : Prop := ∀ (φ : G k n → ℂ) y, IsCuspForm φ → (fun g => φ (g * y)) ∈ generatedCuspForms φ ∧
  ∀ ψ, IsEigenform φ → IsEigenform ψ → Central η φ → Central η ψ → sc (fun g => φ (g * y)) ψ ≠ 0 → Agree φ ψ
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : G k n →* H ≃ₗᵢ[ℂ] H) (J : (G k n → ℂ) →ₗ[ℂ] H)
def cyc (φ : G k n → ℂ) : Submodule ℂ H := ((gen {φ}).map J).topologicalClosure
def St_vec : Prop := (∀ φ, IsCuspForm φ → Central η φ → J φ ≠ 0 ∧ IsSubrep U (cyc J φ) ∧ (∀ W, IsSubrep U W → (cyc J φ ≤ W ↔ J φ ∈ W)) ∧
    ∀ ψ, ψ ∈ generatedCuspForms φ ↔ IsCuspForm ψ ∧ Central η ψ ∧ J ψ ∈ cyc J φ) ∧ ∀ π : Reps n η, ∀ φ ∈ π.1.1, π.1.1 = generatedCuspForms φ ∧ space η J π = cyc J φ
def St_main : Prop := Exhausts η U J

theorem IsUnitary.chr {η : (Ad k)ˣ →* ℂ} (h : IsUnitary η) : RankinSelbergDefinitions.IsChar η := ⟨h.1, h.2.1, h.2.2⟩
end GeneralLinearForms.Spectrum
