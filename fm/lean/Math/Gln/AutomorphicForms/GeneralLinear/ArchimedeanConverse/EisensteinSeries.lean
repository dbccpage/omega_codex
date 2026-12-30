import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.RealPlacePoles
import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.RightVerticalLineSeries

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.GodementJacquet (shiftedSatakeUnion lsm MembersHaveParameters)

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] {n : ℕ}

def shiftExponents (L : List CharacterEntry) (z : ℂ) : List CharacterEntry := L.map fun x => (x.1, x.2 + z)
def SatisfiesConcatGodementJacquet (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (β β' : (k →+* ℂ) → List CharacterEntry) (z : ℂ) (E : G k n → ℂ) : Prop := ∀ τ, GG volume (jA A τ) (β τ ++ shiftExponents (β' τ) (-z)) E

omit [IsTotallyReal k] [AdeleTopologyProperties k] in
def GodementJacquetEquationOfIntegral : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (n : ℕ) (τ : k →+* ℂ) (L : List CharacterEntry) (X : Type) [MeasurableSpace X] (ν : Measure X) (F : X → G k n → ℂ) (V : X → ℝ) (r : ℕ),
  SFinite ν → (∀ x, GG volume (jA A τ) L (F x) ∧ Continuous (F x)) → (∀ g, Measurable fun x => F x g) → (∀ x g, ‖F x g‖ ≤ V x * GodementJacquet.hh g ^ r) → Integrable V ν → GG volume (jA A τ) L fun g => ∫ x, F x g ∂ν
omit [IsTotallyReal k] [AdeleTopologyProperties k] in
def EisensteinFamilyOnVerticalLine : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (i l m : ℕ) (S : Finset (Pl k)) a b (Φ : G k i → ℂ) (Φ' : G k l → ℂ) β β' (ω ω' : (Ad k)ˣ → ℂ), m + 1 = i + l →
  (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → S.Nonempty → IsUnramifiedCharacterOff (1 : k) S → HasLocalGodementJacquetData A S a β Φ → HasLocalGodementJacquetData A S b β' Φ' → (∀ t g, Φ (blockScalarDiagonal i t * g) = ω t * Φ g) → (∀ t g, Φ' (blockScalarDiagonal l t * g) = ω' t * Φ' g) →
  ∃ (M : (Ad k)ˣ) (ε₀ : ℝ) (Wf Wf' : ℂ → GL (Fin (m + 1)) (EE k) → ℂ) (R : ℕ) (C : ℝ) (r : ℕ) (E E' : ℂ → G k (m + 1) → ℂ) (cc cc' : ℂ → ℂ), 0 < R ∧ IsModulus₂ S M ∧ WhittakerFamilyData ε₀ Wf ∧ WhittakerFamilyData ε₀ Wf' ∧ VerticalLineFamilyData (n := m + 1) 1 S a b l ω ω' M ε₀ Wf R C r E cc ∧ VerticalLineFamilyData (n := m + 1) 1 S a b l ω ω' M ε₀ Wf' (-R) C r E' cc' ∧
    (∀ z : ℂ, z.re = R → SatisfiesConcatGodementJacquet A β β' z (E z)) ∧ ∀ z : ℂ, z.re = -R → SatisfiesConcatGodementJacquet A β β' z (E' z)
omit [IsTotallyReal k] [AdeleTopologyProperties k] in
def EisensteinGodementJacquetEquation : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (m l : ℕ) (S : Finset (Pl k)) (a b : Sys k) β β' ω ω' (M : (Ad k)ˣ) ε₀ Wf Wf' (R : ℕ) C r E E' cc cc', S.Nonempty → IsUnramifiedCharacterOff (1 : k) S → 0 < R → IsModulus₂ S M →
  (∀ u ∉ S, (a u + b u).card = m + 1 ∧ (0 : ℂ) ∉ a u ∧ (0 : ℂ) ∉ b u) → WhittakerFamilyData ε₀ Wf → WhittakerFamilyData ε₀ Wf' → VerticalLineFamilyData (n := m + 1) 1 S a b l ω ω' M ε₀ Wf R C r E cc → VerticalLineFamilyData (n := m + 1) 1 S a b l ω ω' M ε₀ Wf' (-R) C r E' cc' →
  (∀ z : ℂ, z.re = R → SatisfiesConcatGodementJacquet A β β' z (E z)) → (∀ z : ℂ, z.re = -R → SatisfiesConcatGodementJacquet A β β' z (E' z)) → ∃ Gl F W D, TwoLineAutomorphicFamily (n := m + 1) 1 S a b R Gl F W D ∧ ∀ z : ℂ, |z.re| = R → SatisfiesConcatGodementJacquet A β β' z (Gl z)
omit [IsTotallyReal k] [AdeleTopologyProperties k] in
def ModerateGrowthAlongRealPlace : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (n : ℕ) (τ : k →+* ℂ) (r : ℕ) (Φ : G k n → ℂ), GodementJacquet.HasModerateGrowthOfOrder r Φ → GodementJacquet.LG (jA A τ) Φ
omit [IsTotallyReal k] [AdeleTopologyProperties k] in
def ShiftedKernelBoundInStrips : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜), μ.IsAddHaarMeasure → ∀ (i : ℤ) (k₀ : 𝕜ˣ → ℂ) (L L' : List CharacterEntry), IsRapidDecayAtZeroAndInfinity k₀ → ∀ R σ : ℝ, ∃ C, ∀ z : ℂ, |z.re| ≤ R →
  ∀ t : 𝕜ˣ, ‖leftListKernel μ i k₀ (L ++ shiftExponents L' (-z)) t‖ ≤ C * md t.val ^ σ ∧ ‖rightListKernel μ i k₀ (L ++ shiftExponents L' (-z)) t‖ ≤ C * md t.val ^ σ
omit [IsTotallyReal k] [AdeleTopologyProperties k] in
def EntireKernelIntegralOfFamily : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (n : ℕ) (τ : k →+* ℂ) (R : ℝ) (Θ : G k n → ℂ → ℂ) (K : ℂ → ℝˣ → ℂ) (Ψ : 𝓢(GodementJacquet.Mx n ℝ, ℂ)) (g : G k n) (ρ : ℝ),
  0 < R → IsHolomorphicStripFamily R Θ → (∀ t, Differentiable ℂ fun z => K z t) → (∀ z, Continuous (K z)) → (∀ σ : ℝ, ∃ C, ∀ z : ℂ, |z.re| ≤ R → ∀ t : ℝˣ, ‖K z t‖ ≤ C * md t.val ^ σ) →
  (DiffContOnCl ℂ (fun z => GeneralLinearIntegral volume fun x => Ψ x.val * Θ (g * jA A τ x) z * K z (dt x) * (md (dt x).val ^ ρ : ℝ)) {z | |z.re| < R} ∧
    ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖GeneralLinearIntegral volume fun x => Ψ x.val * Θ (g * jA A τ x) z * K z (dt x) * (md (dt x).val ^ ρ : ℝ)‖ ≤ B) ∧
  DiffContOnCl ℂ (fun z => GeneralLinearIntegral volume fun x => Ψ x.val * Θ (g * jA A τ x⁻¹) z * K z (dt x)⁻¹ * (md (dt x).val ^ ρ : ℝ)) {z | |z.re| < R} ∧
    ∃ B, ∀ z : ℂ, |z.re| ≤ R → ‖GeneralLinearIntegral volume fun x => Ψ x.val * Θ (g * jA A τ x⁻¹) z * K z (dt x)⁻¹ * (md (dt x).val ^ ρ : ℝ)‖ ≤ B
omit [IsTotallyReal k] [AdeleTopologyProperties k] in
def EisensteinAutomorphicOfTwoLines : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (n : ℕ) (S : Finset (Pl k)) (a b : Sys k) β β' (R : ℝ) Gl F W (D : Set (G k n)), 0 < R → (∀ u ∉ S, (0 : ℂ) ∉ a u ∧ (0 : ℂ) ∉ b u) →
  TwoLineAutomorphicFamily 1 S a b R Gl F W D → (∀ z : ℂ, |z.re| = R → SatisfiesConcatGodementJacquet A β β' z (Gl z)) → ∃ Θ : G k n → ℂ, HasLocalGodementJacquetData A S (a + b) (fun τ => β τ ++ β' τ) Θ
omit [IsTotallyReal k] [AdeleTopologyProperties k] in
def CuspFormArchimedeanListsExist : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (e : Form k) (S : Finset (Pl k)) (b : Sys k) (y : ℝ), (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → Par e S b →
  ∃ L, IsArchimedeanParameterList volume A e L ∧ ∀ S' ⊇ S, S'.Nonempty → IsUnramifiedCharacterOff (1 : k) S' → ∃ Φ : G k e.n → ℂ, HasLocalGodementJacquetData A S' (fun u => (b u).map (· * ((q u ^ y : ℝ) : ℂ))) (fun τ => shiftExponents (L τ) (-y)) Φ
omit [IsTotallyReal k] [AdeleTopologyProperties k] in
def OddCharacterTwistStability : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (A : UniformInfinitePlaces k ℝ (k →+* ℂ)) (n : ℕ) (T S : Finset (Pl k)) η κ a β (Φ : G k n → ℂ), (∀ n τ, (gA A τ : G k n →* GL (Fin n) ℝ) = gr τ) → IsOddCharacterWithParameters T η κ → T ⊆ S →
  HasLocalGodementJacquetData A S a β Φ → ∃ Φ' : G k n → ℂ, HasLocalGodementJacquetData A S (fun u => (a u).map (· * κ u)) (fun τ => (β τ).map (· + (1, 0))) Φ'

end GeneralLinearForms.ArchimedeanConverse
