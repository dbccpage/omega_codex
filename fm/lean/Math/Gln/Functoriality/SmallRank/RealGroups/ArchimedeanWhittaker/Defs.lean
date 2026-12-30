import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.LFunctions.RankinSelbergGL2.Statements
import Gln.Functoriality.SmallRank.RealGroups.LanglandsClassification.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.TensorProducts.JordanChains
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
import Gln.Functoriality.SmallRank.AutomorphicForms.WhittakerFunctions.Factorisation
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.HeckeCharacterWeights
import Gln.Functoriality.SmallRank.LFunctions.EulerProducts.ChevalleyCongruenceDensity
import Gln.Functoriality.SmallRank.HarmonicAnalysis.WeilRepresentation.AdditiveCharacter
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Seminorms
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory
open AutomorphicRepresentationsGL RankinSelbergTheory
open AutomorphicComparison (GLv Rp)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (IsArchimedeanUnitriangular psi glL)
section defs
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
abbrev Par (K : Type) [Field K] [NumberField K] (m : ℕ) := (RP K → Fin m → ℂ) × (CP K → Fin m → ℂ)
def ht (g : ArchimedeanGL₃ K m) : ℝ := 1 + ‖rI g‖ + ‖rI g⁻¹‖
def IsPolynomiallyBounded (f : ArchimedeanGL₃ K m → ℂ) : Prop := ∃ (C : ℝ) (r : ℕ), ∀ g, ‖f g‖ ≤ C * ht g ^ r
def IsArchimedeanUnipotentEquivariant (b : Bool) (w : ArchimedeanGL₃ K m → ℂ) : Prop := ∀ u, IsArchimedeanUnitriangular u → ∀ g, w (u * g) = cb b u * w g
def InArchimedeanBorel (b : ArchimedeanGL₃ K m) : Prop := (∀ w, (b.1 w).val.BlockTriangular id) ∧ ∀ w, (b.2 w).val.BlockTriangular id
def cBI (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (μ : Par K m) (b : ArchimedeanGL₃ K m) : ℂ :=
  (∏ w, AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chR (e w i) (μ.1 w i)) (b.1 w)) * ∏ w, AutomorphicRepresentationsGL.BadulescuRenardClassification.cB (fun i => chC (l w i) (μ.2 w i)) (b.2 w)
def Sect (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (μ : Par K m) (f : ArchimedeanGL₃ K m → ℂ) : Prop :=
  Continuous f ∧ ∀ b g, InArchimedeanBorel b → f (b * g) = cBI e l μ b * f g
def Cone (c : ℝ) (μ : Par K m) : Prop := ∀ i j : Fin m, i < j →
  (∀ w, c ≤ (μ.1 w i).re - (μ.1 w j).re) ∧ ∀ w, c ≤ (μ.2 w i).re - (μ.2 w j).re
variable (K m) in
def ArchimedeanAntidiagonal : ArchimedeanGL₃ K m := (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn m K)).1
def tI (g : ArchimedeanGL₃ K m) : ArchimedeanGL₃ K m := (iT (K := K) (ι := Fin m) (g, 1)).1
def Jac (lN : Measure (ArchUnipotent K m)) (f : ArchimedeanGL₃ K m → ℂ) (g : ArchimedeanGL₃ K m) : ℂ := ∫ u, f (ArchimedeanAntidiagonal K m * u.1 * g) * conj (cb false u.1) ∂lN
variable (K m) in
abbrev ArchimedeanMaximalCompact := (RP K → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℝ m) × (CP K → LocalHarmonicAnalysis.Lr.MaximalCompactGL ℂ m)
def kI (k : ArchimedeanMaximalCompact K m) : ArchimedeanGL₃ K m := (fun w => (k.1 w).1, fun w => (k.2 w).1)
open LocalHarmonicAnalysis.Lr in
variable (K m) in
def μK : Measure (ArchimedeanMaximalCompact K m) := (Measure.pi fun _ => hm (MaximalCompactGL ℝ m)).prod (Measure.pi fun _ => hm (MaximalCompactGL ℂ m))
def HasHeckeInfinityType (χ : Hecke K) (e : RP K → ℕ) (u : RP K → ℂ) (l : CP K → ℤ) (z : CP K → ℂ) : Prop := ∀ x,
  (χ.χ (x, 1) : ℂ) = (∏ w, chR (e w) (u w) (x.1 w : ℝ)) * ∏ w, chC (l w) (z w) (x.2 w : ℂ)
def UHe (χ : Hecke K) : Prop := ∀ x, ‖(χ.χ x : ℂ)‖ = 1
def HasHeckeFamilyInfinityType (χ : Fin m → Hecke K) (s : Fin m → ℂ) (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) (μ : Par K m) : Prop :=
  ∀ i, UHe (χ i) ∧ HasHeckeInfinityType (χ i) (fun w => e w i) (fun w => μ.1 w i - s i) (fun w => l w i) fun w => μ.2 w i - s i
def LocalBorelInduction (χ : Fin m → Hecke K) (s : Fin m → ℂ) (v : RankinSelbergTheory.Pl K) : Rp (GLv (Fin m) v) := parabolicProduct (borel m) fun i =>
  reidx (Fintype.equivFinOfCardEq (AutomorphicRepresentationsGL.Lc.card_borel i)) (((χ i).cusp.loc v).tw (s i))
def RightConvolution₃ (ν : Measure (ArchimedeanGL₃ K m)) (k F : ArchimedeanGL₃ K m → ℂ) (g : ArchimedeanGL₃ K m) : ℂ := ∫ x, k x * F (g * x) ∂ν
def ArchimedeanZetaIntegral (ν : Measure (ArchimedeanGL₃ K m)) (A w : ArchimedeanGL₃ K m → ℂ) (s : ℂ) : ℂ := ∫ h, A h * w h * (adI h : ℂ) ^ s ∂ν
def IsGaugeIntegrable (ν : Measure (ArchimedeanGL₃ K m)) (A : ArchimedeanGL₃ K m → ℂ) (x : ℕ → EReal) : Prop := Measurable A ∧ ∀ (r : ℕ) (σ : ℝ), x r < σ →
  ∀ H : ArchimedeanGL₃ K m → ℝ, Measurable H → (∀ u, IsArchimedeanUnitriangular u → ∀ g, H (u * g) = H g) → (∀ g, 0 ≤ H g ∧ H g ≤ ht g ^ r) →
    Integrable (fun h => ‖A h‖ * H h * adI h ^ σ) ν
def Rel (c : ℂ) (Ψ Ψd a b : ℂ → ℂ) : Prop := ∃ x : ℝ, ∀ s : ℂ, x < s.re → a s * Ψ s = c * Ψd (1 - s) * b s
variable (K m) in
def mI : ArchimedeanGL₃ K m := (rationalToAdelicGL₄ K (Fin m) (-1)).1
def sgP (e : RP K → Fin m → ℕ) (l : CP K → Fin m → ℤ) : ℂ := (∏ w, ∏ i, (-1 : ℂ) ^ e w i) * ∏ w, ∏ i, (-1 : ℂ) ^ l w i
def TateGammaProduct (e : RP K → Fin n → ℕ) (l : CP K → Fin n → ℤ) (μ : Par K n) (e' : RP K → Fin m → ℕ) (l' : CP K → Fin m → ℤ) (μ' : Par K m)
    (s : ℂ) : ℂ := (∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gR (e w i + e' w j) (μ.1 w i + μ'.1 w j) s) *
  ∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gC (l w i + l' w j) (μ.2 w i + μ'.2 w j) s
end defs
def KirillovOperatorKernel : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (b : Bool) (ν : Measure (ArchimedeanGL₃ K (n + 1))), ν.IsHaarMeasure →
  ∃ F : ArchimedeanGL₃ K n → ℂ, F 1 = 1 ∧ ∀ a, (glL (RP K) (CP K) (n + 1)).Test a → ∃ k : ArchimedeanGL₃ K (n + 1) → ArchimedeanGL₃ K (n + 1) → ℂ,
    Measurable (Function.uncurry k) ∧
    (∀ r : ℕ, ∃ (C : ℝ) (N : ℕ), ∀ g, Integrable (fun x => ‖k g x‖ * ht x ^ r) ν ∧ ∫ x, ‖k g x‖ * ht x ^ r ∂ν ≤ C * ht g ^ N) ∧
    ∀ W, Continuous W → IsPolynomiallyBounded W → IsArchimedeanUnipotentEquivariant b W → ∀ g h,
      RightConvolution₃ ν (k g) W (archimedeanEmbedding (Nat.le_succ n) h) = F h * RightConvolution₃ ν (fun x => a (rI x)) W g
def CuspFunctionWhittakerInjectivity : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (b : Bool) (φ : G K (n + 1) → ℂ), Cu φ →
  (∀ h α, PartialWhittakerCoefficient (χb K b) 1 φ (archimedeanEmbedding (Nat.le_succ n) h, α) = 0) → φ = 0
def JacquetIntegralConeConvergence : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (lN : Measure (ArchUnipotent K m)), lN.IsHaarMeasure →
  ∃ c : ℝ, ∀ e l μ f, Cone c μ → Sect e l μ f → Continuous (Jac lN f) ∧ IsArchimedeanUnipotentEquivariant false (Jac lN f) ∧ ∃ (C : ℝ) (r : ℕ), ∀ g,
    Integrable (fun u : ArchUnipotent K m => f (ArchimedeanAntidiagonal K m * u.1 * g)) lN ∧ ∫ u, ‖f (ArchimedeanAntidiagonal K m * u.1 * g)‖ ∂lN ≤ C * ht g ^ r
def PrincipalSeriesKirillovFaithful : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (lN : Measure (ArchUnipotent K (n + 1))), lN.IsHaarMeasure →
  ∃ c : ℝ, ∀ e l μ f, Cone c μ → Sect e l μ f → (∀ h, Jac lN f (archimedeanEmbedding (Nat.le_succ n) h) = 0) → f = 0
def SectionCoefficientVector : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (π : Cusp K (Fin m)) e u l z (ν : Measure (ArchimedeanGL₃ K m)), 0 < m →
  π.Unitary → Ind π e u l z → ν.IsHaarMeasure → ∃ (φ : G K m → ℂ) (f : ArchimedeanGL₃ K m → ℂ) (a : ArchimedeanMatrixAlgebra₂ K m → ℂ) (w : ArchimedeanGL₃ K m → ℂ) (W : _)
    (M : Measure (G1 K (Fin m))), IsSmoothBoundedCuspidal φ ∧ Sect e l (u, z) f ∧ (glL (RP K) (CP K) m).Test a ∧ Continuous w ∧ w ≠ 0 ∧
    Fac false π w ∧ (∀ v, W v 1 = 1) ∧ (∀ g α, ∫ x, a (rI x) * PartialWhittakerCoefficient (χb K false) 1 φ (g * x, α) ∂ν = pW w W (g, α)) ∧
    IsFiniteMeasure M ∧ ∀ κ : ArchimedeanGL₃ K m → ℂ, Integrable κ ν → (∃ y : G K m, ∫ x, κ x * φ (y * (x, 1)) ∂ν ≠ 0) →
      ∃ (η : G1 K (Fin m) → ℂ) (F₀ : ArchimedeanMaximalCompact K m → ℂ), Integrable η M ∧ Continuous F₀ ∧
        (∀ g, ∫ y, φ (y.1 * (g, 1)) * η y ∂M = ∫ k, F₀ k * f (kI k * g) ∂μK K m) ∧
        ∫ y, (∫ x, κ x * φ (y.1 * (x, 1)) ∂ν) * η y ∂M ≠ 0
def Flat : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) e l (μ₀ : Par K m) f, Sect e l μ₀ f →
  ∃ F : Par K m → ArchimedeanGL₃ K m → ℂ, F μ₀ = f ∧ (∀ μ, Sect e l μ (F μ)) ∧ (∀ g, Differentiable ℂ fun μ => F μ g) ∧
    Continuous (Function.uncurry F) ∧ ∀ R : ℝ, ∃ (C : ℝ) (r : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖F μ g‖ ≤ C * ht g ^ r
def EntireWhittakerFamily : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (π : Cusp K (Fin m)) e u l z (lN : Measure (ArchUnipotent K m)), 0 < m →
  π.Unitary → Ind π e u l z → lN.IsHaarMeasure → ∃ (w : Par K m → ArchimedeanGL₃ K m → ℂ) (c : ℝ),
    (∀ g, Differentiable ℂ fun μ => w μ g) ∧ (∀ μ, Measurable (w μ) ∧ IsArchimedeanUnipotentEquivariant false (w μ) ∧ ∀ g, w μ (mI K m * g) = sgP e l * w μ g) ∧
    (∀ R : ℝ, ∃ (C : ℝ) (r : ℕ), ∀ μ, ‖μ‖ ≤ R → ∀ g, ‖w μ g‖ ≤ C * ht g ^ r) ∧
    Continuous (w (u, z)) ∧ w (u, z) (ArchimedeanAntidiagonal K m) ≠ 0 ∧ Fac false π (w (u, z)) ∧
    ∀ μ, Cone c μ → ∃ f, Sect e l μ f ∧ w μ = Jac lN f
def HeckeInfinityTypesDense : Prop := ∀ (K : Type) [Field K] [NumberField K] (e : RP K → ℕ) (l : CP K → ℤ),
  Dense {t : (RP K → ℝ) × (CP K → ℝ) | ∃ χ : Hecke K, UHe χ ∧
    HasHeckeInfinityType χ e (fun w => t.1 w * Complex.I) l fun w => t.2 w * Complex.I}
def HeckeCharacterCuspInduced : Prop := ∀ (K : Type) [Field K] [NumberField K] (χ : Hecke K) e u l z, UHe χ → HasHeckeInfinityType χ e u l z →
  χ.cusp.Unitary ∧ Ind χ.cusp (fun w _ => e w) (fun w _ => u w) (fun w _ => l w) fun w _ => z w
def BorelEisensteinAbsoluteConvergence : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (lN : Measure (ArchUnipotent K m)), 0 < m → lN.IsHaarMeasure →
  ∃ c : ℝ, ∀ e l μ (χ : Fin m → Hecke K) s f, Cone c μ → HasHeckeFamilyInfinityType χ s e l μ → Sect e l μ f →
  ∃ (φ' : G K m → ℂ) (W' : ∀ v : RankinSelbergTheory.Pl K, GLv (Fin m) v → ℂ), Au φ' ∧ (∃ r B, HasModerateGrowth₃ r B φ') ∧
    (∃ z : ℂ, ∀ (τ : ℝ) g, φ' (scA (aI τ) * g) = Complex.exp (z * τ) * φ' g) ∧
    PartialWhittakerCoefficient (χb K false) 1 φ' = pW (Jac lN f) W' ∧
    (∀ v, W' v ∈ Wh (LocalBorelInduction χ s v) (psi v)⁻¹ ∧ W' v 1 = 1 ∧ Continuous (W' v) ∧
      ∀ u, SymplecticTransfer.UniT u → ∀ g, W' v (u * g) = ((psi v)⁻¹ (SymplecticTransfer.supA u.val) : ℂ) * W' v g) ∧
    ∀ᶠ v in cofinite, SymplecticTransfer.IsCasselmanShalika (psi v)⁻¹ (fun i => ((χ i).loc v (SymplecticTransfer.unif v) : ℂ) * (SymplecticTransfer.qv v : ℂ) ^ (-s i)) (W' v)
def UnfoldingModerateGrowth : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (b : Bool) (φ' : G K n → ℂ) r B, 0 < n → Au φ' → HasModerateGrowth₃ r B φ' →
  IsUnfoldable m b φ'
def CommonArchimedeanIntegrals : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n m : ℕ) (ρ : Cusp k (Fin n)) (w₀ : ArchimedeanGL₃ k m → ℂ) (lN : Measure (ArchUnipotent k m)),
  0 < m → m ≤ n → ρ.Unitary → Continuous w₀ → IsArchimedeanUnipotentEquivariant false w₀ → w₀ (ArchimedeanAntidiagonal k m) ≠ 0 → lN.IsHaarMeasure →
  ∃ (ν : Measure (ArchimedeanGL₃ k m)) (A B : ArchimedeanGL₃ k m → ℂ) (x : ℕ → ℝ) (c : ℝ), IsGaugeIntegrable ν A (fun r => x r) ∧ IsGaugeIntegrable ν B (fun _ => ⊥) ∧
    ArchimedeanZetaIntegral ν B (fun h => w₀ (ArchimedeanAntidiagonal k m * tI h)) ≠ 0 ∧
    (∀ (π : Cusp k (Fin m)) a b σ, π.Unitary → Fac false π w₀ → Gam ρ π a b → (∀ g, w₀ (mI k m * g) = σ * w₀ g) →
      Rel (σ ^ (n - 1)) (ArchimedeanZetaIntegral ν A w₀) (ArchimedeanZetaIntegral ν B fun h => w₀ (ArchimedeanAntidiagonal k m * tI h)) a b) ∧
    ∀ e l μ (χ : Fin m → Hecke k) s f (a b : Fin m → ℂ → ℂ), Cone c μ → HasHeckeFamilyInfinityType χ s e l μ → Sect e l μ f →
      (∀ i, Gam ρ (χ i).cusp (a i) (b i)) → Rel (sgP e l ^ (n - 1)) (ArchimedeanZetaIntegral ν A (Jac lN f)) (ArchimedeanZetaIntegral ν B fun h => Jac lN f (ArchimedeanAntidiagonal k m * tI h))
        (fun t => ∏ i, a i (t + s i)) fun t => ∏ i, b i (t + s i)
def Uniq : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) e l (c : ℝ), ∃ R₀ : ℝ, ∀ R, R₀ ≤ R → ∀ F : Par K m → ℂ,
  DifferentiableOn ℂ F (Metric.ball 0 R) →
  (∀ μ ∈ Metric.ball (0 : Par K m) R, Cone c μ → (∃ χ s, HasHeckeFamilyInfinityType χ s e l μ) → F μ = 0) → ∀ μ ∈ Metric.ball (0 : Par K m) R, F μ = 0
def MbQ (Q : ℕ → ℕ → Prop) : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n m : ℕ) (ρ : Cusp k (Fin n)) (π : Cusp k (Fin m))
  e u l z e' u' l' z' a b, 0 < n → 0 < m → Q n m → ρ.Unitary → π.Unitary → Ind ρ e u l z → Ind π e' u' l' z' → Gam ρ π a b →
  BaseChangeAndInduction.MeromorphicEq (a / b) (TateGammaProduct e l (u, z) e' l' (u', z'))
def ExactGodementJacquetGamma : Prop := MbQ fun _ m => m = 1
def MbX : Prop := MbQ fun _ _ => True
def EntireWhittakerFamilyOfKirillov : Prop := KirillovOperatorKernel → CuspFunctionWhittakerInjectivity → JacquetIntegralConeConvergence → PrincipalSeriesKirillovFaithful → SectionCoefficientVector → Flat → EntireWhittakerFamily
def UniquenessOfInfinityTypesDense : Prop := HeckeInfinityTypesDense → Uniq
def CommonIntegralsOfBorelEisenstein : Prop := BorelEisensteinAbsoluteConvergence → JacquetIntegralConeConvergence → CommonArchimedeanIntegrals
def GammaFactorsOfWhittakerFamily : Prop := EntireWhittakerFamily → CommonArchimedeanIntegrals → Uniq → HeckeCharacterCuspInduced → JacquetIntegralConeConvergence → GodementJacquetGammaFactor → TensorProductLocalParameters.StrongMultiplicityOnePair
def ExactGammaFactorsOfWhittakerFamily : Prop := EntireWhittakerFamily → CommonArchimedeanIntegrals → Uniq → HeckeCharacterCuspInduced → JacquetIntegralConeConvergence → ExactGodementJacquetGamma → MbX
end ArchimedeanWhittakerTheory
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal ContDiff FourierTransform
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Ker
open AutomorphicRepresentationsGL RankinSelbergTheory
variable {K : Type} [Field K] [NumberField K] {n m : ℕ}
def HtInt : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (ν : Measure (ArchimedeanGL₃ K m)), ν.IsHaarMeasure →
  ∃ r : ℕ, Integrable (fun x => (ht x ^ r)⁻¹) ν
end ArchimedeanWhittakerTheory.Ker
end
end
section
open NumberField Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
open AutomorphicRepresentationsGL RankinSelbergTheory

theorem differentiable_inverseRealGammaFactor (e : ℕ) : Differentiable ℂ (RankinSelbergTheory.iR e) := by
  unfold RankinSelbergTheory.iR; exact Complex.differentiable_Gammaℝ_inv.comp (differentiable_id.add_const _)
theorem differentiable_inv_complexGamma : Differentiable ℂ fun s => (Complex.Gammaℂ s)⁻¹ := by
  have e : (fun s => (Complex.Gammaℂ s)⁻¹) = fun s => (2 * (2 * (Real.pi : ℂ)) ^ (-s))⁻¹ * (Complex.Gamma s)⁻¹ := by
    funext s; rw [Complex.Gammaℂ_def, mul_inv]
  rw [e]
  refine Differentiable.mul (fun s => ?_) Complex.differentiable_one_div_Gamma
  have h0 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  refine DifferentiableAt.inv ?_ (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl h0)))
  exact (DifferentiableAt.const_cpow (f := fun s : ℂ => -s) differentiableAt_id.neg (Or.inl h0)).const_mul (2 : ℂ)
theorem differentiable_inverseComplexGammaFactor (l : ℤ) : Differentiable ℂ (RankinSelbergTheory.iC l) := by
  unfold RankinSelbergTheory.iC; exact differentiable_inv_complexGamma.comp (differentiable_id.add_const _)
theorem inverseRealGammaFactor_ne_zero {e : ℕ} {s : ℂ} (h : 0 < s.re) : RankinSelbergTheory.iR e s ≠ 0 := by
  unfold RankinSelbergTheory.iR; refine inv_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos ?_)
  simp only [Complex.add_re, Complex.natCast_re]; positivity
theorem inverseComplexGammaFactor_ne_zero {l : ℤ} {s : ℂ} (h : 0 < s.re) : RankinSelbergTheory.iC l s ≠ 0 := by
  unfold RankinSelbergTheory.iC; refine inv_ne_zero ?_
  rw [Complex.Gammaℂ_def]
  have h0 : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 Real.pi_ne_zero)
  refine mul_ne_zero (mul_ne_zero two_ne_zero (Complex.cpow_ne_zero_iff.2 (Or.inl h0))) (Complex.Gamma_ne_zero_of_re_pos ?_)
  have : (0 : ℝ) ≤ ((l.natAbs : ℂ) / 2).re := by simp; positivity
  simp only [Complex.add_re]; linarith

theorem exT {ι : Type} [Fintype ι] (c : ι → ℂ) : ∃ T : ℝ, 0 < T ∧ ∀ i, 0 < T + (c i).re := by
  refine ⟨1 + ∑ i, |(c i).re|, by positivity, fun i => ?_⟩
  have := Finset.single_le_sum (f := fun i => |(c i).re|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  have := neg_abs_le (c i).re
  linarith

theorem dprod {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (t : Finset ι) {f : ι → E → ℂ}
    (h : ∀ i ∈ t, Differentiable ℂ (f i)) : Differentiable ℂ fun x => ∏ i ∈ t, f i x := by
  induction t using Finset.induction_on with
  | empty => simpa using differentiable_const (1 : ℂ)
  | insert a t ha ih =>
    simp only [Finset.prod_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).mul (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

section prod
variable {k : Type} [Field k] [NumberField k] {n m : ℕ}
variable (e : RP k → Fin n → ℕ) (l : CP k → Fin n → ℤ) (u : RP k → Fin n → ℂ) (z : CP k → Fin n → ℂ)
  (e' : RP k → Fin m → ℕ) (l' : CP k → Fin m → ℤ)
def TateProductNumerator (μ : Par k m) (s : ℂ) : ℂ := (∏ w, ∏ i, ∏ j, RankinSelbergTheory.iR (e w i + e' w j) (s + (u w i + μ.1 w j))) *
  ∏ w, ∏ i, ∏ j, RankinSelbergTheory.iC (l w i + l' w j) (s + (z w i + μ.2 w j))
def TateProductDenominator (μ : Par k m) (s : ℂ) : ℂ := (∏ w, ∏ i, ∏ j, RankinSelbergTheory.iR (e w i + e' w j) (1 - s - (u w i + μ.1 w j))) *
  ∏ w, ∏ i, ∏ j, RankinSelbergTheory.iC (l w i + l' w j) (1 - s - (z w i + μ.2 w j))
def ιc : ℂ := (∏ w, ∏ i, ∏ j, Complex.I ^ ((e w i + e' w j) % 2)) * ∏ w, ∏ i, ∏ j, Complex.I ^ (l w i + l' w j).natAbs
theorem ιc_ne : ιc e l e' l' ≠ 0 := by
  unfold ιc
  refine mul_ne_zero ?_ ?_ <;> refine Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ =>
    Finset.prod_ne_zero_iff.2 fun j _ => pow_ne_zero _ Complex.I_ne_zero
theorem Nf_gen {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : E → ℂ} {M : E → Par k m}
    (hS : Differentiable ℂ S) (hM : Differentiable ℂ M) : Differentiable ℂ fun p => TateProductNumerator e l u z e' l' (M p) (S p) := by
  unfold TateProductNumerator
  have hR : ∀ (a : ℕ) (c : ℂ) w j, Differentiable ℂ fun p => RankinSelbergTheory.iR a (S p + (c + (M p).1 w j)) :=
    fun a c w j => (differentiable_inverseRealGammaFactor a).comp (by fun_prop)
  have hC : ∀ (a : ℤ) (c : ℂ) w j, Differentiable ℂ fun p => RankinSelbergTheory.iC a (S p + (c + (M p).2 w j)) :=
    fun a c w j => (differentiable_inverseComplexGammaFactor a).comp (by fun_prop)
  exact (dprod _ fun w _ => dprod _ fun i _ => dprod _ fun j _ => hR _ _ w j).mul
    (dprod _ fun w _ => dprod _ fun i _ => dprod _ fun j _ => hC _ _ w j)
theorem Df_gen {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {S : E → ℂ} {M : E → Par k m}
    (hS : Differentiable ℂ S) (hM : Differentiable ℂ M) : Differentiable ℂ fun p => TateProductDenominator e l u z e' l' (M p) (S p) := by
  unfold TateProductDenominator
  have hR : ∀ (a : ℕ) (c : ℂ) w j, Differentiable ℂ fun p => RankinSelbergTheory.iR a (1 - S p - (c + (M p).1 w j)) :=
    fun a c w j => (differentiable_inverseRealGammaFactor a).comp (by fun_prop)
  have hC : ∀ (a : ℤ) (c : ℂ) w j, Differentiable ℂ fun p => RankinSelbergTheory.iC a (1 - S p - (c + (M p).2 w j)) :=
    fun a c w j => (differentiable_inverseComplexGammaFactor a).comp (by fun_prop)
  exact (dprod _ fun w _ => dprod _ fun i _ => dprod _ fun j _ => hR _ _ w j).mul
    (dprod _ fun w _ => dprod _ fun i _ => dprod _ fun j _ => hC _ _ w j)
theorem Nf_s (μ : Par k m) : Differentiable ℂ (TateProductNumerator e l u z e' l' μ) :=
  Nf_gen e l u z e' l' (S := fun t : ℂ => t) (M := fun _ => μ) differentiable_id (differentiable_const μ)
theorem Df_s (μ : Par k m) : Differentiable ℂ (TateProductDenominator e l u z e' l' μ) :=
  Df_gen e l u z e' l' (S := fun t : ℂ => t) (M := fun _ => μ) differentiable_id (differentiable_const μ)
theorem Nf_μ (s : ℂ) : Differentiable ℂ fun μ => TateProductNumerator e l u z e' l' μ s :=
  Nf_gen e l u z e' l' (S := fun _ : Par k m => s) (M := fun μ => μ) (differentiable_const s) differentiable_id
theorem Df_μ (s : ℂ) : Differentiable ℂ fun μ => TateProductDenominator e l u z e' l' μ s :=
  Df_gen e l u z e' l' (S := fun _ : Par k m => s) (M := fun μ => μ) (differentiable_const s) differentiable_id
theorem Nf_ne (μ : Par k m) : ∃ T : ℝ, TateProductNumerator e l u z e' l' μ T ≠ 0 := by
  obtain ⟨T, -, hT⟩ := exT (ι := (RP k × Fin n × Fin m) ⊕ (CP k × Fin n × Fin m))
    (Sum.elim (fun p => u p.1 p.2.1 + μ.1 p.1 p.2.2) fun p => z p.1 p.2.1 + μ.2 p.1 p.2.2)
  refine ⟨T, mul_ne_zero ?_ ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
      inverseRealGammaFactor_ne_zero ?_
    simpa using hT (.inl (w, i, j))
  · refine Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
      inverseComplexGammaFactor_ne_zero ?_
    simpa using hT (.inr (w, i, j))
theorem Df_ne (μ : Par k m) : ∃ T : ℝ, TateProductDenominator e l u z e' l' μ T ≠ 0 := by
  obtain ⟨T, -, hT⟩ := exT (ι := Unit ⊕ (RP k × Fin n × Fin m) ⊕ (CP k × Fin n × Fin m))
    (Sum.elim (fun _ => -1) <| Sum.elim (fun p => -(u p.1 p.2.1 + μ.1 p.1 p.2.2)) fun p => -(z p.1 p.2.1 + μ.2 p.1 p.2.2))
  refine ⟨-T, mul_ne_zero ?_ ?_⟩
  · refine Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
      inverseRealGammaFactor_ne_zero ?_
    have := hT (.inr (.inl (w, i, j))); have := hT (.inl ())
    simp at *; linarith
  · refine Finset.prod_ne_zero_iff.2 fun w _ => Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ =>
      inverseComplexGammaFactor_ne_zero ?_
    have := hT (.inr (.inr (w, i, j))); have := hT (.inl ())
    simp at *; linarith
theorem prod_tateFactor_eq_numerator_div_denominator (u' : RP k → Fin m → ℂ) (z' : CP k → Fin m → ℂ) (s : ℂ) :
    (∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gR (e w i + e' w j) (u w i + u' w j) s) * (∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gC (l w i + l' w j) (z w i + z' w j) s) =
      ιc e l e' l' * (TateProductNumerator e l u z e' l' (u', z') s / TateProductDenominator e l u z e' l' (u', z') s) := by
  unfold BaseChangeAndInduction.gR BaseChangeAndInduction.gC TateProductNumerator TateProductDenominator ιc
  simp only [Finset.prod_div_distrib, Finset.prod_mul_distrib]
  ring
theorem reord {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ] (f : α → β → γ → ℂ) :
    ∏ j, ∏ w, ∏ i, f w i j = ∏ w, ∏ i, ∏ j, f w i j := by
  rw [Finset.prod_comm]; refine Finset.prod_congr rfl fun w _ => ?_; rw [Finset.prod_comm]
theorem hp' (μ : Par k m) (σ : Fin m → ℂ) (a b : Fin m → ℂ → ℂ) (c : Fin m → ℂ)
    (h : ∀ j s, a j s * ((∏ w, ∏ i, RankinSelbergTheory.iR (e w i + e' w j) (1 - s - (u w i + (μ.1 w j - σ j)))) *
      ∏ w, ∏ i, RankinSelbergTheory.iC (l w i + l' w j) (1 - s - (z w i + (μ.2 w j - σ j)))) =
      c j * b j s * ((∏ w, ∏ i, RankinSelbergTheory.iR (e w i + e' w j) (s + (u w i + (μ.1 w j - σ j)))) *
      ∏ w, ∏ i, RankinSelbergTheory.iC (l w i + l' w j) (s + (z w i + (μ.2 w j - σ j))))) (t : ℂ) :
    (∏ j, a j (t + σ j)) * TateProductDenominator e l u z e' l' μ t = (∏ j, c j) * (∏ j, b j (t + σ j)) * TateProductNumerator e l u z e' l' μ t := by
  have H : ∀ j, a j (t + σ j) * ((∏ w, ∏ i, RankinSelbergTheory.iR (e w i + e' w j) (1 - t - (u w i + μ.1 w j))) *
      ∏ w, ∏ i, RankinSelbergTheory.iC (l w i + l' w j) (1 - t - (z w i + μ.2 w j))) =
      c j * b j (t + σ j) * ((∏ w, ∏ i, RankinSelbergTheory.iR (e w i + e' w j) (t + (u w i + μ.1 w j))) *
      ∏ w, ∏ i, RankinSelbergTheory.iC (l w i + l' w j) (t + (z w i + μ.2 w j))) := fun j => by
    have := h j (t + σ j)
    have e1 : ∀ (x y : ℂ), 1 - (t + σ j) - (x + (y - σ j)) = 1 - t - (x + y) := fun x y => by ring
    have e2 : ∀ (x y : ℂ), t + σ j + (x + (y - σ j)) = t + (x + y) := fun x y => by ring
    simp only [e1, e2] at this; exact this
  have P := Finset.prod_congr rfl fun j (_ : j ∈ Finset.univ) => H j
  simp only [Finset.prod_mul_distrib] at P
  unfold TateProductNumerator TateProductDenominator
  rw [← reord, ← reord (fun w i j => RankinSelbergTheory.iC (l w i + l' w j) (1 - t - (z w i + μ.2 w j))),
    ← reord (fun w i j => RankinSelbergTheory.iR (e w i + e' w j) (t + (u w i + μ.1 w j))),
    ← reord (fun w i j => RankinSelbergTheory.iC (l w i + l' w j) (t + (z w i + μ.2 w j)))]
  rw [P]
theorem hp (μ : Par k m) (σ : Fin m → ℂ) (a b : Fin m → ℂ → ℂ)
    (h : ∀ j, ∃ c : ℂ, c ≠ 0 ∧ ∀ s, a j s * ((∏ w, ∏ i, RankinSelbergTheory.iR (e w i + e' w j) (1 - s - (u w i + (μ.1 w j - σ j)))) *
      ∏ w, ∏ i, RankinSelbergTheory.iC (l w i + l' w j) (1 - s - (z w i + (μ.2 w j - σ j)))) =
      c * b j s * ((∏ w, ∏ i, RankinSelbergTheory.iR (e w i + e' w j) (s + (u w i + (μ.1 w j - σ j)))) *
      ∏ w, ∏ i, RankinSelbergTheory.iC (l w i + l' w j) (s + (z w i + (μ.2 w j - σ j))))) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ t, (∏ j, a j (t + σ j)) * TateProductDenominator e l u z e' l' μ t = C * (∏ j, b j (t + σ j)) * TateProductNumerator e l u z e' l' μ t := by
  choose c hc h using h
  exact ⟨∏ j, c j, Finset.prod_ne_zero_iff.2 fun j _ => hc j, hp' e l u z e' l' μ σ a b c h⟩
end prod
end ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
end
end
section
open Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
open BaseChangeAndInduction

theorem zero_of_mul {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ} (hf : ContinuousOn f U) (hg : IsMeromorphicNowhereLocallyZero g)
    (H : ∀ t ∈ U, g t * f t = 0) : ∀ t ∈ U, f t = 0 := fun t ht => by
  have h1 : ∀ᶠ z in 𝓝[≠] t, g z ≠ 0 := (isMeromorphicNowhereLocallyZero_iff.1 hg t).2
  have h2 : ∀ᶠ z in 𝓝[≠] t, z ∈ U := nhdsWithin_le_nhds (hU.mem_nhds ht)
  have h3 : f =ᶠ[𝓝[≠] t] fun _ => 0 := by
    filter_upwards [h1, h2] with z a b using (mul_eq_zero.1 (H z b)).resolve_left a
  have c1 : Tendsto f (𝓝[≠] t) (𝓝 (f t)) := ((hf.continuousAt (hU.mem_nhds ht)).tendsto).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique c1 (tendsto_const_nhds.congr' h3.symm)

theorem half_open (X : ℝ) : IsOpen {t : ℂ | X < t.re} := isOpen_lt continuous_const Complex.continuous_re

theorem half_zero {X X' : ℝ} {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f {t | X < t.re}) (h : ∀ t : ℂ, X' < t.re → f t = 0) :
    ∀ t : ℂ, X < t.re → f t = 0 := by
  have an : AnalyticOnNhd ℂ f {t | X < t.re} := hf.analyticOnNhd (half_open X)
  set z₀ : ℂ := ((max X X' + 1 : ℝ) : ℂ)
  have hz : z₀ ∈ {t : ℂ | X < t.re} := by simp only [mem_setOf_eq, z₀, Complex.ofReal_re]; linarith [le_max_left X X']
  have ev : f =ᶠ[𝓝 z₀] 0 := by
    have : {t : ℂ | X' < t.re} ∈ 𝓝 z₀ := (half_open X').mem_nhds (by
      simp only [mem_setOf_eq, z₀, Complex.ofReal_re]; linarith [le_max_right X X'])
    filter_upwards [this] with t ht using h t ht
  intro t ht
  exact an.eqOn_zero_of_preconnected_of_eventuallyEq_zero (convex_halfSpace_re_gt X).isPreconnected hz ev ht

theorem ent_eq {f g : ℂ → ℂ} (hf : Differentiable ℂ f) (hg : Differentiable ℂ g) {X : ℝ}
    (h : ∀ t : ℂ, X < t.re → f t = g t) (s : ℂ) : f s = g s := by
  have := half_zero (X := min X s.re - 1) (X' := X) (f := fun t => f t - g t) (hf.sub hg).differentiableOn
    (fun t ht => sub_eq_zero.2 (h t ht)) s (by linarith [min_le_right X s.re])
  exact sub_eq_zero.1 this

theorem cont_t {X : ℝ} {Ψ Ψd N D A B : ℂ → ℂ} {C σ : ℂ}
    (hF : DifferentiableOn ℂ (fun t => C * N t * Ψ t - σ * Ψd (1 - t) * D t) {t | X < t.re}) (hB : IsMeromorphicNowhereLocallyZero B)
    (hHP : ∀ t, A t * D t = C * B t * N t) (hRel : ∃ x : ℝ, ∀ t : ℂ, x < t.re → A t * Ψ t = σ * Ψd (1 - t) * B t) :
    ∀ t : ℂ, X < t.re → C * N t * Ψ t = σ * Ψd (1 - t) * D t := by
  obtain ⟨x, hx⟩ := hRel
  have U : ∀ t : ℂ, max X x < t.re → C * N t * Ψ t - σ * Ψd (1 - t) * D t = 0 := by
    refine fun t ht => zero_of_mul (half_open (max X x)) (hF.continuousOn.mono fun t ht =>
      lt_of_le_of_lt (le_max_left X x) ht) hB (fun t ht => ?_) t ht
    have h1 := hHP t; have h2 := hx t (lt_of_le_of_lt (le_max_right X x) ht)
    linear_combination D t * h2 - Ψ t * h1
  intro t ht
  exact sub_eq_zero.1 (half_zero hF U t ht)

theorem fin {a b N D Ψ Ψd : ℂ → ℂ} {C K σ : ℂ} {X x : ℝ} (ha : Differentiable ℂ a) (hb : Differentiable ℂ b)
    (hN : Differentiable ℂ N) (hD : Differentiable ℂ D) (b0 : b ≠ 0) {zN zD : ℂ} (N0 : N zN ≠ 0) (D0 : D zD ≠ 0)
    (hΨd : IsMeromorphicNowhereLocallyZero fun t => Ψd (1 - t)) (hC : C ≠ 0) (hσ : σ ≠ 0)
    (h1 : ∀ t : ℂ, X < t.re → C * N t * Ψ t = K * Ψd (1 - t) * D t)
    (h2 : ∀ t : ℂ, x < t.re → a t * Ψ t = σ * Ψd (1 - t) * b t) :
    K ≠ 0 ∧ MeromorphicEq (a / b) fun s => C * σ / K * (N s / D s) := by
  have E : ∀ s, C * σ * N s * b s = K * a s * D s := by
    refine ent_eq (((hN.const_mul _).mul hb)) ((ha.const_mul _).mul hD) (X := max X x) fun t ht => ?_
    have := zero_of_mul (half_open (max X x)) (f := fun t => C * σ * N t * b t - K * a t * D t)
      ((((hN.const_mul _).mul hb).sub ((ha.const_mul _).mul hD)).continuous.continuousOn) hΨd (fun t ht => ?_) t ht
    · exact sub_eq_zero.1 this
    · have e1 := h1 t (lt_of_le_of_lt (le_max_left X x) ht); have e2 := h2 t (lt_of_le_of_lt (le_max_right X x) ht)
      linear_combination a t * e1 - C * N t * e2
  obtain ⟨zb, hzb⟩ := Function.ne_iff.1 b0
  have mb : IsMeromorphicNowhereLocallyZero b := isMeromorphicNowhereLocallyZero_of_entire hb hzb
  have mN : IsMeromorphicNowhereLocallyZero N := isMeromorphicNowhereLocallyZero_of_entire hN N0
  have mD : IsMeromorphicNowhereLocallyZero D := isMeromorphicNowhereLocallyZero_of_entire hD D0
  have K0 : K ≠ 0 := by
    rintro rfl
    obtain ⟨w, hw⟩ := (((isMeromorphicNowhereLocallyZero_iff.1 mN 0).2).and ((isMeromorphicNowhereLocallyZero_iff.1 mb 0).2)).exists
    have := E w
    simp only [zero_mul] at this
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hC hσ) hw.1) hw.2 this
  refine ⟨K0, (mb.ne.and mD.ne).mono fun s ⟨p, q⟩ => ?_⟩
  simp only [Pi.div_apply]
  rw [div_eq_iff p]
  field_simp
  linear_combination (E s).symm
end ArchimedeanWhittakerTheory.ArchimedeanWhittakerEstimates
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical ComplexConjugate Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArchimedeanWhittakerTheory.Coef
open AutomorphicRepresentationsGL AutomorphicRepresentationsGL.BadulescuRenardClassification RankinSelbergTheory
open LocalHarmonicAnalysis.Lr (MaximalCompactGL hm)
variable {K : Type} [Field K] [NumberField K] {m : ℕ}
instance ipR : IsProbabilityMeasure (hm (MaximalCompactGL ℝ m)) := LocalHarmonicAnalysis.Lr.isProbabilityMeasure_hm _
instance ipC : IsProbabilityMeasure (hm (MaximalCompactGL ℂ m)) := LocalHarmonicAnalysis.Lr.isProbabilityMeasure_hm _
instance isProbabilityMeasure_pi_orthogonal : IsProbabilityMeasure (Measure.pi fun _ : RP K => hm (MaximalCompactGL ℝ m)) := Measure.pi.instIsProbabilityMeasure _
instance isProbabilityMeasure_pi_unitary : IsProbabilityMeasure (Measure.pi fun _ : CP K => hm (MaximalCompactGL ℂ m)) := Measure.pi.instIsProbabilityMeasure _
instance ipK : IsProbabilityMeasure (μK K m) := by unfold μK; infer_instance
instance sfK : SFinite (μK K m) := @instSFiniteOfSigmaFinite _ _ _ (@IsFiniteMeasure.toSigmaFinite _ _ _ inferInstance)
def fP (fR : RP K → GL (Fin m) ℝ → ℂ) (fC : CP K → GL (Fin m) ℂ → ℂ) (g : ArchimedeanGL₃ K m) : ℂ :=
  (∏ w, fR w (g.1 w)) * ∏ w, fC w (g.2 w)
theorem sect_fP {e : RP K → Fin m → ℕ} {l : CP K → Fin m → ℤ} {μ : Par K m} {fR fC}
    (hR : ∀ w, Continuous (fR w) ∧ LocalHarmonicAnalysis.Lr.Eqv (fun i => chR (e w i) (μ.1 w i)) (fR w))
    (hC : ∀ w, Continuous (fC w) ∧ LocalHarmonicAnalysis.Lr.Eqv (fun i => chC (l w i) (μ.2 w i)) (fC w)) : Sect e l μ (fP fR fC) := by
  refine ⟨?_, fun b g hb => ?_⟩
  · unfold fP
    exact (continuous_finsetProd _ fun w _ => (hR w).1.comp ((continuous_apply w).comp continuous_fst)).mul
      (continuous_finsetProd _ fun w _ => (hC w).1.comp ((continuous_apply w).comp continuous_snd))
  · simp only [fP, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, cBI]
    rw [Finset.prod_congr rfl fun w _ => (hR w).2 (b.1 w) (g.1 w) (hb.1 w),
      Finset.prod_congr rfl fun w _ => (hC w).2 (b.2 w) (g.2 w) (hb.2 w), Finset.prod_mul_distrib,
      Finset.prod_mul_distrib]
    ring
variable (ν : Measure (ArchimedeanGL₃ K m))
def sm (a : ArchimedeanMatrixAlgebra₂ K m → ℂ) (f : ArchimedeanGL₃ K m → ℂ) (g : ArchimedeanGL₃ K m) : ℂ := ∫ h, a (rI h) * f (g * h) ∂ν
variable [ν.IsHaarMeasure]
theorem section_smoothing {e l μ f} (hf : Sect (K := K) (m := m) e l μ f) {a} (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).Test a) :
    Sect e l μ (sm ν a f) := by
  have hc := WhittakerModels.tc ha
  refine ⟨?_, fun b g hb => ?_⟩
  · have : sm ν a f = fun g => ∫ h in tsupport (fun h => a (rI h)), a (rI h) * f (g * h) ∂ν := funext fun g =>
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun h hh => by
        rw [image_eq_zero_of_notMem_tsupport hh, zero_mul]).symm
    rw [this]
    exact continuous_parametric_integral_of_continuous (f := fun g h => a (rI h) * f (g * h))
      ((hc.1.comp continuous_snd).mul (hf.1.comp (continuous_fst.mul continuous_snd))) hc.2
  · simp only [sm, mul_assoc, hf.2 b _ hb]
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun h => by ring)
theorem ckI : Continuous (kI (K := K) (m := m)) :=
  (continuous_pi fun w => continuous_subtype_val.comp ((continuous_apply w).comp continuous_fst)).prodMk
    (continuous_pi fun w => continuous_subtype_val.comp ((continuous_apply w).comp continuous_snd))
theorem integral_coefficient_eq_coefficient_smoothing {f : ArchimedeanGL₃ K m → ℂ} (hf : Continuous f) {F₀ : ArchimedeanMaximalCompact K m → ℂ} (hF : Continuous F₀) {a}
    (ha : (LocalHarmonicAnalysis.StrongMultiplicityOne₂.glL (RP K) (CP K) m).Test a) (g : ArchimedeanGL₃ K m) :
    ∫ h, a (rI h) * (∫ k, F₀ k * f (kI k * (g * h)) ∂μK K m) ∂ν = ∫ k, F₀ k * sm ν a f (kI k * g) ∂μK K m := by
  have hc := WhittakerModels.tc ha
  simp only [sm, ← integral_const_mul]
  have hcont : Continuous fun p : ArchimedeanGL₃ K m × ArchimedeanMaximalCompact K m => F₀ p.2 * f (kI p.2 * (g * p.1)) :=
    (hF.comp continuous_snd).mul (hf.comp ((ckI.comp continuous_snd).mul (continuous_const.mul continuous_fst)))
  obtain ⟨C, hC⟩ := (hc.2.prod (isCompact_univ (X := ArchimedeanMaximalCompact K m))).exists_bound_of_continuousOn hcont.continuousOn
  rw [integral_integral_swap]
  · refine integral_congr_ae (.of_forall fun k => integral_congr_ae (.of_forall fun h => ?_))
    beta_reduce
    rw [show kI k * (g * h) = kI k * g * h from (mul_assoc _ _ _).symm]; ring
  · refine Integrable.mono' (g := fun p => ‖a (rI p.1)‖ * C) ((hc.1.integrable_of_hasCompactSupport hc.2).norm.mul_const C
      |>.comp_fst _) ((hc.1.comp continuous_fst).mul hcont).aestronglyMeasurable (.of_forall fun p => ?_)
    show ‖a (rI p.1) * (F₀ p.2 * f (kI p.2 * (g * p.1)))‖ ≤ ‖a (rI p.1)‖ * C
    rw [norm_mul]
    by_cases hp : p.1 ∈ tsupport fun h => a (rI h)
    · exact mul_le_mul_of_nonneg_left (hC p ⟨hp, trivial⟩) (norm_nonneg _)
    · rw [image_eq_zero_of_notMem_tsupport hp]; simp
theorem integral_maximalCompact_prod (FR : RP K → MaximalCompactGL ℝ m → ℂ) (FC : CP K → MaximalCompactGL ℂ m → ℂ) :
    ∫ k, (∏ w, FR w (k.1 w)) * ∏ w, FC w (k.2 w) ∂μK K m = (∏ w, ∫ x, FR w x ∂hm _) * ∏ w, ∫ x, FC w x ∂hm _ := by
  rw [μK, integral_prod_mul (f := fun k : RP K → MaximalCompactGL ℝ m => ∏ w, FR w (k w)) (g := fun k : CP K → MaximalCompactGL ℂ m => ∏ w, FC w (k w)),
    integral_fintype_prod_eq_prod, integral_fintype_prod_eq_prod]
theorem coef_prod (C : ℂ) (fR f0R : RP K → GL (Fin m) ℝ → ℂ) (fC f0C : CP K → GL (Fin m) ℂ → ℂ) (g : ArchimedeanGL₃ K m) :
    C * ((∏ w, LocalHarmonicAnalysis.Lr.pr (f0R w) (fR w) (g.1 w)) * ∏ w, LocalHarmonicAnalysis.Lr.pr (f0C w) (fC w) (g.2 w)) =
      ∫ k, (C * ((∏ w, conj (f0R w (k.1 w).1)) * ∏ w, conj (f0C w (k.2 w).1))) * fP fR fC (kI k * g) ∂μK K m := by
  have : ∀ k : ArchimedeanMaximalCompact K m, (C * ((∏ w, conj (f0R w (k.1 w).1)) * ∏ w, conj (f0C w (k.2 w).1))) * fP fR fC (kI k * g) =
      C * ((∏ w, (fun w (x : MaximalCompactGL ℝ m) => conj (f0R w x.1) * fR w (x.1 * g.1 w)) w (k.1 w)) *
        ∏ w, (fun w (x : MaximalCompactGL ℂ m) => conj (f0C w x.1) * fC w (x.1 * g.2 w)) w (k.2 w)) := fun k => by
    simp only [fP, kI, Prod.fst_mul, Prod.snd_mul, Pi.mul_apply, Finset.prod_mul_distrib]; ring
  rw [integral_congr_ae (.of_forall this), integral_const_mul, integral_maximalCompact_prod (fun w (x : MaximalCompactGL ℝ m) => conj (f0R w x.1) * fR w (x.1 * g.1 w))
    (fun w (x : MaximalCompactGL ℂ m) => conj (f0C w x.1) * fC w (x.1 * g.2 w))]; rfl
end ArchimedeanWhittakerTheory.Coef
end
end
section
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.HeckeCharacterDensity
open AutomorphicRepresentationsGL RankinSelbergTheory
variable {K : Type} [Field K] [NumberField K]
def cr (e : RP K → ℕ) (u : RP K → ℂ) : IdeleGroup₃ K →* ℂˣ :=
  MonoidHom.mk' (fun x => ∏ w, Units.map (Loc.realCharHom (e w) (u w)) (x.1.1 w)) fun x y => by
    simp [Finset.prod_mul_distrib]
theorem coe_cr_eq_prod_chR (e : RP K → ℕ) (u : RP K → ℂ) (x : IdeleGroup₃ K) :
    (cr e u x : ℂ) = ∏ w, chR (e w) (u w) (x.1.1 w : ℝ) := by
  show ((∏ w, Units.map (Loc.realCharHom (e w) (u w)) (x.1.1 w) : ℂˣ) : ℂ) = _
  rw [Units.coe_prod]
  exact Finset.prod_congr rfl fun w _ => Loc.realCharHom_apply _ _ _
theorem continuous_cr (e : RP K → ℕ) (u : RP K → ℂ) : Continuous (cr (K := K) e u) := by
  refine Units.isEmbedding_val₀.continuous_iff.2 ?_
  have : (Units.val ∘ cr (K := K) e u) = fun x => ∏ w, Loc.realCharHom (e w) (u w) (x.1.1 w : ℝ) := funext fun x => by
    rw [Function.comp, coe_cr_eq_prod_chR]
    exact Finset.prod_congr rfl fun w _ => (Loc.realCharHom_apply _ _ _).symm
  rw [this]
  refine continuous_finsetProd _ fun w _ => ?_
  exact (Loc.contDiffOn_realCharHom (e w) (u w)).continuousOn.comp_continuous
    (Units.continuous_val.comp ((continuous_apply w).comp continuous_fst.fst)) fun x => Units.ne_zero _
def ct (e : RP K → ℕ) (l : CP K → ℤ) (t : (RP K → ℝ) × (CP K → ℝ)) : IdeleGroup₃ K →* ℂˣ :=
  cr e (fun w => t.1 w * Complex.I) * HeckeCharacterWeights₂.cc l fun w => t.2 w * Complex.I
theorem unitaryArchimedeanCharacter_val (e : RP K → ℕ) (l : CP K → ℤ) (t : (RP K → ℝ) × (CP K → ℝ)) (x : IdeleGroup₃ K) :
    (ct e l t x : ℂ) = (∏ w, chR (e w) (t.1 w * Complex.I) (x.1.1 w : ℝ)) *
      ∏ w, chC (l w) (t.2 w * Complex.I) (x.1.2 w : ℂ) := by
  rw [ct, MonoidHom.mul_apply, Units.val_mul, coe_cr_eq_prod_chR, HeckeCharacterWeights₂.cc_val]
theorem continuous_unitaryArchimedeanCharacter (e : RP K → ℕ) (l : CP K → ℤ) (t : (RP K → ℝ) × (CP K → ℝ)) : Continuous (ct (K := K) e l t) :=
  (continuous_cr _ _).mul (HeckeCharacterWeights₂.cc_cont _ _)
theorem norm_realCharacter_imaginary (e : ℕ) (t : ℝ) {x : ℝ} (h : x ≠ 0) : ‖chR e (t * Complex.I) x‖ = 1 := by
  rw [Loc.realChar_eq_complexChar, show (t * Complex.I) / 2 = ((t / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact HeckeCharacterWeights₂.norm_complexCharacter_imaginary_eq_one _ _ (Complex.ofReal_ne_zero.2 h)
theorem norm_ct_eq_one (e : RP K → ℕ) (l : CP K → ℤ) (t : (RP K → ℝ) × (CP K → ℝ)) (x : IdeleGroup₃ K) : ‖(ct e l t x : ℂ)‖ = 1 := by
  rw [ct, MonoidHom.mul_apply, Units.val_mul, norm_mul, HeckeCharacterWeights₂.cc_norm, mul_one, coe_cr_eq_prod_chR, norm_prod]
  exact Finset.prod_eq_one fun w _ => norm_realCharacter_imaginary _ _ (Units.ne_zero _)
def nm : ℂˣ →* ℂˣ := MonoidHom.mk' (fun z => Units.mk0 ((z : ℂ) / ‖(z : ℂ)‖)
    (div_ne_zero z.ne_zero (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.ne_zero)))) fun a b => Units.ext (by
  simp only [Units.val_mul, Units.val_mk0, norm_mul, Complex.ofReal_mul, div_mul_div_comm])
theorem complexNormalize_val_eq_div_norm (z : ℂˣ) : (nm z : ℂ) = (z : ℂ) / ‖(z : ℂ)‖ := rfl
theorem continuous_complexNormalize : Continuous nm := by
  refine Units.isEmbedding_val₀.continuous_iff.2 ?_
  exact Units.continuous_val.div (Complex.continuous_ofReal.comp Units.continuous_val.norm)
    fun z => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.ne_zero)
theorem norm_nm_eq_one (z : ℂˣ) : ‖(nm z : ℂ)‖ = 1 := by
  rw [complexNormalize_val_eq_div_norm, norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.ne_zero)]
theorem nm_eq_self_of_norm_eq_one {z : ℂˣ} (h : ‖(z : ℂ)‖ = 1) : nm z = z := Units.ext (by rw [complexNormalize_val_eq_div_norm, h]; simp)
theorem valuation_lt_one_of_norm_lt_one (v : AdelicSymplecticBasics.Pl K) {q : K} (h : ‖AdelicSymplecticBasics.toV v q‖ < 1) : v.valuation K q < 1 := by
  by_cases q0 : q = 0
  · simp [q0]
  · by_contra hc
    have h1 : v.valuation K q⁻¹ ≤ 1 := by
      rw [map_inv₀]; exact inv_le_one_of_one_le₀ (not_lt.1 hc)
    have h2 := (LocalHarmonicAnalysis.WeilRepresentationPresentation.norm_toV_le_one_iff v _).2 h1
    rw [map_inv₀, norm_inv] at h2
    have h0 : 0 < ‖AdelicSymplecticBasics.toV v q‖ := norm_pos_iff.2 ((map_ne_zero _).2 q0)
    exact absurd ((one_lt_inv₀ h0).2 h) (not_lt.2 h2)
theorem val_one (v : AdelicSymplecticBasics.Pl K) {q : Kˣ} (h : ‖AdelicSymplecticBasics.toV v (q : K)‖ = 1) : v.valuation K (q : K) = 1 := by
  refine le_antisymm ((LocalHarmonicAnalysis.WeilRepresentationPresentation.norm_toV_le_one_iff v _).1 h.le) ?_
  have h1 := (LocalHarmonicAnalysis.WeilRepresentationPresentation.norm_toV_le_one_iff v (q : K)⁻¹).1 (by rw [map_inv₀, norm_inv, h, inv_one])
  rw [map_inv₀] at h1
  exact (inv_le_one₀ (zero_lt_iff.2 (by simp))).1 h1
theorem hecke_of (c : IdeleGroup₃ K →* ℂˣ) (hc : Continuous c) (hn : ∀ x, ‖(c x : ℂ)‖ = 1) {n : ℕ} (n0 : 0 < n)
    (h : ∀ u : (𝓞 K)ˣ, c (HeckeCharacterWeights₂.integerUnitsToIdeles K u) ^ n = 1) :
    ∃ χ : Hecke K, ArchimedeanWhittakerTheory.UHe χ ∧ ∀ x : (RP K → ℝˣ) × (CP K → ℂˣ), χ.χ (x, 1) = c (x, 1) := by
  obtain ⟨T, -, hT⟩ := chevalley_congruence K ∅ ∅ n n0
  let V : Subgroup (FiniteAdeles₄ K)ˣ := IntegralFiniteAdeleUnits K ⊓ ⨅ t ∈ T, Uf t (zero_lt_one (α := ℝ))
  have mV : ∀ a, a ∈ V ↔ a ∈ IntegralFiniteAdeleUnits K ∧ ∀ t ∈ T, a ∈ Uf t (zero_lt_one (α := ℝ)) := fun a => by
    simp only [V, Subgroup.mem_inf, Subgroup.mem_iInf]
  have hV : IsOpen (V : Set (FiniteAdeles₄ K)ˣ) := by
    have : (V : Set (FiniteAdeles₄ K)ˣ) = (IntegralFiniteAdeleUnits K : Set (FiniteAdeles₄ K)ˣ) ∩ ⋂ t ∈ T, (Uf t (zero_lt_one (α := ℝ)) : Set (FiniteAdeles₄ K)ˣ) := by
      ext a
      simp only [SetLike.mem_coe, mV, Set.mem_inter_iff, Set.mem_iInter]
    rw [this]
    exact isOpen_integralFiniteAdeleUnits.inter (isOpen_biInter_finset fun t _ => isOpen_Uf t _)
  let U : Subgroup (IdeleGroup₃ K) := V.comap (MonoidHom.snd _ _)
  obtain ⟨χ₀, c1, c2, c3⟩ := extend_char (A := IdeleGroup₃ K) U (principalIdele₂ K).range (hV.preimage continuous_snd)
    (c.comp U.subtype) (hc.comp continuous_subtype_val) fun u ⟨a, ha⟩ => by
      have hu : (principalIdele₂ K a).2 ∈ V := by rw [ha]; exact u.2
      obtain ⟨h1, h2⟩ := (mV _).1 hu
      have hU1 : ∀ v : AdelicSymplecticBasics.Pl K, ‖AdelicSymplecticBasics.toV v (a : K)‖ = 1 := fun v => mem_integralFiniteAdeleUnits_iff.1 h1 v
      obtain ⟨b, hb⟩ := hT a (fun v _ => val_one v (hU1 v)) fun t ht => valuation_lt_one_of_norm_lt_one t (by
        rw [map_sub, map_one]; exact (h2 t ht).2)
      have hb1 : ∀ v : AdelicSymplecticBasics.Pl K, ‖AdelicSymplecticBasics.toV v (b : K)‖ = 1 := fun v => by
        refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) n0.ne').1 ?_
        rw [← norm_pow, ← map_pow, ← Units.val_pow_eq_pow_val, ← hb]; exact hU1 v
      obtain ⟨p, hp⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of (q := (b : K)) fun v => (hb1 v).le
      obtain ⟨q, hq⟩ := LocalHarmonicAnalysis.WeilRepresentationPresentation.int_of (q := (b : K)⁻¹) fun v => by
        rw [map_inv₀, norm_inv, hb1, inv_one]
      have e : p * q = 1 := RingOfIntegers.ext (by simp [hp, hq])
      have e' : HeckeCharacterWeights₂.integerUnitsToIdeles K (Units.mkOfMulEqOne p q e) = principalIdele₂ K b :=
        congrArg (principalIdele₂ K) (Units.ext hp)
      show c u.1 = 1
      rw [← ha, hb, map_pow, ← e', map_pow]
      exact h _
  refine ⟨⟨nm.comp χ₀, continuous_complexNormalize.comp c1, fun a => ?_⟩, fun x => norm_nm_eq_one _, fun x => ?_⟩
  · show nm (χ₀ (principalIdele₂ K a)) = 1
    rw [c2 _ ⟨a, rfl⟩, map_one]
  · show nm (χ₀ (x, 1)) = c (x, 1)
    have := c3 ⟨(x, 1), show (1 : (FiniteAdeles₄ K)ˣ) ∈ V from one_mem _⟩
    rw [show χ₀ (x, 1) = c (x, 1) from this]
    exact nm_eq_self_of_norm_eq_one (hn _)
end ArchimedeanWhittakerTheory.HeckeCharacterDensity
end
end
section
open NumberField IsDedekindDomain Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.HeckeCharacterDensity
open AutomorphicRepresentationsGL RankinSelbergTheory
open NumberField.Units NumberField.Units.dirichletUnitTheorem
variable {K : Type} [Field K] [NumberField K]
def ph (t : (RP K → ℝ) × (CP K → ℝ)) (u : (𝓞 K)ˣ) : ℝ :=
  (∑ w : RP K, t.1 w * ((w.1.mult : ℝ) * Real.log (w.1 (u : K)))) +
    ∑ w : CP K, t.2 w * ((w.1.mult : ℝ) * Real.log (w.1 (u : K)))
theorem realCharacter_imaginary_eq_mul_exp (e : ℕ) (t : ℝ) {x : ℝ} (h : x ≠ 0) :
    chR e (t * Complex.I) x = chR e 0 x * Complex.exp ((t * Real.log |x| : ℝ) * Complex.I) := by
  have h' : ((|x| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (abs_ne_zero.2 h)
  simp only [chR, Complex.cpow_zero, mul_one]
  rw [Complex.cpow_def_of_ne_zero h', ← Complex.ofReal_log (abs_nonneg x)]
  congr 2
  push_cast; ring
theorem complexCharacter_imaginary_eq_mul_exp (k : ℤ) (t : ℝ) {z : ℂ} (h : z ≠ 0) :
    chC k (t * Complex.I) z = chC k 0 z * Complex.exp ((t * (2 * Real.log ‖z‖) : ℝ) * Complex.I) := by
  rw [Loc.complexChar_eq_zpow_mul_exp _ _ h, Loc.complexChar_eq_zpow_mul_exp _ _ h]
  simp only [mul_zero, Complex.exp_zero, mul_one]
  congr 2
  push_cast; ring
theorem abs_globalUnit_real_place (u : (𝓞 K)ˣ) (w : RP K) : |((HeckeCharacterWeights₂.integerUnitsToIdeles K u).1.1 w : ℝ)| = w.1 (u : K) :=
  InfinitePlace.norm_embedding_of_isReal w.2 _
theorem unitaryArchimedeanCharacter_globalUnit (e : RP K → ℕ) (l : CP K → ℤ) (t : (RP K → ℝ) × (CP K → ℝ)) (u : (𝓞 K)ˣ) :
    (ct e l t (HeckeCharacterWeights₂.integerUnitsToIdeles K u) : ℂ) = (ct e l 0 (HeckeCharacterWeights₂.integerUnitsToIdeles K u) : ℂ) * Complex.exp (ph t u * Complex.I) := by
  rw [unitaryArchimedeanCharacter_val, unitaryArchimedeanCharacter_val, ph]
  push_cast
  rw [add_mul, Complex.exp_add, Finset.sum_mul, Finset.sum_mul, Complex.exp_sum, Complex.exp_sum,
    mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  simp only [Prod.fst_zero, Prod.snd_zero, Pi.zero_apply, Complex.ofReal_zero, zero_mul]
  congr 1
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [realCharacter_imaginary_eq_mul_exp _ _ (Units.ne_zero _), abs_globalUnit_real_place, InfinitePlace.mult_isReal w]
    push_cast; simp
  · refine Finset.prod_congr rfl fun w _ => ?_
    rw [complexCharacter_imaginary_eq_mul_exp _ _ (Units.ne_zero _), HeckeCharacterWeights₂.norm_integerUnitsToIdeles_complex, InfinitePlace.mult_isComplex w]
    push_cast; rfl
theorem ph_eq_sum_mul_log (t : InfinitePlace K → ℝ) (u : (𝓞 K)ˣ) :
    ph (fun w => t w.1, fun w => t w.1) u = ∑ w, t w * ((w.mult : ℝ) * Real.log (w (u : K))) := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace K => w.IsReal), ph]
  congr 1
  · refine Finset.sum_congr ?_ fun w _ => rfl
    ext w; simp
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight (p := fun w : InfinitePlace K => w.IsComplex) (q := fun w => ¬ w.IsReal)
    fun w => InfinitePlace.not_isReal_iff_isComplex.symm)
    (fun w : CP K => t w.1 * ((w.1.mult : ℝ) * Real.log (w.1 (u : K))))
    (fun w : {w : InfinitePlace K // ¬ w.IsReal} => t w.1 * ((w.1.mult : ℝ) * Real.log (w.1 (u : K)))) fun w => rfl
def Lam : ((RP K → ℝ) × (CP K → ℝ)) →ₗ[ℝ] (Fin (rank K) → ℝ) where
  toFun t j := ph t (fundSystem K j)
  map_add' a b := by
    ext j
    simp only [ph, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c a := by
    ext j
    simp only [ph, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add,
      Finset.mul_sum, mul_assoc]
theorem Lam_apply (t : (RP K → ℝ) × (CP K → ℝ)) (j) : Lam t j = ph t (fundSystem K j) := rfl
theorem Lam_surj : Function.Surjective (Lam (K := K)) := fun y => by
  let b := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let l : Module.Dual ℝ (logSpace K) := ∑ i, y i • b.coord i
  let t : InfinitePlace K → ℝ := fun w => if e : w = w₀ then 0 else l (Pi.single ⟨w, e⟩ 1)
  refine ⟨(fun w => t w.1, fun w => t w.1), funext fun j => ?_⟩
  rw [Lam_apply, ph_eq_sum_mul_log]
  have e1 : ∑ w, t w * ((w.mult : ℝ) * Real.log (w ((fundSystem K j : (𝓞 K)ˣ) : K))) =
      l (logEmbedding K (Additive.ofMul (fundSystem K j))) := by
    rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀, LinearMap.pi_apply_eq_sum_univ l (logEmbedding K (Additive.ofMul (fundSystem K j)))]
    simp only [t, dite_true, zero_mul, zero_add]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [dif_neg w.2, logEmbedding_component, mul_comm,
      show (fun i => if w = i then (1 : ℝ) else 0) = Pi.single w 1 from funext fun i => by simp [Pi.single_apply, eq_comm]]
    simp
  have e2 : ((basisUnitLattice K j : unitLattice K) : logSpace K) = b j := by
    simp [b]
  rw [e1, logEmbedding_fundSystem, e2]
  simp [l, LinearMap.sum_apply, Module.Basis.coord_apply, Finsupp.single_apply]
theorem fin_units (e : RP K → ℕ) (l : CP K → ℤ) (t : (RP K → ℝ) × (CP K → ℝ)) (θ : Fin (rank K) → ℝ)
    (q : Fin (rank K) → ℚ) (hθ : ∀ j, (ct e l 0 (HeckeCharacterWeights₂.integerUnitsToIdeles K (fundSystem K j)) : ℂ) = Complex.exp (θ j * Complex.I))
    (h : ∀ j, 2 * Real.pi * (q j : ℝ) = ph t (fundSystem K j) + θ j) :
    ∃ n : ℕ, 0 < n ∧ ∀ u : (𝓞 K)ˣ, ct e l t (HeckeCharacterWeights₂.integerUnitsToIdeles K u) ^ n = 1 := by
  let g : (𝓞 K)ˣ →* ℂˣ := (ct e l t).comp (HeckeCharacterWeights₂.integerUnitsToIdeles K)
  have hj : ∀ j, g (fundSystem K j) ^ (q j).den = 1 := fun j => Units.ext (by
    have e1 : (g (fundSystem K j) : ℂ) = Complex.exp ((2 * Real.pi * (q j : ℝ) : ℝ) * Complex.I) := by
      show (ct e l t (HeckeCharacterWeights₂.integerUnitsToIdeles K (fundSystem K j)) : ℂ) = _
      rw [unitaryArchimedeanCharacter_globalUnit, hθ, ← Complex.exp_add, h]
      congr 1; push_cast; ring
    have e2 : ((q j : ℚ) : ℂ) * ((q j).den : ℂ) = ((q j).num : ℂ) := by
      exact_mod_cast Rat.mul_den_eq_num (q j)
    rw [Units.val_pow_eq_pow_val, e1, ← Complex.exp_nat_mul, Units.val_one,
      show (((q j).den : ℕ) : ℂ) * (((2 * Real.pi * (q j : ℝ) : ℝ) : ℂ) * Complex.I) =
        ((q j).num : ℂ) * (2 * Real.pi * Complex.I) by
        rw [← e2]; push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I _)
  let D := ∏ j, (q j).den
  let N := Nat.card (torsion K)
  have hD : ∀ j, g (fundSystem K j) ^ D = 1 := fun j => by
    obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (q j).den) (Finset.mem_univ j)
    rw [show D = (q j).den * m from hm, pow_mul, hj, one_pow]
  refine ⟨N * D, Nat.mul_pos Nat.card_pos (Finset.prod_pos fun j _ => (q j).den_pos), fun u => ?_⟩
  show g u ^ (N * D) = 1
  obtain ⟨⟨ζ, x⟩, hu, -⟩ := exist_unique_eq_mul_prod K u
  have hz : g (ζ : (𝓞 K)ˣ) ^ N = 1 := by
    rw [← map_pow]
    have : ζ ^ N = 1 := pow_card_eq_one'
    rw [show (ζ : (𝓞 K)ˣ) ^ N = 1 from congrArg Subtype.val this, map_one]
  have hu' : u = ζ * ∏ i, fundSystem K i ^ x i := hu
  rw [hu', map_mul, map_prod, mul_pow, pow_mul, hz, one_pow, one_mul, ← Finset.prod_pow]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [map_zpow, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, pow_mul', hD]
  simp
theorem dense_rat : Dense (Set.pi univ fun _ : Fin (rank K) => Set.range fun q : ℚ => 2 * Real.pi * (q : ℝ)) := by
  refine dense_pi _ fun j _ => ?_
  have h0 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hs : Function.Surjective fun x : ℝ => 2 * Real.pi * x := fun y =>
    ⟨y / (2 * Real.pi), mul_div_cancel₀ _ h0⟩
  exact hs.denseRange.comp Rat.denseRange_cast (continuous_const.mul continuous_id)
theorem heckeInfinityTypeDensity_holds : ArchimedeanWhittakerTheory.HeckeInfinityTypesDense := fun K _ _ e l => by
  let θ : Fin (rank K) → ℝ := fun j => Complex.arg (ct e l 0 (HeckeCharacterWeights₂.integerUnitsToIdeles K (fundSystem K j)))
  have hθ : ∀ j, (ct e l 0 (HeckeCharacterWeights₂.integerUnitsToIdeles K (fundSystem K j)) : ℂ) = Complex.exp (θ j * Complex.I) := fun j => by
    have := Complex.norm_mul_exp_arg_mul_I (ct e l 0 (HeckeCharacterWeights₂.integerUnitsToIdeles K (fundSystem K j)) : ℂ)
    rw [norm_ct_eq_one] at this
    simpa using this.symm
  have ho : IsOpenMap fun t : (RP K → ℝ) × (CP K → ℝ) => Lam t + θ :=
    (Homeomorph.addRight θ).isOpenMap.comp (LinearMap.isOpenMap_of_finiteDimensional _ Lam_surj)
  refine (dense_rat.preimage ho).mono fun t ht => ?_
  choose q hq using fun j => ht j (mem_univ j)
  obtain ⟨n, n0, hn⟩ := fin_units e l t θ q hθ hq
  obtain ⟨χ, c1, c2⟩ := hecke_of (ct e l t) (continuous_unitaryArchimedeanCharacter e l t) (norm_ct_eq_one e l t) n0 hn
  refine ⟨χ, c1, fun x => ?_⟩
  rw [c2, unitaryArchimedeanCharacter_val]
end ArchimedeanWhittakerTheory.HeckeCharacterDensity
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
open AutomorphicRepresentationsGL RankinSelbergTheory
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct)
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {ν : Measure (ArchimedeanGL₃ K n)} [SFinite ν]
def psK (ν : Measure (ArchimedeanGL₃ K n)) (κ : ArchimedeanGL₃ K n → ℂ) (φ : G K n → ℂ) (y : G K n) : ℂ := ∫ x, κ x * φ (y * (x, 1)) ∂ν
variable {κ : ArchimedeanGL₃ K n → ℂ} {φ : G K n → ℂ} {B : ℝ}
theorem continuous_archimedean_right_translate (hc : Continuous φ) : Continuous fun q : G K n × ArchimedeanGL₃ K n => φ (q.1 * (q.2, 1)) := by
  fun_prop
theorem fubini_kernel_convolution (hκ : Integrable κ ν) (hc : Continuous φ) (hb : ∀ g, ‖φ g‖ ≤ B) {X : Type} [MeasurableSpace X]
    (l : Measure X) [IsFiniteMeasure l] {p : X → G K n} {η : X → ℂ} (hp : Measurable p) (hη : Integrable η l) :
    ∫ z, psK ν κ φ (p z) * η z ∂l = ∫ x, ∫ z, κ x * φ (p z * (x, 1)) * η z ∂l ∂ν := by
  simp only [psK, ← integral_mul_const]
  refine integral_integral_swap (f := fun z x => κ x * φ (p z * (x, 1)) * η z) ?_
  have hm : AEStronglyMeasurable (fun q : X × ArchimedeanGL₃ K n => κ q.2 * φ (p q.1 * (q.2, 1)) * η q.1) (l.prod ν) :=
    (hκ.1.comp_snd.mul ((continuous_archimedean_right_translate hc).measurable.comp (hp.prodMap measurable_id)).aestronglyMeasurable).mul hη.1.comp_fst
  refine ((hη.norm.mul_prod hκ.norm).const_mul B).mono' hm (.of_forall fun q => ?_)
  dsimp only [Function.uncurry]
  rw [norm_mul, norm_mul]
  have := hb (p q.1 * (q.2, 1))
  have h1 := norm_nonneg (κ q.2); have h2 := norm_nonneg (η q.1)
  nlinarith [mul_nonneg h1 h2]
theorem continuous_kernelSmoothing (hκ : Integrable κ ν) (hc : Continuous φ) (hb : ∀ g, ‖φ g‖ ≤ B) : Continuous (psK ν κ φ) := by
  refine continuous_of_dominated (bound := fun x => ‖κ x‖ * B) (fun y => ?_) (fun y => .of_forall fun x => ?_)
    (hκ.norm.mul_const B) (.of_forall fun x => ?_)
  · exact hκ.1.mul ((continuous_archimedean_right_translate hc).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hb _) (norm_nonneg _)
  · exact continuous_const.mul ((continuous_archimedean_right_translate hc).comp (continuous_id.prodMk continuous_const))
theorem kernelSmoothing_weakLimit_translates (hκ : Integrable κ ν) (hc : Continuous φ) (hb : ∀ g, ‖φ g‖ ≤ B) :
    A1.InWeakClosure (range fun x : ArchimedeanGL₃ K n => fun y => κ x * φ (y * (x, 1))) (psK ν κ φ) := by
  intro X _ l _ p η hp hη h
  rw [fubini_kernel_convolution hκ hc hb l hp hη]
  simp only [h _ (mem_range_self _), integral_zero]
theorem cuspidal_kernelSmoothing (hκ : Integrable κ ν) (hφ : Cu φ) (hb : ∀ g, ‖φ g‖ ≤ B) : Cu (psK ν κ φ) :=
  (kernelSmoothing_weakLimit_translates hκ hφ.cont hb).cu (continuous_kernelSmoothing hκ hφ.cont hb) (forall_mem_range.2 fun x => A1.isBoundedCuspidal_rightTranslate hφ (κ x) (x, 1))
theorem whittaker_kernelSmoothing_eq_integral {χ : AddChar (AdeleRingProduct K) ℂ} (h : LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsNondegenerateAdeleCharacter χ) (hκ : Integrable κ ν) (hc : Continuous φ)
    (hb : ∀ g, ‖φ g‖ ≤ B) (j g) : PartialWhittakerCoefficient χ j (psK ν κ φ) g = ∫ x, κ x * PartialWhittakerCoefficient χ j φ (g * (x, 1)) ∂ν := by
  have : IsFiniteMeasure ((LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K j).restrict (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K j)) := ⟨by simp [(LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV (F := K) (n := n) j).2.2.1]⟩
  have i := (LocalHarmonicAnalysis.StrongMultiplicityOne₂.qV j).integrableOn (A1.continuous_whittakerIntegrand₂ h (φ := fun _ => 1) continuous_const j g)
  simp only [one_mul] at i
  rw [PartialWhittakerCoefficient, fubini_kernel_convolution hκ hc hb _ (p := fun u : LocalHarmonicAnalysis.StrongMultiplicityOne₂.AdelicColumnRadical n K j => u.1.1 * g) (by fun_prop : Continuous _).measurable i]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [PartialWhittakerCoefficient, ← integral_const_mul, mul_assoc]
end ArchimedeanWhittakerTheory.ArchimedeanHeightBounds
end
end
