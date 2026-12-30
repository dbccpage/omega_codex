import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.SimpleSupercuspidalType
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.EqualRankStatements
import Gln.Functoriality.SmallRank.Statements.Functoriality.MainTheorems
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.HeckeEigenvalueBound
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Algebra.DedekindDomains.CompletionIntegersAdicComplete
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.IwasawaDecomposition
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.MinimalPolynomial
section
open NumberField Matrix MeasureTheory Polynomial Filter Topology Asymptotics
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ finitePlaceEmbeddingGL)
open SimpleTraceFormula (cp GF FiniteAdelicGLAwayFrom₂ SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
section loc
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def oI (f : GLv (Fin n) v → ℂ) (Φ : (Fin n → Fv F v) → ℂ) (γ : GLv (Fin n) v) (ξ : Fin n → Fv F v) (s : ℂ)
    (x : GLv (Fin n) v) : ℂ := f (x⁻¹ * γ * x) * Φ (ξ ᵥ* x.val) * (‖x.val.det‖ : ℂ) ^ s
def Diag (γ : GLv (Fin n) v) : Prop := ∃ l : Fin n → Fv F v, Function.Injective l ∧ γ.val.charpoly = ∏ i, (X - C (l i))
def Spl (γ : GLv (Fin n) v) : Prop := ∃ l : Fin n → Fv F v, Function.Injective l ∧ (∀ i, ‖l i - 1‖ < 1) ∧
  γ.val.charpoly = ∏ i, (X - C (l i))
def MatrixCongruenceIndicator (γ : GLv (Fin n) v) (m : ℕ) (g : GLv (Fin n) v) : ℂ := if ∀ i j, ‖(g.val - γ.val) i j‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m then 1 else 0
def VectorCongruenceIndicator (ξ : Fin n → Fv F v) (m : ℕ) (ζ : Fin n → Fv F v) : ℂ := if ∀ i, ‖ζ i - ξ i‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m then 1 else 0
variable (v) in
def gv (γ : GL (Fin n) F) : GLv (Fin n) v := cp v (rationalToAdelicGL₄ F _ γ).2
variable (v) in
def xv (ξ : Fin n → F) : Fin n → Fv F v := fun i => algebraMap F _ (ξ i)
def adF (x : GF F n) : ℝ := RankinSelbergTheory.ad (K := F) (ι := Fin n) (1, x)
def oS (S : Finset (Pl F)) (γ : GL (Fin n) F) (ξ : Fin n → F) (s : ℂ) (x : FiniteAdelicGLAwayFrom₂ n S) : ℂ :=
  (if ∀ w ∉ S, (cp w x.1)⁻¹ * gv w γ * cp w x.1 ∈ SymplecticTransfer.IntegralGLSubgroup w (Fin n) ∧ ‖xv w ξ ᵥ* (cp w x.1).val‖ ≤ 1 then 1 else 0) *
    (adF x.1 : ℂ) ^ s
variable {K : Type} [Field K] [NumberField K] [Algebra F K]
def mat (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (θ : 𝓞 K) : Matrix (Fin n) (Fin n) F := of fun i j => (b.repr (θ * b i) j : F)
def vec (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) : Fin n → F := fun j => (b.repr 1 j : F)
end loc
def SplitOrbitalIntegralRationality : Prop := SimpleTraceFormula.Loc fun F _ _ v n _ _ μ _ => ∀ (f : GLv (Fin n) v → ℂ) (Φ : (Fin n → Fv F v) → ℂ) γ ξ, IsLocallyConstantCompactSupport₂ f →
  (∀ x, IsAlgebraic ℚ (f x)) → Φ ∈ SymplecticTransfer.SchwartzBruhatSpace n v → (∀ x, IsAlgebraic ℚ (Φ x)) → Diag γ → (cyc γ.val ξ).det ≠ 0 →
  ∃ (c : ℝ) (j : ℤ) (P : ℂ[X]), 0 < c ∧ (∀ i, IsAlgebraic ℚ (P.coeff i)) ∧ ∀ s : ℂ, 0 < s.re → Integrable (oI f Φ γ ξ s) μ ∧
    (1 - (SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ n * ∫ x, oI f Φ γ ξ s x ∂μ = c * ((SymplecticTransfer.qv v : ℂ) ^ (-s)) ^ j * P.eval ((SymplecticTransfer.qv v : ℂ) ^ (-s))
def LocalLowestTerm : Prop := SimpleTraceFormula.Loc fun F _ _ v n _ _ μ _ => 2 ≤ n → ∃ t : SimpleSupercuspidalType v n, (∀ x, IsAlgebraic ℚ (t.f 0 x)) ∧ ∀ γ ξ, Spl γ →
  (cyc γ.val ξ).det ≠ 0 → (∀ s : ℂ, 0 < s.re → Integrable (oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s) μ) →
  ∃ s : ℂ, 0 < s.re ∧ ∫ x, oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s x ∂μ ≠ 0
def LocalCuspidalFunctionPlace : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ), 2 ≤ n → ∃ t : SimpleSupercuspidalType v n,
  ∀ [MeasurableSpace (GLv (Fin n) v)] [SimpleTraceFormula.LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] γ ξ, Spl γ →
  (cyc γ.val ξ).det ≠ 0 → (∀ s : ℂ, 0 < s.re → Integrable (oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s) μ) ∧
    DifferentiableOn ℂ (fun s => ∫ x, oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s x ∂μ) {s | 0 < s.re} ∧
    ∀ s : ℂ, 0 < s.re → ¬ IsAlgebraic ℚ ((SymplecticTransfer.qv v : ℂ) ^ (-s)) → ∫ x, oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) γ ξ s x ∂μ ≠ 0
def LocalOtherBadPlaces : Prop := ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (n : ℕ) (γ : GLv (Fin n) v) (ξ : Fin n → Fv F v),
  SymplecticTransfer.IsIntegralMatrix₃ v γ.val → ‖ξ‖ ≤ 1 → (cyc γ.val ξ).det ≠ 0 → ∃ m₀ : ℕ, ∀ m ≥ m₀, IsLocallyConstantCompactSupport₂ (MatrixCongruenceIndicator γ m) ∧ BiInv (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m) (MatrixCongruenceIndicator γ m) ∧
    (∀ g : GLv (Fin n) v, MatrixCongruenceIndicator 1 m g ≠ 0 ↔ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m) ∧ VectorCongruenceIndicator ξ m ∈ SymplecticTransfer.SchwartzBruhatSpace n v ∧
    ∀ [MeasurableSpace (GLv (Fin n) v)] [SimpleTraceFormula.LG (GLv (Fin n) v)] (μ : Measure (GLv (Fin n) v)) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ], ∃ c : ℝ, 0 < c ∧
      ∀ s, Integrable (oI (MatrixCongruenceIndicator γ m) (VectorCongruenceIndicator ξ m) γ ξ s) μ ∧ ∫ x, oI (MatrixCongruenceIndicator γ m) (VectorCongruenceIndicator ξ m) γ ξ s x ∂μ = c
def ClassNumberOneGL : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] (n : ℕ) (x : GF F n),
  ∃ δ : GL (Fin n) F, ∀ v, (gv v δ)⁻¹ * cp v x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)
open SimpleTraceFormula in
def GoodPlacesPartialZeta : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsPrincipalIdealRing (𝓞 F)] [Field K] [NumberField K] [Algebra F K]
  (n : ℕ) (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (θ : 𝓞 K) (γ : GL (Fin n) F) (S : Finset (Pl F)) (μ : Measure (FiniteAdelicGLAwayFrom₂ n S)),
  γ.val = mat b θ → (∀ v ∉ S, ‖(gv v γ).val.det‖ = 1 ∧ ‖(cyc (gv v γ).val (xv v (vec b))).det‖ = 1) → μ.IsHaarMeasure →
  ∃ (c : ℝ) (T : Finset (Pl K)), 0 < c ∧ ∀ s : ℂ, 1 < s.re → Integrable (oS S γ (vec b) s) μ ∧
    ∫ x, oS S γ (vec b) s x ∂μ = c * (dedekindZeta K s * ∏ w ∈ T, (1 - (SymplecticTransfer.qv w : ℂ) ^ (-s)))
def DegreeOneFieldProperties : Prop := ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = 1 → IsTotallyReal F ∧ Nonempty (Unique (RP F)) ∧
  IsEmpty (CP F) ∧ IsPrincipalIdealRing (𝓞 F) ∧ (∀ v : Pl F, ∃ p : ℕ, p.Prime ∧ SymplecticTransfer.qv v = p) ∧
  (Function.Injective fun v : Pl F => SymplecticTransfer.qv v) ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta F s = riemannZeta s ∧
    HasProd (fun v : Pl F => (1 - (SymplecticTransfer.qv v : ℂ) ^ (-s))⁻¹) (riemannZeta s)
def Theta : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (n : ℕ)
  (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (w : RP F), ∃ V : Set (Pl F), V.Infinite ∧ ∀ v ∈ V, ∃ (θ : 𝓞 K) (γ : GL (Fin n) F),
    γ.val = mat b θ ∧ Irreducible γ.val.charpoly ∧ (cyc γ.val (vec b)).det ≠ 0 ∧ Spl (gv v γ) ∧
    Sep ((rationalToAdelicGL₄ F _ γ).1.1 w).val.charpoly
def IsZetaDivisibleInStrip (E : ℂ → ℂ) : Prop := ∀ s₀ : ℂ, 0 < s₀.re → s₀.re < 1 → E =O[𝓝 s₀] riemannZeta
def ZetaDivisibilityClosure : Prop := (∀ (ι : Type) (l : Filter ι) (E : ι → ℂ → ℂ) (G : ℂ → ℂ), l.NeBot → (∀ i, Differentiable ℂ (E i) ∧ IsZetaDivisibleInStrip (E i)) →
    TendstoLocallyUniformly E G l → IsZetaDivisibleInStrip G) ∧
  (∀ E : ℂ → ℂ, Differentiable ℂ E → (∀ C, IsCompact C → ∀ ε > (0 : ℝ), ∃ E', Differentiable ℂ E' ∧ IsZetaDivisibleInStrip E' ∧ ∀ s ∈ C, ‖E s - E' s‖ ≤ ε) →
    IsZetaDivisibleInStrip E) ∧
  ∀ (ι : Type) (E : ι → ℂ → ℂ), (∀ i, Differentiable ℂ (E i) ∧ IsZetaDivisibleInStrip (E i)) →
    (∀ C, IsCompact C → ∃ b : ι → ℝ, Summable b ∧ ∀ i, ∀ s ∈ C, ‖E i s‖ ≤ b i) →
    (Differentiable ℂ fun s => ∑' i, E i s) ∧ IsZetaDivisibleInStrip fun s => ∑' i, E i s
def IsDedekindZetaContinuation (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ) : Prop := Differentiable ℂ Z ∧
  (∀ s : ℂ, 1 < s.re → Z s = (s - 1) * dedekindZeta K s) ∧ ∀ j : ℕ, Z (-2 * (j + 1)) = 0
def DedekindZetaContinuationExists : Prop := ∀ (K : Type) [Field K] [NumberField K], ∃ Z, IsDedekindZetaContinuation K Z
def EntireQuotientOfZetaDivisible : Prop := ∀ (K : Type) [Field K] [NumberField K] (Z : ℂ → ℂ), IsDedekindZetaContinuation K Z → IsZetaDivisibleInStrip Z →
  ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ s : ℂ, 1 < s.re → dedekindZeta K s = g s * riemannZeta s
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI PsiE UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals Triv CuspFn AutomorphicKernel cv adj)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix IsRationalFundamentalDomain PartialWhittakerCoefficient χb cb pW Adm AdmΦ IsSec EqualRankIntegral₂ IsLocalFactorData LfK pureTensor₃ lr ad adI)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def tf (α : ArchimedeanGL₃ K n → ℂ) (A : GF K n → ℂ) (x : G K n) : ℂ := α x.1 * A x.2
def RightConvolution₄ (μ : Measure (G K n)) (a φ : G K n → ℂ) (g : G K n) : ℂ := ∫ x, a x * φ (g * x) ∂μ
def n2 (μ : Measure (G K n)) (D : Set (G K n)) (φ : G K n → ℂ) : ℝ := (eLpNorm φ 2 (μ.restrict D)).toReal
def IsHaarFundamentalDomainSetting (c : ℝ) (μ : Measure (G K n)) (D : Set (G K n)) : Prop := 0 < n ∧ 0 < c ∧ μ.IsHaarMeasure ∧
  IsFundamentalDomain (Gam K n c) D μ
def SphAt (π : Cusp K (Fin n)) (w : RP K) : Prop := ∃ ψ ∈ π.fin, ψ ≠ 0 ∧ ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), SymplecticTransfer.rt (jR w k) ψ = ψ
def lamR (π : Cusp K (Fin n)) (w : RP K) : Multiset ℂ := AutomorphicRepresentationsGL.pz (AutomorphicRepresentationsGL.restrictRealParameterToComplex (π.parR w))
def HasSharpGauge₂ (w : RP K) (W : ArchimedeanGL₃ K n → ℂ) : Prop := ∀ ε > (0 : ℝ), ∀ N, ∃ C, ∀ x, ∀ k ∈ UnitaryMaximalCompact ℝ (Fin n),
  ‖W (jR w (tor x * k)).1‖ ≤ C * gau ε N x
def One (w : RP K) : Prop := (∀ w' : RP K, w' = w) ∧ IsEmpty (CP K)
def zI (W W' : ArchimedeanGL₃ K n → ℂ) (Φ : ArchimedeanRowVector K (Fin n) → ℂ) (s : ℂ) (h : ArchimedeanGL₃ K n) : ℂ :=
  W h * W' h * (Φ (RankinSelbergTheory.inf (lr (K := K) (h, 1))) * (adI h : ℂ) ^ s)
def IsUnipotentEquivariant₂ (b : Bool) (W : ArchimedeanGL₃ K n → ℂ) : Prop := ∀ u, LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u → ∀ g, W (u * g) = cb b u * W g
def Cont (E I : ℂ → ℂ) : Prop := Differentiable ℂ E ∧ ∀ s : ℂ, 1 < s.re → E s = s * (s - 1) * I s
def Pure (b : Bool) (π : Cusp K (Fin n)) (φ : G K n → ℂ) (w : ArchimedeanGL₃ K n → ℂ) (W : ∀ v : Pl K, GLv (Fin n) v → ℂ) : Prop :=
  φ ∈ π.1 ∧ IsSmoothBoundedCuspidal φ ∧ Adm b π W ∧ PartialWhittakerCoefficient (χb K b) 1 φ = pW w W ∧ Continuous w ∧ IsUnipotentEquivariant₂ b w
def AdjointQuotientHolomorphicOffLineOne (π : Cusp K (Fin n)) : Prop := ∃ P Pd ε, IsLocalFactorData π π.dual P Pd ε ∧ ∃ E Q : ℂ → ℂ, Differentiable ℂ E ∧ Differentiable ℂ Q ∧
  (∀ s : ℂ, s.re ≠ 1 → Q s ≠ 0) ∧ LfK P Q fun s => riemannZeta s * E s
def Nice (π : Cusp K (Fin n)) (w : RP K) : Prop := π.Unitary ∧ AdjointQuotientHolomorphicOffLineOne π ∧ ∀ z ∈ lamR π w, z.re = 0
end defs
def SmoothingLinearBound : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ) (μ : Measure (G K n)) D (υ : ArchimedeanGL₃ K n → ℂ) (u : GF K n → ℂ),
  IsHaarFundamentalDomainSetting c μ D → SmI υ → IsLocallyConstantCompactSupport₂ u → ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ ∀ k, ∃ C : ℝ, 0 ≤ C ∧
    ∀ φ ∈ SymplecticTransfer.C2 (Gam K n c) (AdelicUnipotentRadicals K n) μ D, IsSmoothBoundedCuspidal (RightConvolution₄ μ (tf υ u) φ) ∧ Fix U (RightConvolution₄ μ (tf υ u) φ) ∧ RightDerivativesBounded₂ k (C * n2 μ D φ) (RightConvolution₄ μ (tf υ u) φ)
def DiagonalSpectralExpansion₂ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ) (μ : Measure (G K n)) D (α β υ : ArchimedeanGL₃ K n → ℂ)
  (A B u : GF K n → ℂ), IsHaarFundamentalDomainSetting c μ D → SmI α → SmI β → SmI υ → IsLocallyConstantCompactSupport₂ A → IsLocallyConstantCompactSupport₂ B → IsLocallyConstantCompactSupport₂ u → CuspFn (AdelicUnipotentRadicals K n) (tf α A) →
  CuspFn (AdelicUnipotentRadicals K n) (tf β B) → ∃ (ι : Type) (_ : Countable ι) (π : ι → Cusp K (Fin n)) (φ ψ : ι → G K n → ℂ),
    (∀ i, Triv c (π i) ∧ φ i ∈ (π i).1 ∧ ψ i ∈ (π i).1 ∧ ∃ φ' ∈ (π i).1, RightConvolution₄ μ (tf α A) φ' ≠ 0) ∧
    (Summable fun i => n2 μ D (φ i) ^ 2) ∧ (Summable fun i => n2 μ D (ψ i) ^ 2) ∧
    ∀ x, HasSum (fun i => RightConvolution₄ μ (tf υ u) (φ i) x * conj (RightConvolution₄ μ (tf υ u) (ψ i) x))
      (AutomorphicKernel (Gam K n c) (cv μ (cv μ (tf υ u) (tf α A)) (adj (cv μ (tf υ u) (tf β B)))) x x)
def OccurringRepresentations : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) (π : Cusp K (Fin n)) (w : RP K) (v : Pl K)
  (t : SimpleSupercuspidalType v n) (α : ArchimedeanGL₃ K n → ℂ) (A : GF K n → ℂ), 0 < n → One w → μ.IsHaarMeasure → π.Unitary → SmI α → IsLocallyConstantCompactSupport₂ A →
  (∀ k ∈ UnitaryMaximalCompact ℝ (Fin n), ∀ g, α (g * (jR w k).1) = α g) → (∀ j ∈ t.J, ∀ g, A (g * (finitePlaceEmbeddingGL v j).2) = conj (t.χ j) * A g) →
  (∃ φ ∈ π.1, RightConvolution₄ μ (tf α A) φ ≠ 0) → AutomorphicRepresentationsGL.SCusp (π.loc v) ∧ SphAt π w
def SphericalImaginaryInfinitesimalChar : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (w : RP K),
  (∀ a ∈ π.parR w, a.2 = 0) → SphAt π w → ∀ z ∈ lamR π w, z.re = 0
def SmoothVectorsInfinitesimalChar : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (w : RP K), 0 < n → π.Unitary →
  ∀ φ ∈ π.1, IsSmoothBoundedCuspidal φ → RamanujanSelberg.InfAt (jR w) φ (lamR π w)
def GaugeG : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (w : RP K) (φ : G K n → ℂ) (lam : Multiset ℂ) (b : Bool)
  (y : GF K n), One w → IsSmoothBoundedCuspidal φ → RamanujanSelberg.InfAt (jR w) φ lam → (∀ z ∈ lam, z.re = 0) → HasSharpGauge₂ w fun g => PartialWhittakerCoefficient (χb K b) 1 φ (g, y)
def ArchimedeanIntegralHolomorphic : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (w : RP K) (ν : Measure (ArchimedeanGL₃ K n)) (W W' : ArchimedeanGL₃ K n → ℂ)
  (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ), 0 < n → One w → IsSec ν → Continuous W → Continuous W' → IsUnipotentEquivariant₂ true W → IsUnipotentEquivariant₂ false W' →
  HasSharpGauge₂ w W → HasSharpGauge₂ w W' → DifferentiableOn ℂ (fun s => ∫ h, zI W W' Φ s h ∂ν) {s | 0 < s.re}
def UnfoldingPureTensors : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP (ν : Measure (ArchimedeanGL₃ K n))
  (π π' : Cusp K (Fin n)) φ φ' w w' W W' (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) Φv, 0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → IsSec ν →
  π.Unitary → π'.Unitary → Pure true π φ w W → Pure false π' φ' w' W' → AdmΦ Φv → ∃ (c : ℂ) (x₀ : ℝ), ∀ s : ℂ, x₀ < s.re →
    ∀ a, HasProd (fun v => PsiE (W v) (W' v) (Φv v) s) a →
      EqualRankIntegral₂ μ DP φ φ' (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) s = c * (∫ h, zI w w' Φ s h ∂ν) * a
def FiniteIntegralsEntireMultiple : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π π' : Cusp K (Fin n)) W W' Φv P Pd ε, 0 < n → π.Unitary →
  π'.Unitary → Adm true π W → Adm false π' W' → AdmΦ Φv → IsLocalFactorData π π' P Pd ε → ∃ (e : ℂ → ℂ) (x₀ : ℝ), Differentiable ℂ e ∧
    ∀ s : ℂ, x₀ < s.re → ∀ a, HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-s)))⁻¹) a →
      HasProd (fun v => PsiE (W v) (W' v) (Φv v) s) (e s * a)
def FunctorialityConsequence : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (π : Cusp k (Fin n)) (v : Pl k), Module.finrank ℚ k = 1 → 0 < n →
  π.Unitary → AutomorphicRepresentationsGL.SCusp (π.loc v) → AdjointQuotientHolomorphicOffLineOne π ∧ ∀ w, ∀ a ∈ π.parR w, a.2 = 0
def PureTensorZetaDivisibility : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (w₀ : RP K) (μ : Measure (G K n)) DP (π : Cusp K (Fin n))
  φ φ' w w' W W' (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) Φv E, 0 < n → One w₀ → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → Nice π w₀ →
  Pure true π φ w W → Pure false π.dual φ' w' W' → AdmΦ Φv → Cont E (EqualRankIntegral₂ μ DP φ φ' (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) → IsZetaDivisibleInStrip E
def SmoothedPureTensorsDense : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (c : ℝ) (μ : Measure (G K n)) D (π : Cusp K (Fin n)) (b : Bool)
  (υ : ArchimedeanGL₃ K n → ℂ) (u : GF K n → ℂ), IsHaarFundamentalDomainSetting c μ D → Triv c π → SmI υ → IsLocallyConstantCompactSupport₂ u → ∀ φ ∈ π.1, ∀ ε > (0 : ℝ), ∃ φ₁ ∈ π.1,
    n2 μ D (φ - φ₁) ≤ ε ∧ RightConvolution₄ μ (tf υ u) φ₁ ∈ Submodule.span ℂ {ψ | ∃ w W, Pure b π ψ w W}
def BoundedContinuation : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DP (U : Subgroup (GF K n))
  (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) Φv, 0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → IsOpen (U : Set (GF K n)) → AdmΦ Φv →
  (Continuous (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) ∧ ∀ C₀ : Set ℂ, IsCompact C₀ → ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ φ φ' B B', IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → IsSmoothBoundedCuspidal φ' → RightDerivativesBounded₂ k B' φ' →
    (∀ (τ : ℝ) g, φ (scA (aI τ) * g) * φ' (scA (aI τ) * g) = φ g * φ' g) →
    (∃ E, Cont E (EqualRankIntegral₂ μ DP φ φ' (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) ∧ ∀ s ∈ C₀, ‖E s‖ ≤ C * B * B') ∧ ∀ s ∈ C₀, 1 < s.re → (∀ s' ∈ C₀, 1 < s'.re) →
      IntegrableOn (fun g => φ g * φ' g * (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv) (lr g) * (ad g : ℂ) ^ s)) DP μ ∧
      ∫ g in DP, ‖φ g * φ' g * (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv) (lr g) * (ad g : ℂ) ^ s)‖ ∂μ ≤ C * B * B'
def Van : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (w₀ : RP K) (c : ℝ) (μ : Measure (G K n)) D DP
  (π : Cusp K (Fin n)) (υ : ArchimedeanGL₃ K n → ℂ) (u : GF K n → ℂ) (Φ : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) Φv, IsHaarFundamentalDomainSetting c μ D → One w₀ →
  IsRationalFundamentalDomain (n - 1) μ DP → Triv c π → Nice π w₀ → SmI υ → IsLocallyConstantCompactSupport₂ u → AdmΦ Φv → ∀ φ ∈ π.1, ∀ ψ ∈ π.1, ∀ E,
    Cont E (EqualRankIntegral₂ μ DP (RightConvolution₄ μ (tf υ u) φ) (star (RightConvolution₄ μ (tf υ u) ψ)) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) → IsZetaDivisibleInStrip E
def Spec : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] (n : ℕ) (w : RP k) (v : Pl k) (t : SimpleSupercuspidalType v n) (c : ℝ) (μ : Measure (G k n)) D DP
  (α β υ : ArchimedeanGL₃ k n → ℂ) (A B u : GF k n → ℂ) (Φ : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ) Φv, Module.finrank ℚ k = 1 → IsHaarFundamentalDomainSetting c μ D →
  IsRationalFundamentalDomain (n - 1) μ DP → SmI α → SmI β → SmI υ → IsLocallyConstantCompactSupport₂ A → IsLocallyConstantCompactSupport₂ B → IsLocallyConstantCompactSupport₂ u → CuspFn (AdelicUnipotentRadicals k n) (tf α A) → CuspFn (AdelicUnipotentRadicals k n) (tf β B) →
  (∀ κ ∈ UnitaryMaximalCompact ℝ (Fin n), ∀ g, α (g * (jR w κ).1) = α g) → (∀ j ∈ t.J, ∀ g, A (g * (finitePlaceEmbeddingGL v j).2) = conj (t.χ j) * A g) → AdmΦ Φv →
  ∃ E, IsZetaDivisibleInStrip E ∧ Cont E fun s => ∫ x in DP, AutomorphicKernel (Gam k n c) (cv μ (cv μ (tf υ u) (tf α A)) (adj (cv μ (tf υ u) (tf β B)))) x x *
    (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF Φv) (lr x) * (ad x : ℂ) ^ s) ∂μ
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI UnitaryMaximalCompact)
open SimpleTraceFormula (cp SimpleSupercuspidalType IsLocallyConstantCompactSupport₂ SmI Gam AdelicUnipotentRadicals CuspFn AutomorphicKernel cv adj FiniteAdelicGLAwayFrom₂)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain AdmΦ pureTensor₃ lr ad adI act rv)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
section defs
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def FiniteCongruenceTestFunction {v : Pl F} (t : SimpleSupercuspidalType v n) (S : Finset (Pl F)) (m : ℕ) (γ : GL (Fin n) F) (g : GF F n) : ℂ :=
  t.f 0 (cp v g) * (∏ u ∈ S, MatrixCongruenceIndicator (gv u γ) m (cp u g)) * if ∀ u ∉ insert v S, cp u g ∈ SymplecticTransfer.IntegralGLSubgroup u (Fin n) then 1 else 0
def FiniteSchwartzFunction (S : Finset (Pl F)) (m : ℕ) (ξ : Fin n → F) (u : Pl F) : (Fin n → Fv F u) → ℂ :=
  if u ∈ S then VectorCongruenceIndicator (xv u ξ) m else SymplecticTransfer.integralVectorIndicator n u
def Lev (S : Finset (Pl F)) (m : ℕ) (γ : GL (Fin n) F) : Prop := ∀ u ∈ S, IsLocallyConstantCompactSupport₂ (MatrixCongruenceIndicator (gv u γ) m) ∧
  SimpleTraceFormula.BiInv (SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) m) (MatrixCongruenceIndicator (gv u γ) m) ∧ ∀ g : GLv (Fin n) u, MatrixCongruenceIndicator 1 m g ≠ 0 ↔ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL u (Fin n) m
def archimedeanOrbitalIntegrand (f : ArchimedeanGL₃ F n → ℂ) (Φ : ArchimedeanRowVector F (Fin n) → ℂ) (γ : GL (Fin n) F) (ξ : Fin n → F) (s : ℂ) (x : ArchimedeanGL₃ F n) : ℂ :=
  f (x⁻¹ * (rationalToAdelicGL₄ F _ γ).1 * x) * Φ (RankinSelbergTheory.inf (act (K := F) (rv ξ) (x, 1))) * (adI x : ℂ) ^ s
def oG (f : G F n → ℂ) (Φ : AdelicRowVector F (Fin n) → ℂ) (γ : GL (Fin n) F) (ξ : Fin n → F) (s : ℂ) (x : G F n) : ℂ :=
  f (x⁻¹ * rationalToAdelicGL₄ F _ γ * x) * Φ (act (rv ξ) x) * (ad x : ℂ) ^ s
def Iso (c : ℝ) (f : G F n → ℂ) (γ : GL (Fin n) F) : Prop := ∀ (γ' : GL (Fin n) F) (j : ℤ) x,
  f (x⁻¹ * (rationalToAdelicGL₄ F _ γ' * scA (aI c) ^ j) * x) ≠ 0 → j = 0 ∧ γ'.val.charpoly = γ.val.charpoly
end defs
def ZetaNoRealZeroInStrip : Prop := ∀ s : ℂ, 0 < s.re → s.re < 1 → riemannZeta s = 0 → s.im ≠ 0
def Arch : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (w : RP F) (γ : GL (Fin n) F) (ξ : Fin n → F) (s₀ : ℂ)
  (ν : Measure (ArchimedeanGL₃ F n)), One w → Sep ((rationalToAdelicGL₄ F _ γ).1.1 w).val.charpoly → (cyc γ.val ξ).det ≠ 0 → ν.IsHaarMeasure →
  ∃ (α β υ : ArchimedeanGL₃ F n → ℂ) (Φ : SchwartzMap (ArchimedeanRowVector F (Fin n)) ℂ), SmI α ∧ SmI β ∧ SmI υ ∧
    (∀ κ ∈ UnitaryMaximalCompact ℝ (Fin n), ∀ g, α (g * (jR w κ).1) = α g) ∧
    let f := cv ν (cv ν υ α) (adj (cv ν υ β))
    Continuous f ∧ HasCompactSupport f ∧ (∀ s, Integrable (archimedeanOrbitalIntegrand f Φ γ ξ s) ν) ∧
      (Differentiable ℂ fun s => ∫ x, archimedeanOrbitalIntegrand f Φ γ ξ s x ∂ν) ∧ ∫ x, archimedeanOrbitalIntegrand f Φ γ ξ s₀ x ∂ν ≠ 0
def Cnv : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F) (t : SimpleSupercuspidalType v n) (S : Finset (Pl F)) (m : ℕ)
  (γ : GL (Fin n) F), 0 < n → v ∉ S → Lev S m γ → IsLocallyConstantCompactSupport₂ (FiniteCongruenceTestFunction t S m γ) ∧ IsLocallyConstantCompactSupport₂ (FiniteCongruenceTestFunction t S m 1) ∧
  (∀ j ∈ t.J, ∀ g, FiniteCongruenceTestFunction t S m γ (g * (finitePlaceEmbeddingGL v j).2) = conj (t.χ j) * FiniteCongruenceTestFunction t S m γ g) ∧
  (∀ α : ArchimedeanGL₃ F n → ℂ, SmI α → CuspFn (AdelicUnipotentRadicals F n) (tf α (FiniteCongruenceTestFunction t S m γ)) ∧ CuspFn (AdelicUnipotentRadicals F n) (tf α (FiniteCongruenceTestFunction t S m 1))) ∧
  ∀ (μ : Measure (G F n)) (ν : Measure (ArchimedeanGL₃ F n)), μ.IsHaarMeasure → ν.IsHaarMeasure → ∃ c : ℝ, 0 < c ∧
    ∀ α β υ : ArchimedeanGL₃ F n → ℂ, SmI α → SmI β → SmI υ →
      cv μ (cv μ (tf υ (FiniteCongruenceTestFunction t S m 1)) (tf α (FiniteCongruenceTestFunction t S m γ))) (adj (cv μ (tf υ (FiniteCongruenceTestFunction t S m 1)) (tf β (FiniteCongruenceTestFunction t S m 1)))) =
        fun x => c * tf (cv ν (cv ν υ α) (adj (cv ν υ β))) (FiniteCongruenceTestFunction t S m γ) x
def ConjugacyClassIsolation : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F) (t : SimpleSupercuspidalType v n) (S : Finset (Pl F))
  (γ : GL (Fin n) F) (f : ArchimedeanGL₃ F n → ℂ), 0 < n → S.Nonempty → v ∉ S → HasCompactSupport f → (∀ u ∈ S, SymplecticTransfer.IsIntegralMatrix₃ u (gv u γ).val) →
  ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, Iso c (tf f (FiniteCongruenceTestFunction t S m γ)) γ
def GeometricSideUnfolding : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (c : ℝ) (μ : Measure (G F n)) DP (f : G F n → ℂ)
  (Φ : AdelicRowVector F (Fin n) → ℂ) (γ : GL (Fin n) F) (ξ : Fin n → F) (s : ℂ), 0 < n → 0 < c → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP →
  Continuous f → Continuous Φ → Irreducible γ.val.charpoly → ξ ≠ 0 → Iso c f γ → Integrable (oG f Φ γ ξ s) μ →
  ∫ x in DP, AutomorphicKernel (Gam F n c) f x x * (Φ (lr x) * (ad x : ℂ) ^ s) ∂μ = ∫ x, oG f Φ γ ξ s x ∂μ
open SimpleTraceFormula in
def GeometricIntegralFactorization : Prop := ∀ (F : Type) [Field F] [NumberField F] (n : ℕ) (v : Pl F) (S : Finset (Pl F)) (μ : Measure (G F n))
  (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ F n)) (μv : ∀ u : Pl F, Measure (GLv (Fin n) u)) (μS : Measure (FiniteAdelicGLAwayFrom₂ n (insert v S))), 0 < n → v ∉ S →
  μ.IsHaarMeasure → ν.IsHaarMeasure → (∀ u, (μv u).IsHaarMeasure) → μS.IsHaarMeasure → ∃ c : ℝ, 0 < c ∧
  ∀ (t : SimpleSupercuspidalType v n) (m : ℕ) (γ : GL (Fin n) F) (ξ : Fin n → F) (f : RankinSelbergTheory.ArchimedeanGL₃ F n → ℂ) (Φ : ArchimedeanRowVector F (Fin n) → ℂ) (s : ℂ),
    Integrable (archimedeanOrbitalIntegrand f Φ γ ξ s) ν → Integrable (oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) (gv v γ) (xv v ξ) s) (μv v) →
    (∀ u ∈ S, Integrable (oI (MatrixCongruenceIndicator (gv u γ) m) (VectorCongruenceIndicator (xv u ξ) m) (gv u γ) (xv u ξ) s) (μv u)) →
    Integrable (oS (insert v S) γ ξ s) μS →
    Integrable (oG (tf f (FiniteCongruenceTestFunction t S m γ)) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF (FiniteSchwartzFunction S m ξ))) γ ξ s) μ ∧
    ∫ x, oG (tf f (FiniteCongruenceTestFunction t S m γ)) (pureTensor₃ Φ (RankinSelbergTheory.EqualRankIntegral.PhF (FiniteSchwartzFunction S m ξ))) γ ξ s x ∂μ = c * (∫ x, archimedeanOrbitalIntegrand f Φ γ ξ s x ∂ν) *
      (∫ x, oI (t.f 0) (SymplecticTransfer.integralVectorIndicator n v) (gv v γ) (xv v ξ) s x ∂μv v) *
      (∏ u ∈ S, ∫ x, oI (MatrixCongruenceIndicator (gv u γ) m) (VectorCongruenceIndicator (xv u ξ) m) (gv u γ) (xv u ξ) s x ∂μv u) * ∫ x, oS (insert v S) γ ξ s x ∂μS
def Cmp : Prop := ∀ (K : Type) [Field K] [NumberField K] (s₀ : ℂ), 2 ≤ Module.finrank ℚ K → 0 < s₀.re → s₀.im ≠ 0 →
  ∃ E O : ℂ → ℂ, Differentiable ℂ E ∧ IsZetaDivisibleInStrip E ∧ DifferentiableOn ℂ O {s | 0 < s.re} ∧ O s₀ ≠ 0 ∧
    ∀ s : ℂ, 1 < s.re → E s = s * (s - 1) * (O s * dedekindZeta K s)
end DedekindConjecture
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
open AutomorphicRepresentationsGL (GA RP CP FiniteAdeles₄ rationalToAdelicGL₄ finitePlaceEmbeddingGL jR Cusp scA aI UnitaryMaximalCompact reE)
open SimpleTraceFormula (SmI cv adj)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector adI act rv)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace DedekindConjecture
namespace arch
section gen
variable {H G' : Type} [Group H] [MeasurableSpace H] [Group G'] [MeasurableSpace G']

theorem conv_comp_eq_ofReal_realConv_map (e : H ≃* G') (he : MeasurableEmbedding e) (ν : Measure H) (a b : G' → ℝ) :
    cv ν (fun x => (a (e x) : ℂ)) (fun x => (b (e x) : ℂ)) = fun g => ((cvR (ν.map e) a b (e g) : ℝ) : ℂ) := by
  funext g
  unfold cv cvR
  rw [he.integral_map, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun y => ?_)
  simp [map_mul, map_inv]

theorem adj_tr (e : H ≃* G') (b : G' → ℝ) :
    adj (fun x => (b (e x) : ℂ)) = fun x => ((b (e x)⁻¹ : ℝ) : ℂ) := by
  funext x
  simp [adj, map_inv]

theorem f_tr (e : H ≃* G') (he : MeasurableEmbedding e) (ν : Measure H) (υ α β : G' → ℝ) :
    cv ν (cv ν (fun x => (υ (e x) : ℂ)) fun x => (α (e x) : ℂ))
        (adj (cv ν (fun x => (υ (e x) : ℂ)) fun x => (β (e x) : ℂ))) =
      fun g => ((cvR (ν.map e) (cvR (ν.map e) υ α) (fun x => cvR (ν.map e) υ β x⁻¹) (e g) : ℝ) : ℂ) := by
  rw [conv_comp_eq_ofReal_realConv_map e he ν υ α, conv_comp_eq_ofReal_realConv_map e he ν υ β, adj_tr e (cvR (ν.map e) υ β)]
  exact conv_comp_eq_ofReal_realConv_map e he ν (cvR (ν.map e) υ α) fun x => cvR (ν.map e) υ β x⁻¹
end gen

theorem hasCompactSupport_ofReal {X : Type} [TopologicalSpace X] {a : X → ℝ} (h : HasCompactSupport a) :
    HasCompactSupport fun x => (a x : ℂ) := h.comp_left Complex.ofReal_zero

theorem cyc_map {A B : Type} [CommRing A] [CommRing B] {n : ℕ} (φ : A →+* B) (g : Matrix (Fin n) (Fin n) A)
    (ξ : Fin n → A) : cyc (g.map φ) (fun j => φ (ξ j)) = (cyc g ξ).map φ := by
  ext i j
  have e : (g.map φ) ^ i.val = (g ^ i.val).map φ := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_pow]
  simp only [cyc, of_apply, Matrix.map_apply]
  rw [e, RingHom.map_vecMul]
  rfl

variable {F : Type} [Field F] [NumberField F] {n : ℕ}
section one
variable (w : RP F) (hw : One w)

def eM : ArchimedeanGL₃ F n ≃* RealGeneralLinearGroup n where
  toFun g := g.1 w
  invFun x := (fun _ => x, 1)
  left_inv g := Prod.ext (funext fun w' => by show g.1 w = g.1 w'; rw [hw.1 w'])
    (funext fun c => (hw.2.false c).elim)
  right_inv x := rfl
  map_mul' a b := rfl

theorem eM_cont : Continuous (eM (n := n) w hw) := (continuous_apply w).comp continuous_fst
theorem eM_symm_cont : Continuous (eM (n := n) w hw).symm :=
  (continuous_pi fun _ => continuous_id).prodMk continuous_const

def eH : ArchimedeanGL₃ F n ≃ₜ RealGeneralLinearGroup n where
  toEquiv := (eM w hw).toEquiv
  continuous_toFun := eM_cont w hw
  continuous_invFun := eM_symm_cont w hw

theorem smI {a : RealGeneralLinearGroup n → ℝ} (h : SmR a) : SmI fun g : ArchimedeanGL₃ F n => (a (eM w hw g) : ℂ) := by
  obtain ⟨c, Φ, hΦ, e⟩ := h
  refine ⟨hasCompactSupport_ofReal (c.comp_homeomorph (eH w hw)), fun p => (Φ (p.1 w) : ℂ), ?_, fun g => ?_⟩
  · exact Complex.ofRealCLM.contDiff.comp (hΦ.comp ((contDiff_apply ℝ _ w).comp contDiff_fst))
  · show ((a (g.1 w) : ℝ) : ℂ) = _
    rw [e]

def pV (y : ArchimedeanRowVector F (Fin n)) : Fin n → ℝ := fun i => (y i).1 w

theorem contDiff_pV : ContDiff ℝ ∞ (pV (n := n) w) :=
  contDiff_pi.2 fun i => (contDiff_apply ℝ ℝ w).comp (contDiff_fst.comp (contDiff_apply ℝ _ i))

def infiniteVectorHomeomorphReal : ArchimedeanRowVector F (Fin n) ≃ₜ (Fin n → ℝ) where
  toFun := pV w
  invFun t i := (fun _ => t i, 0)
  left_inv y := funext fun i => Prod.ext (funext fun w' => by show (y i).1 w = (y i).1 w'; rw [hw.1 w'])
    (funext fun c => (hw.2.false c).elim)
  right_inv t := rfl
  continuous_toFun := (contDiff_pV w).continuous
  continuous_invFun := continuous_pi fun i => (continuous_pi fun _ => continuous_apply i).prodMk continuous_const

include hw in
theorem archimedeanAbsDet_eq_abs_det (x : ArchimedeanGL₃ F n) : adI x = |(x.1 w).val.det| := by
  have h0 := hw.2
  simp only [adI, RankinSelbergTheory.ad, AutomorphicRepresentationsGL.abI]
  rw [Fintype.prod_eq_single w (fun x hx => (hx (hw.1 x)).elim), Fintype.prod_empty]
  simp [AutomorphicRepresentationsGL.adelicDet, GeneralLinearGroup.val_det_apply]

theorem inf_eq (ξ : Fin n → F) (x : ArchimedeanGL₃ F n) (i : Fin n) :
    (RankinSelbergTheory.inf (act (K := F) (rv ξ) (x, 1)) i).1 w = ((fun j => reE w (ξ j)) ᵥ* (x.1 w).val) i :=
  RingHom.map_vecMul (LocalHarmonicAnalysis.FlathNumberField.eR w) (LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂ ((x, 1) : G F n)) (rv ξ) i

def RealOrbitalIntegrand (f₀ : RealGeneralLinearGroup n → ℝ) (Φ₀ : (Fin n → ℝ) → ℝ) (γ₀ : RealGeneralLinearGroup n) (ξ₀ : Fin n → ℝ) (s : ℂ) (y : RealGeneralLinearGroup n) : ℂ :=
  ((f₀ (y⁻¹ * γ₀ * y) * Φ₀ (ξ₀ ᵥ* y.val) : ℝ) : ℂ) * ((|y.val.det| : ℝ) : ℂ) ^ s

theorem oA_eq_HH (f₀ : RealGeneralLinearGroup n → ℝ) (Φ₀ : (Fin n → ℝ) → ℝ) (Φ : ArchimedeanRowVector F (Fin n) → ℂ) (hΦ : ∀ y, Φ y = (Φ₀ (pV w y) : ℂ))
    (γ : GL (Fin n) F) (ξ : Fin n → F) (s : ℂ) (x : ArchimedeanGL₃ F n) :
    archimedeanOrbitalIntegrand (fun g => (f₀ (eM w hw g) : ℂ)) Φ γ ξ s x =
      RealOrbitalIntegrand f₀ Φ₀ ((rationalToAdelicGL₄ F _ γ).1.1 w) (fun j => reE w (ξ j)) s (eM w hw x) := by
  have e1 : eM w hw (x⁻¹ * (rationalToAdelicGL₄ F _ γ).1 * x) = (eM w hw x)⁻¹ * (rationalToAdelicGL₄ F _ γ).1.1 w * eM w hw x := by
    rw [map_mul, map_mul, map_inv]
    rfl
  have e2 : pV w (RankinSelbergTheory.inf (act (K := F) (rv ξ) (x, 1))) = (fun j => reE w (ξ j)) ᵥ* (x.1 w).val :=
    funext (inf_eq w ξ x)
  unfold archimedeanOrbitalIntegrand RealOrbitalIntegrand
  dsimp only
  rw [hΦ, e1, e2, archimedeanAbsDet_eq_abs_det w hw]
  push_cast
  rfl

theorem det_ne (y : RealGeneralLinearGroup n) : y.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 y.isUnit).ne_zero

theorem continuous_HH {f₀ : RealGeneralLinearGroup n → ℝ} {Φ₀ : (Fin n → ℝ) → ℝ} (c1 : Continuous f₀) (c2 : Continuous Φ₀) (γ₀ : RealGeneralLinearGroup n)
    (ξ₀ : Fin n → ℝ) (s : ℂ) : Continuous (RealOrbitalIntegrand f₀ Φ₀ γ₀ ξ₀ s) := by
  have d : Continuous fun y : RealGeneralLinearGroup n => |y.val.det| := Units.continuous_val.matrix_det.abs
  have a1 : Continuous fun y : RealGeneralLinearGroup n => f₀ (y⁻¹ * γ₀ * y) :=
    c1.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have a2 : Continuous fun y : RealGeneralLinearGroup n => Φ₀ (ξ₀ ᵥ* y.val) :=
    c2.comp (continuous_const.matrix_vecMul Units.continuous_val)
  refine (Complex.continuous_ofReal.comp (a1.mul a2)).mul ?_
  exact (Complex.continuous_ofReal.comp d).cpow continuous_const fun y =>
    Complex.ofReal_mem_slitPlane.2 (abs_pos.2 (det_ne y))
end one
end arch

open arch in
theorem arch (h1 : ArchimedeanOrbitalIntegral₂) (h2 : ArchimedeanTestFunctions) : Arch := by
  intro F _ _ n w γ ξ s₀ ν hw hs hd hν
  let _ : MeasurableSpace (RealGeneralLinearGroup n) := borel _
  have : BorelSpace (RealGeneralLinearGroup n) := ⟨rfl⟩
  have he : MeasurableEmbedding (eM (n := n) w hw) := (eH w hw).measurableEmbedding
  have hμ : (ν.map (eM w hw)).IsHaarMeasure :=
    (eM w hw).isHaarMeasure_map ν (eM_cont w hw) (eM_symm_cont w hw)
  have hdet : (cyc ((rationalToAdelicGL₄ F _ γ).1.1 w).val fun j => reE w (ξ j)).det ≠ 0 := by
    have e : ((rationalToAdelicGL₄ F _ γ).1.1 w).val = γ.val.map (reE w) := rfl
    rw [e, cyc_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact (map_ne_zero _).2 hd
  obtain ⟨c, δ, Φ₀, hδ, hΦs, hΦc, hO⟩ := h1 n _ _ s₀ hs hdet
  obtain ⟨α₀, β₀, υ₀, a1, a2, a3, a4, hB⟩ := h2 n c δ hδ
  obtain ⟨f1, f2, f3, f4⟩ := hB (ν.map (eM w hw)) hμ
  obtain ⟨o1, o2, o3⟩ := hO (ν.map (eM w hw)) _ hμ f1 f2 f3 f4
  have hΦ : HasCompactSupport fun y : ArchimedeanRowVector F (Fin n) => (Φ₀ (pV w y) : ℂ) :=
    hasCompactSupport_ofReal (hΦc.comp_homeomorph (infiniteVectorHomeomorphReal w hw))
  have sΦ : ContDiff ℝ ∞ fun y : ArchimedeanRowVector F (Fin n) => (Φ₀ (pV w y) : ℂ) :=
    Complex.ofRealCLM.contDiff.comp (hΦs.comp (contDiff_pV w))
  refine ⟨fun g => (α₀ (eM w hw g) : ℂ), fun g => (β₀ (eM w hw g) : ℂ), fun g => (υ₀ (eM w hw g) : ℂ),
    hΦ.toSchwartzMap sΦ, smI w hw a1, smI w hw a2, smI w hw a3, fun κ hκ g => ?_, ?_⟩
  · show ((α₀ (eM w hw (g * (jR w κ).1)) : ℝ) : ℂ) = _
    rw [map_mul, show eM w hw (jR w κ).1 = κ from Pi.mulSingle_eq_same _ _, a4 κ hκ]
  intro f
  have hf : f = _ := f_tr (eM w hw) he ν υ₀ α₀ β₀
  clear_value f
  subst hf
  set F0 := cvR (ν.map (eM w hw)) (cvR (ν.map (eM w hw)) υ₀ α₀)
      (fun x => cvR (ν.map (eM w hw)) υ₀ β₀ x⁻¹) with hF0
  have hA := oA_eq_HH w hw F0 Φ₀ (hΦ.toSchwartzMap sΦ) (fun y => rfl) γ ξ
  have hHs : ∀ s, HasCompactSupport (RealOrbitalIntegrand F0 Φ₀ ((rationalToAdelicGL₄ F _ γ).1.1 w) (fun j => reE w (ξ j)) s) :=
    fun s => (hasCompactSupport_ofReal o1).mul_right
  have hHi := fun s => (continuous_HH f1 hΦs.continuous ((rationalToAdelicGL₄ F _ γ).1.1 w) (fun j => reE w (ξ j)) s
    ).integrable_of_hasCompactSupport (μ := ν.map (eM w hw)) (hHs s)
  have hI : ∀ s, ∫ x, archimedeanOrbitalIntegrand (fun g => ((F0 (eM w hw g) : ℝ) : ℂ)) (hΦ.toSchwartzMap sΦ) γ ξ s x ∂ν =
      ∫ y, RealOrbitalIntegrand F0 Φ₀ ((rationalToAdelicGL₄ F _ γ).1.1 w) (fun j => reE w (ξ j)) s y ∂(ν.map (eM w hw)) :=
    fun s => by rw [he.integral_map]; exact integral_congr_ae (ae_of_all _ (hA s))
  have hfs : HasCompactSupport F0 :=
    archb.hasCompactSupport_realConv _ (archb.hasCompactSupport_realConv _ a3.1 a1.1) ((archb.hasCompactSupport_realConv _ a3.1 a2.1).comp_homeomorph (Homeomorph.inv (RealGeneralLinearGroup n)))
  refine ⟨Complex.continuous_ofReal.comp (f1.comp (eM_cont w hw)), hasCompactSupport_ofReal (hfs.comp_homeomorph (eH w hw)),
    fun s => (integrable_congr (ae_of_all _ fun x => (hA s x).symm)).1 ((he.integrable_map_iff).1 (hHi s)), ?_, ?_⟩
  · rw [funext hI]
    exact o2
  · rw [hI]
    exact o3

end DedekindConjecture
end
end
section
open NumberField IsDedekindDomain Polynomial IntermediateField
noncomputable section
namespace DedekindConjecture
namespace deg1
theorem schur (f : ℤ[X]) (hf : 0 < f.natDegree) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∃ a : ℤ, (p : ℤ) ∣ f.eval a := by
  by_cases hc : f.eval 0 = 0
  · obtain ⟨p, hB, hp⟩ := Nat.exists_infinite_primes (B + 1)
    exact ⟨p, hp, by omega, 0, by simp [hc]⟩
  obtain ⟨c, hcd⟩ : ∃ c, c = f.eval 0 := ⟨_, rfl⟩
  rw [← hcd] at hc
  obtain ⟨N, hN⟩ : ∃ N : ℤ, N = (B.factorial : ℤ) := ⟨_, rfl⟩
  have hN0 : N ≠ 0 := by rw [hN]; exact_mod_cast Nat.factorial_ne_zero B
  have hQ : (f - C c) * (f + C c) ≠ 0 := by
    refine mul_ne_zero (fun h => ?_) fun h => ?_
    · have := congrArg natDegree h
      rw [natDegree_sub_C] at this; simp at this; omega
    · have := congrArg natDegree h
      rw [natDegree_add_C] at this; simp at this; omega
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((f - C c) * (f + C c)).eval (c * N * k) ≠ 0 := by
    by_contra h
    push Not at h
    apply hQ
    apply eq_zero_of_infinite_isRoot
    refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ => c * N * (k : ℤ)) ?_ h
    intro a b e
    have h0 : c * N ≠ 0 := mul_ne_zero hc hN0
    exact_mod_cast mul_left_cancel₀ h0 e
  obtain ⟨a, ha⟩ : ∃ a, a = c * N * k := ⟨_, rfl⟩
  rw [← ha] at hk
  obtain ⟨t, ht⟩ : a ∣ f.eval a - c := by
    have := sub_dvd_eval_sub a 0 f
    rw [← hcd] at this
    simpa using this
  obtain ⟨g, hg⟩ : ∃ g : ℤ, g = 1 + N * (k * t) := ⟨_, rfl⟩
  have hfa : f.eval a = c * g := by rw [hg]; rw [ha] at ht ⊢; linear_combination ht
  have hg1 : g.natAbs ≠ 1 := by
    intro h
    apply hk
    simp only [eval_mul, eval_sub, eval_add, eval_C]
    rcases Int.natAbs_eq g with h' | h' <;> rw [h] at h' <;> rw [hfa, h'] <;> simp
  obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hg1
  have hqg' : (q : ℤ) ∣ g := Int.natCast_dvd.2 hqg
  refine ⟨q, hq, ?_, a, ?_⟩
  · by_contra hle
    have hqN : (q : ℤ) ∣ N := by
      rw [hN]; exact_mod_cast (hq.dvd_factorial.2 (not_lt.1 hle))
    have h1 : (q : ℤ) ∣ 1 := by
      have h2 : (q : ℤ) ∣ N * (k * t) := hqN.mul_right _
      have h3 := dvd_sub hqg' h2
      rwa [hg, add_sub_cancel_right] at h3
    have h4 : q ∣ 1 := by exact_mod_cast h1
    exact hq.one_lt.ne' (Nat.dvd_one.1 h4)
  · rw [hfa]; exact hqg'.mul_left _
theorem bezout (f : ℤ[X]) (hs : (f.map (algebraMap ℤ ℚ)).Separable) :
    ∃ (D : ℤ) (U W : ℤ[X]), D ≠ 0 ∧ U * f + W * derivative f = C D := by
  obtain ⟨u, w, h⟩ := hs
  obtain ⟨b₁, hb₁, e₁⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) u
  obtain ⟨b₂, hb₂, e₂⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) w
  refine ⟨b₁ * b₂, C b₂ * IsLocalization.integerNormalization (nonZeroDivisors ℤ) u,
    C b₁ * IsLocalization.integerNormalization (nonZeroDivisors ℤ) w,
    mul_ne_zero (nonZeroDivisors.ne_zero hb₁) (nonZeroDivisors.ne_zero hb₂), ?_⟩
  apply Polynomial.map_injective (algebraMap ℤ ℚ) (IsFractionRing.injective ℤ ℚ)
  have e₁' : b₁ • u = C (b₁ : ℚ) * u := by ext i; simp
  have e₂' : b₂ • w = C (b₂ : ℚ) * w := by ext i; simp
  rw [e₁'] at e₁
  rw [e₂'] at e₂
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, e₁, e₂]
  rw [derivative_map] at h
  simp only [eq_intCast, map_mul]
  linear_combination (C (b₁ : ℚ) * C (b₂ : ℚ)) * h
theorem exists_prim (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] :
    ∃ θ : 𝓞 K, F⟮((θ : 𝓞 K) : K)⟯ = ⊤ := by
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K
  obtain ⟨y, hy, hi⟩ := ((IsFractionRing.isAlgebraic_iff ℤ ℚ K).2 (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) α)).exists_integral_multiple
  refine ⟨⟨y • α, hi⟩, ?_⟩
  rw [eq_top_iff, ← hα]
  refine adjoin_simple_le_iff.2 ?_
  have h1 : (y • α) ∈ F⟮((⟨y • α, hi⟩ : 𝓞 K) : K)⟯ := mem_adjoin_simple_self F _
  have hy' : (y : K) ≠ 0 := by exact_mod_cast hy
  have h2 : α = (y : K)⁻¹ * (y • α) := by
    rw [zsmul_eq_mul]; field_simp
  have h3 := mul_mem (inv_mem (intCast_mem F⟮((⟨y • α, hi⟩ : 𝓞 K) : K)⟯ y)) h1
  rwa [← h2] at h3
variable {F : Type} [Field F] [NumberField F]
theorem hensel (v : AdelicSymplecticBasics.Pl F) {p : ℕ} (hp : p.Prime) (hv : (p : 𝓞 F) ∈ v.asIdeal) (f : ℤ[X]) (hm : f.Monic) (a : ℤ)
    (h1 : (p : ℤ) ∣ f.eval a) (h2 : ¬ (p : ℤ) ∣ (derivative f).eval a) :
    ∃ z : AdelicSymplecticBasics.Fv F v, (f.map (Int.castRingHom (AdelicSymplecticBasics.Fv F v))).IsRoot z := by
  have hc := HeightOneSpectrum.isAdicComplete_adicCompletionIntegers (R := 𝓞 F) F v
  have hh := IsAdicComplete.henselianRing (v.adicCompletionIntegers F) (IsLocalRing.maximalIdeal (v.adicCompletionIntegers F))
  have hpm : (p : v.adicCompletionIntegers F) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    obtain ⟨u, hu⟩ := hu.exists_right_inv
    have e : ((p : AdelicSymplecticBasics.Fv F v)) * (u : AdelicSymplecticBasics.Fv F v) = 1 := by
      have := congrArg (fun x : v.adicCompletionIntegers F => (x : AdelicSymplecticBasics.Fv F v)) hu
      simpa using this
    have e2 := congrArg norm e
    rw [norm_mul, norm_one] at e2
    have l1 := (MaassForm.norm_nat_lt v p).2 hv
    have l2 : ‖(u : AdelicSymplecticBasics.Fv F v)‖ ≤ 1 := (SymplecticTransfer.mem_int_iff _).1 u.2
    nlinarith [norm_nonneg (u : AdelicSymplecticBasics.Fv F v), norm_nonneg (p : AdelicSymplecticBasics.Fv F v)]
  have hd : IsUnit ((((derivative f).eval a : ℤ)) : v.adicCompletionIntegers F) := by
    by_contra hn
    have hin := (IsLocalRing.mem_maximalIdeal _).2 hn
    have hcop : IsCoprime (p : ℤ) ((derivative f).eval a) :=
      ((Nat.prime_iff_prime_int.1 hp).irreducible.coprime_iff_not_dvd).2 h2
    obtain ⟨u, w, e⟩ := hcop
    have e' : (u : v.adicCompletionIntegers F) * p + w * ((derivative f).eval a : ℤ) = 1 := by
      exact_mod_cast congrArg (Int.cast : ℤ → v.adicCompletionIntegers F) e
    have : (1 : v.adicCompletionIntegers F) ∈ IsLocalRing.maximalIdeal (v.adicCompletionIntegers F) := by
      rw [← e']
      exact add_mem (Ideal.mul_mem_left _ _ hpm) (Ideal.mul_mem_left _ _ hin)
    exact (Ideal.ne_top_iff_one _).1 (IsLocalRing.maximalIdeal.isMaximal _).ne_top this
  obtain ⟨y, hy⟩ := h1
  obtain ⟨r, hr, -⟩ := hh.is_henselian (f.map (Int.castRingHom (v.adicCompletionIntegers F))) (hm.map _) (a : v.adicCompletionIntegers F)
    (by
      rw [eval_intCast_map, Int.cast_id, hy]
      simpa using Ideal.mul_mem_right _ _ hpm)
    (by
      rw [derivative_map, eval_intCast_map, Int.cast_id]
      exact hd.map _)
  refine ⟨(r : AdelicSymplecticBasics.Fv F v), ?_⟩
  have := hr.map (f := algebraMap (v.adicCompletionIntegers F) (AdelicSymplecticBasics.Fv F v))
  rw [Polynomial.map_map] at this
  have e : (algebraMap (v.adicCompletionIntegers F) (AdelicSymplecticBasics.Fv F v)).comp (Int.castRingHom _) = Int.castRingHom _ := RingHom.ext_int _ _
  rwa [e] at this
theorem splits_of_root {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E] [FiniteDimensional k L]
    (P : k[X]) (hP : (P.map (algebraMap k L)).Splits) (β : L) (hβ : k⟮β⟯ = ⊤) (z : E)
    (hz : aeval z (minpoly k β) = 0) : (P.map (algebraMap k E)).Splits := by
  have hi : IsIntegral k β := .of_finite _ _
  have hz' : z ∈ (minpoly k β).aroots E := by
    rw [mem_aroots]; exact ⟨minpoly.ne_zero hi, hz⟩
  let φ : k⟮β⟯ →ₐ[k] E := (algHomAdjoinIntegralEquiv k hi).symm ⟨z, hz'⟩
  let ψ : L →ₐ[k] E := φ.comp ((equivOfEq hβ).trans topEquiv).symm.toAlgHom
  have := hP.map ψ.toRingHom
  rwa [Polynomial.map_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at this
end deg1
end DedekindConjecture
end
end
section
open NumberField IsDedekindDomain Polynomial IntermediateField
noncomputable section
namespace DedekindConjecture
namespace deg1
variable {F : Type} [Field F] [NumberField F]
theorem exists_primes_aux {L : Type} [Field L] [NumberField L] (P : ℚ[X]) (ι : ℚ →+* L) (hι : (P.map ι).Splits) (B : ℕ) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ ∀ v : AdelicSymplecticBasics.Pl F, (p : 𝓞 F) ∈ v.asIdeal →
      (P.map (algebraMap ℚ (AdelicSymplecticBasics.Fv F v))).Splits := by
  have hP : (P.map (algebraMap ℚ L)).Splits := by rwa [show algebraMap ℚ L = ι from RingHom.ext_rat _ _]
  obtain ⟨β, hβ⟩ := exists_prim ℚ L
  have hi := RingOfIntegers.isIntegral_coe β
  obtain ⟨f, hf⟩ : ∃ f, f = minpoly ℤ (algebraMap (𝓞 L) L β) := ⟨_, rfl⟩
  have hm : f.Monic := hf ▸ minpoly.monic hi
  have hmap : minpoly ℚ (algebraMap (𝓞 L) L β) = f.map (algebraMap ℤ ℚ) :=
    hf ▸ minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hi
  have hiq : IsIntegral ℚ (algebraMap (𝓞 L) L β) := .of_finite _ _
  have hs : (f.map (algebraMap ℤ ℚ)).Separable := hmap ▸ (minpoly.irreducible hiq).separable
  have hdeg : 0 < f.natDegree := hf ▸ minpoly.natDegree_pos hi
  obtain ⟨D, U, W, hD, hUW⟩ := bezout f hs
  obtain ⟨p, hp, hB, a, ha⟩ := schur f hdeg (max B D.natAbs)
  refine ⟨p, hp, lt_of_le_of_lt (le_max_left _ _) hB, fun v hv => ?_⟩
  have h2 : ¬ (p : ℤ) ∣ (derivative f).eval a := by
    intro h
    have e := congrArg (eval a) hUW
    simp only [eval_add, eval_mul, eval_C] at e
    have hdv : (p : ℤ) ∣ D := by rw [← e]; exact dvd_add (ha.mul_left _) (h.mul_left _)
    have h3 : p ≤ D.natAbs := Nat.le_of_dvd (Int.natAbs_pos.2 hD) (Int.natCast_dvd.1 hdv)
    have := lt_of_le_of_lt (le_max_right B D.natAbs) hB
    omega
  obtain ⟨z, hz⟩ := hensel v hp hv f hm a ha h2
  refine splits_of_root P hP _ hβ z ?_
  rw [hmap, aeval_def, eval₂_map]
  have e : (algebraMap ℚ (AdelicSymplecticBasics.Fv F v)).comp (algebraMap ℤ ℚ) = Int.castRingHom _ := RingHom.ext_int _ _
  rw [e]
  rwa [IsRoot.def, eval_map] at hz
theorem exists_primes (P : ℚ[X]) (B : ℕ) : ∃ p : ℕ, p.Prime ∧ B < p ∧ ∀ v : AdelicSymplecticBasics.Pl F,
    (p : 𝓞 F) ∈ v.asIdeal → (P.map (algebraMap ℚ (AdelicSymplecticBasics.Fv F v))).Splits := by
  have : NumberField P.SplittingField :=
    { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  exact exists_primes_aux (L := P.SplittingField) P (algebraMap ℚ P.SplittingField) (SplittingField.splits P) B
theorem exists_place {p : ℕ} (hp : p.Prime) : ∃ v : AdelicSymplecticBasics.Pl F, (p : 𝓞 F) ∈ v.asIdeal := by
  have hnu : Ideal.span {(p : 𝓞 F)} ≠ ⊤ := by
    intro h
    have h1 := congrArg Ideal.absNorm h
    have e : (p : 𝓞 F) = algebraMap ℤ (𝓞 F) (p : ℤ) := by simp
    rw [Ideal.absNorm_top, Ideal.absNorm_span_singleton, e, Algebra.norm_algebraMap] at h1
    have hd : 0 < Module.finrank ℤ (𝓞 F) := Module.finrank_pos
    rw [Int.natAbs_pow, Int.natAbs_natCast, Nat.pow_eq_one] at h1
    rcases h1 with h1 | h1
    · exact hp.one_lt.ne' h1
    · omega
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hnu
  have hpm : (p : 𝓞 F) ∈ m := hle (Ideal.mem_span_singleton_self _)
  have hne : m ≠ ⊥ := by
    rintro rfl
    exact (Nat.cast_ne_zero.2 hp.ne_zero) ((Ideal.mem_bot).1 hpm)
  exact ⟨⟨m, hm.isPrime, hne⟩, hpm⟩
theorem prime_sub (v : AdelicSymplecticBasics.Pl F) : {p : ℕ | p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal}.Subsingleton := by
  rintro p ⟨hp, hv⟩ q ⟨hq, hw⟩
  by_contra hne
  have hc : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 ((Nat.coprime_primes hp hq).2 hne)
  obtain ⟨a, b, e⟩ := hc.map (Int.castRingHom (𝓞 F))
  have h1 : (1 : 𝓞 F) ∈ v.asIdeal := by
    rw [← e]
    simp only [eq_intCast, Int.cast_natCast]
    exact add_mem (Ideal.mul_mem_left _ _ hv) (Ideal.mul_mem_left _ _ hw)
  exact (Ideal.ne_top_iff_one _).1 v.isPrime.ne_top h1
theorem infinite_places (P₁ : F[X]) (P₀ : ℚ[X]) (h0 : P₀ ≠ 0) (hd : P₁ ∣ P₀.map (algebraMap ℚ F)) :
    {v : AdelicSymplecticBasics.Pl F | (∃ p : ℕ, p.Prime ∧ (p : 𝓞 F) ∈ v.asIdeal) ∧
      (P₁.map (algebraMap F (AdelicSymplecticBasics.Fv F v))).Splits}.Infinite := by
  intro hV
  have hS : {p : ℕ | p.Prime ∧ ∀ v : AdelicSymplecticBasics.Pl F, (p : 𝓞 F) ∈ v.asIdeal →
      (P₀.map (algebraMap ℚ (AdelicSymplecticBasics.Fv F v))).Splits}.Infinite :=
    Set.infinite_of_forall_exists_gt fun B => by
      obtain ⟨p, hp, hB, h⟩ := exists_primes (F := F) P₀ B
      exact ⟨p, ⟨hp, h⟩, hB⟩
  refine hS ((hV.biUnion fun v _ => (prime_sub v).finite).subset ?_)
  rintro p ⟨hp, h⟩
  obtain ⟨v, hv⟩ := exists_place (F := F) hp
  simp only [Set.mem_iUnion]
  refine ⟨v, ⟨⟨p, hp, hv⟩, ?_⟩, hp, hv⟩
  have e : (algebraMap F (AdelicSymplecticBasics.Fv F v)).comp (algebraMap ℚ F) = algebraMap ℚ (AdelicSymplecticBasics.Fv F v) := RingHom.ext_rat _ _
  refine (h v hv).of_dvd (Polynomial.map_ne_zero h0) ?_
  rw [← e, ← Polynomial.map_map]
  exact Polynomial.map_dvd _ hd
end deg1
end DedekindConjecture
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃)
open AutomorphicComparison (GLv)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

def B (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) : Module.Basis (Fin n) F K :=
  haveI := IsIntegralClosure.isLocalization (𝓞 F) F K (𝓞 K)
  b.localizationLocalization F (𝓞 F)⁰ K

def coords (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (α : K) : Fin n → F := fun j => (B b).repr α j

variable (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K))

theorem B_apply (i : Fin n) : B b i = ((b i : 𝓞 K) : K) := by
  have := IsIntegralClosure.isLocalization (𝓞 F) F K (𝓞 K)
  exact b.localizationLocalization_apply F (𝓞 F)⁰ K i

theorem coords_int (a : 𝓞 K) (j : Fin n) : coords b (a : K) j = ((b.repr a j : 𝓞 F) : F) := by
  have := IsIntegralClosure.isLocalization (𝓞 F) F K (𝓞 K)
  exact b.localizationLocalization_repr_algebraMap F (𝓞 F)⁰ K a j

theorem vec_eq : vec b = coords b 1 := by
  ext j; rw [vec, show (1 : K) = ((1 : 𝓞 K) : K) by simp, coords_int]

theorem coords_add (α β : K) : coords b (α + β) = coords b α + coords b β := by
  ext j; simp [coords]

theorem coords_smul (a : F) (α : K) : coords b (a • α) = a • coords b α := by
  ext j; simp [coords]

theorem coords_sum (α : K) : α = ∑ i, coords b α i • B b i := ((B b).sum_repr α).symm

theorem coords_inj {α β : K} (h : coords b α = coords b β) : α = β := by
  rw [coords_sum b α, coords_sum b β, h]

theorem coords_B (i : Fin n) : coords b (B b i) = Pi.single i 1 := by
  ext j; simp [coords, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]

theorem row_eq (M : Matrix (Fin n) (Fin n) F) (i : Fin n) : Pi.single i 1 ᵥ* M = M i := by
  ext j; simp [vecMul, dotProduct, Pi.single_apply]

theorem coords_B_mul (i : Fin n) (β : 𝓞 K) : coords b (B b i * β) = mat b β i := by
  ext j
  rw [B_apply, show ((b i : 𝓞 K) : K) * (β : K) = ((β * b i : 𝓞 K) : K) by push_cast; ring, coords_int]
  rfl

theorem coords_mul (α : K) (β : 𝓞 K) : coords b (α * β) = coords b α ᵥ* mat b β := by
  conv_lhs => rw [coords_sum b α]
  rw [Finset.sum_mul]
  have : ∀ (s : Finset (Fin n)), coords b (∑ i ∈ s, coords b α i • B b i * β) =
      ∑ i ∈ s, coords b α i • mat b β i := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext j; simp [coords]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coords_add, ih, smul_mul_assoc, coords_smul,
        coords_B_mul]
  rw [this]
  ext j
  simp [vecMul, dotProduct, Finset.sum_apply, mul_comm]

theorem mat_ext {M M' : Matrix (Fin n) (Fin n) F} (h : ∀ α : K, coords b α ᵥ* M = coords b α ᵥ* M') : M = M' := by
  ext i j
  have := congrFun (h (B b i)) j
  rwa [coords_B, row_eq, row_eq] at this

theorem mat_mul (β β' : 𝓞 K) : mat b (β * β') = mat b β * mat b β' :=
  mat_ext b fun α => by
    rw [← coords_mul, ← vecMul_vecMul, ← coords_mul, ← coords_mul]; push_cast; ring_nf

theorem mat_one : mat b 1 = 1 := mat_ext b fun α => by rw [← coords_mul]; simp

theorem mat_comm (β β' : 𝓞 K) : mat b β * mat b β' = mat b β' * mat b β := by
  rw [← mat_mul, ← mat_mul, mul_comm]

theorem mat_pow (β : 𝓞 K) (k : ℕ) : mat b (β ^ k) = mat b β ^ k := by
  induction k with
  | zero => simp [mat_one]
  | succ k ih => rw [pow_succ, mat_mul, ih, pow_succ]

def IsIntegralElement (a : F) : Prop := ∃ r : 𝓞 F, (r : F) = a

theorem isIntegralElement_coe (r : 𝓞 F) : IsIntegralElement (r : F) := ⟨r, rfl⟩

theorem isIntegralElement_coords (a : 𝓞 K) (j : Fin n) : IsIntegralElement (coords b (a : K) j) := by
  rw [coords_int]; exact isIntegralElement_coe _

theorem isIntegralElement_mat (β : 𝓞 K) (i j : Fin n) : IsIntegralElement (mat b β i j) := isIntegralElement_coe _

theorem isIntegralElement_add {a c : F} (ha : IsIntegralElement a) (hc : IsIntegralElement c) : IsIntegralElement (a + c) := by
  obtain ⟨r, rfl⟩ := ha; obtain ⟨t, rfl⟩ := hc; exact ⟨r + t, by push_cast; rfl⟩

theorem isIntegralElement_mul {a c : F} (ha : IsIntegralElement a) (hc : IsIntegralElement c) : IsIntegralElement (a * c) := by
  obtain ⟨r, rfl⟩ := ha; obtain ⟨t, rfl⟩ := hc; exact ⟨r * t, by push_cast; rfl⟩

theorem isIntegralElement_sum {ι : Type} (s : Finset ι) (f : ι → F) (h : ∀ i ∈ s, IsIntegralElement (f i)) : IsIntegralElement (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isIntegralElement_add (h a (Finset.mem_insert_self a s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem isIntegralElement_vecMul {η : Fin n → F} {M : Matrix (Fin n) (Fin n) F} (hη : ∀ i, IsIntegralElement (η i))
    (hM : ∀ i j, IsIntegralElement (M i j)) (j : Fin n) : IsIntegralElement ((η ᵥ* M) j) := by
  simp only [vecMul, dotProduct]
  exact isIntegralElement_sum _ _ fun i _ => isIntegralElement_mul (hη i) (hM i j)

theorem int_of_coords {α : K} (h : ∀ j, IsIntegralElement (coords b α j)) : ∃ a : 𝓞 K, (a : K) = α := by
  choose r hr using h
  refine ⟨∑ j, r j • b j, ?_⟩
  conv_rhs => rw [coords_sum b α]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [B_apply, ← hr j, Algebra.smul_def, Algebra.smul_def]
  rw [IsScalarTower.algebraMap_apply (𝓞 F) F K]

variable {b} in
theorem isIntegralElement_iff_norm_le_one (a : F) : IsIntegralElement a ↔ ∀ v : Pl F, ‖toV v a‖ ≤ 1 := by
  refine ⟨fun ⟨r, hr⟩ v => hr ▸ SymplecticTransfer.norm_toCompletion_integer_le_one r, fun h => ?_⟩
  have h2 : ∀ v : Pl F, v.valuation F a ≤ 1 := fun v => by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact (SymplecticTransfer.mem_int_iff _).2 (h v)
  obtain ⟨r, hr⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one F a h2
  exact ⟨r, hr⟩

theorem pi_norm_le_one_iff {m : Type} [Fintype m] {v : Pl F} (u : m → Fv F v) : ‖u‖ ≤ 1 ↔ ∀ i, ‖u i‖ ≤ 1 :=
  pi_norm_le_iff_of_nonneg zero_le_one

theorem norm_vecMul_le_one_iff_of_mem_integralGL {v : Pl F} {k : GLv (Fin n) v} (hk : k ∈ IntegralGLSubgroup v (Fin n)) (u : Fin n → Fv F v) :
    ‖u ᵥ* k.val‖ ≤ 1 ↔ ‖u‖ ≤ 1 := by
  refine ⟨fun h => ?_, fun h => (SymplecticTransfer.norm_vecMul_le (SymplecticTransfer.mem_integralGLSubgroup.1 hk).1 u).trans h⟩
  have e : u = (u ᵥ* k.val) ᵥ* (k⁻¹).val := by
    rw [vecMul_vecMul, ← Units.val_mul, mul_inv_cancel, Units.val_one, vecMul_one]
  rw [e]; exact (SymplecticTransfer.norm_vecMul_le (SymplecticTransfer.mem_integralGLSubgroup.1 hk).2 _).trans h

theorem xv_vecMul_eq_vecMul_map (v : Pl F) (η : Fin n → F) (M : Matrix (Fin n) (Fin n) F) :
    xv v (η ᵥ* M) = xv v η ᵥ* M.map (toV v) := by
  ext j; simp [xv, vecMul, dotProduct, toV]

theorem localGL_val_eq_map (v : Pl F) (δ : GL (Fin n) F) : (gv v δ).val = δ.val.map (toV v) := rfl

theorem forall_isIntegralElement_iff_norm_le_one (η : Fin n → F) : (∀ j, IsIntegralElement (η j)) ↔ ∀ v : Pl F, ‖xv v η‖ ≤ 1 := by
  simp only [pi_norm_le_one_iff, isIntegralElement_iff_norm_le_one]
  exact ⟨fun h v j => h j v, fun h j v => h v j⟩

end DedekindConjecture.goods
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃)
open AutomorphicComparison (GLv)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

section intM
variable {v : Pl F}
theorem integralMatrix_smul {c : Fv F v} (hc : ‖c‖ ≤ 1) {g : Matrix (Fin n) (Fin n) (Fv F v)} (hg : IsIntegralMatrix₃ v g) :
    IsIntegralMatrix₃ v (c • g) := fun i j => by
  rw [Matrix.smul_apply, smul_eq_mul, norm_mul]; exact mul_le_one₀ hc (norm_nonneg _) (hg i j)
theorem integralMatrix_pow {g : Matrix (Fin n) (Fin n) (Fv F v)} (hg : IsIntegralMatrix₃ v g) (k : ℕ) : IsIntegralMatrix₃ v (g ^ k) := by
  induction k with
  | zero => simpa using SymplecticTransfer.IsIntegralMatrix₃.one
  | succ k ih => rw [pow_succ]; exact ih.mul hg
theorem integralMatrix_sum (s : Finset (Fin n)) (f : Fin n → Matrix (Fin n) (Fin n) (Fv F v)) (h : ∀ i, IsIntegralMatrix₃ v (f i)) :
    IsIntegralMatrix₃ v (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => intro i j; simp
  | insert a s ha ih => rw [Finset.sum_insert ha]; exact (h a).add ih
theorem integralMatrix_map_of_isIntegralElement {M : Matrix (Fin n) (Fin n) F} (h : ∀ i j, IsIntegralElement (M i j)) : IsIntegralMatrix₃ v (M.map (toV v)) :=
  fun i j => (isIntegralElement_iff_norm_le_one _).1 (h i j) v
theorem norm_localVec_le_one {η : Fin n → F} (h : ∀ j, IsIntegralElement (η j)) : ‖xv v η‖ ≤ 1 := (forall_isIntegralElement_iff_norm_le_one η).1 h v
theorem integralMatrix_inv {C : Matrix (Fin n) (Fin n) (Fv F v)} (hC : IsIntegralMatrix₃ v C) (hd : ‖C.det‖ = 1) : IsIntegralMatrix₃ v C⁻¹ := by
  intro i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, hd, inv_one, one_mul]
  exact hC.adjugate i j
end intM

theorem mul_row {R : Type} [CommRing R] (A X : Matrix (Fin n) (Fin n) R) (i : Fin n) : (A * X) i = A i ᵥ* X := by
  ext j; simp [mul_apply, vecMul, dotProduct]

variable (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K))

theorem isIntegralElement_vec (j : Fin n) : IsIntegralElement (vec b j) := by
  rw [vec_eq, show (1 : K) = ((1 : 𝓞 K) : K) by simp]; exact isIntegralElement_coords b 1 j

theorem cyc_comb {θ : 𝓞 K} {γ : GL (Fin n) F} (hγ : γ.val = mat b θ) (v : Pl F)
    (hc : ‖(cyc (gv v γ).val (xv v (vec b))).det‖ = 1) (β : 𝓞 K) :
    ∃ c : Fin n → Fv F v, (∀ i, ‖c i‖ ≤ 1) ∧ (mat b β).map (toV v) = ∑ i : Fin n, c i • (gv v γ).val ^ (i : ℕ) := by
  set g := (gv v γ).val with hg
  set ξ := xv v (vec b) with hξd
  set C := cyc g ξ with hCd
  set M := (mat b β).map (toV v) with hMd
  have gM : Commute g M := by
    rw [hg, localGL_val_eq_map, hγ, hMd]; show _ * _ = _ * _; rw [← Matrix.map_mul, ← Matrix.map_mul, mat_comm]
  have gI : IsIntegralMatrix₃ v g := by rw [hg, localGL_val_eq_map, hγ]; exact integralMatrix_map_of_isIntegralElement (isIntegralElement_mat b θ)
  have CI : IsIntegralMatrix₃ v C := fun i j => by
    have : ‖ξ ᵥ* g ^ (i : ℕ)‖ ≤ 1 := (SymplecticTransfer.norm_vecMul_le (integralMatrix_pow gI _) ξ).trans (norm_localVec_le_one (isIntegralElement_vec b))
    exact (pi_norm_le_one_iff _).1 this j
  have Cinv : IsIntegralMatrix₃ v C⁻¹ := integralMatrix_inv CI hc
  have Cdet : IsUnit C.det := by
    rw [isUnit_iff_ne_zero]; intro h; rw [h, norm_zero] at hc; exact zero_ne_one hc
  have ξM : ξ ᵥ* M = xv v (coords b (β : K)) := by
    rw [hξd, hMd, ← xv_vecMul_eq_vecMul_map, vec_eq, ← coords_mul, one_mul]
  set c := (ξ ᵥ* M) ᵥ* C⁻¹ with hcd
  refine ⟨c, fun i => (pi_norm_le_one_iff _).1 ((SymplecticTransfer.norm_vecMul_le Cinv _).trans
    (by rw [ξM]; exact norm_localVec_le_one (isIntegralElement_coords b β))) i, ?_⟩
  set P := ∑ i : Fin n, c i • g ^ (i : ℕ) with hPd
  have gP : Commute g P := Commute.sum_right _ _ _ fun i _ => ((Commute.refl g).pow_right _).smul_right _
  have ξP : ξ ᵥ* P = ξ ᵥ* M := by
    have : ξ ᵥ* P = c ᵥ* C := by
      funext j
      simp only [hPd, hCd, cyc, vecMul, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.mul_sum, of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [this, hcd, vecMul_vecMul, nonsing_inv_mul _ Cdet, vecMul_one]
  have rowC : ∀ X : Matrix (Fin n) (Fin n) (Fv F v), Commute g X →
      C * X = of fun i : Fin n => (ξ ᵥ* X) ᵥ* g ^ (i : ℕ) := by
    intro X hX; refine Matrix.ext fun i j => ?_
    have : (C * X) i = (ξ ᵥ* X) ᵥ* g ^ (i : ℕ) := by
      have hCi : C i = ξ ᵥ* g ^ (i : ℕ) := rfl
      rw [mul_row, hCi, vecMul_vecMul, vecMul_vecMul, (hX.pow_left (i : ℕ)).eq]
    rw [of_apply]; exact congrFun this j
  have hCMP : C * M = C * P := by rw [rowC M gM, rowC P gP, ξP]
  calc M = C⁻¹ * (C * M) := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ Cdet, Matrix.one_mul]
    _ = P := by rw [hCMP, ← Matrix.mul_assoc, nonsing_inv_mul _ Cdet, Matrix.one_mul]

def Lam (x : SimpleTraceFormula.GF F n) : Set K := {α | ∀ v, ‖xv v (coords b α) ᵥ* (SimpleTraceFormula.cp v x).val‖ ≤ 1}

theorem mem_Lam_iff (x : SimpleTraceFormula.GF F n) (δ : GL (Fin n) F) (hδ : ∀ v, (gv v δ)⁻¹ * SimpleTraceFormula.cp v x ∈ IntegralGLSubgroup v (Fin n))
    (α : K) : α ∈ Lam b x ↔ ∀ j, IsIntegralElement ((coords b α ᵥ* δ.val) j) := by
  rw [forall_isIntegralElement_iff_norm_le_one]
  show (∀ v, _) ↔ _
  refine forall_congr' fun v => ?_
  have e : (SimpleTraceFormula.cp v x).val = (gv v δ).val * ((gv v δ)⁻¹ * SimpleTraceFormula.cp v x).val := by
    rw [← Units.val_mul, mul_inv_cancel_left]
  rw [xv_vecMul_eq_vecMul_map, ← localGL_val_eq_map, e, ← vecMul_vecMul, norm_vecMul_le_one_iff_of_mem_integralGL (hδ v)]

def Cond (γ : GL (Fin n) F) (S : Finset (Pl F)) (x : SimpleTraceFormula.GF F n) : Prop := (∀ v ∈ S, SimpleTraceFormula.cp v x = 1) ∧
  ∀ w ∉ S, (SimpleTraceFormula.cp w x)⁻¹ * gv w γ * SimpleTraceFormula.cp w x ∈ IntegralGLSubgroup w (Fin n) ∧ ‖xv w (vec b) ᵥ* (SimpleTraceFormula.cp w x).val‖ ≤ 1

structure Hyp (θ : 𝓞 K) (γ : GL (Fin n) F) (S : Finset (Pl F)) : Prop where
  eq : γ.val = mat b θ
  good : ∀ v ∉ S, ‖(gv v γ).val.det‖ = 1 ∧ ‖(cyc (gv v γ).val (xv v (vec b))).det‖ = 1

variable {b}
variable {θ : 𝓞 K} {γ : GL (Fin n) F} {S : Finset (Pl F)} {x : SimpleTraceFormula.GF F n}

theorem one_mem_Lam (hx : Cond b γ S x) : (1 : K) ∈ Lam b x := fun v => by
  by_cases hv : v ∈ S
  · rw [hx.1 v hv, Units.val_one, vecMul_one, ← vec_eq]; exact norm_localVec_le_one (isIntegralElement_vec b)
  · rw [← vec_eq]; exact (hx.2 v hv).2

theorem add_mem_Lam {α α' : K} (h : α ∈ Lam b x) (h' : α' ∈ Lam b x) : α + α' ∈ Lam b x := fun v => by
  have e : xv v (coords b (α + α')) = xv v (coords b α) + xv v (coords b α') := by
    ext j; simp [xv, coords_add]
  rw [e, add_vecMul, pi_norm_le_one_iff]; intro i; rw [Pi.add_apply]
  exact SymplecticTransfer.norm_add_le_of_le_local ((pi_norm_le_one_iff _).1 (h v) i) ((pi_norm_le_one_iff _).1 (h' v) i)

theorem zero_mem_Lam : (0 : K) ∈ Lam b x := fun v => by
  have e : xv v (coords b 0) = 0 := by ext j; simp [xv, coords]
  rw [e, zero_vecMul, norm_zero]; exact zero_le_one

theorem mul_mem_Lam (H : Hyp b θ γ S) (hx : Cond b γ S x) {α : K} (h : α ∈ Lam b x) (β : 𝓞 K) :
    α * β ∈ Lam b x := fun v => by
  rw [coords_mul, xv_vecMul_eq_vecMul_map]
  by_cases hv : v ∈ S
  · rw [hx.1 v hv, Units.val_one, vecMul_one]
    have := h v
    rw [hx.1 v hv, Units.val_one, vecMul_one] at this
    exact (SymplecticTransfer.norm_vecMul_le (integralMatrix_map_of_isIntegralElement (isIntegralElement_mat b β)) _).trans this
  · obtain ⟨c, hc, hM⟩ := cyc_comb b H.eq v (H.good v hv).2 β
    set X := SimpleTraceFormula.cp v x with hX
    have hk := (hx.2 v hv).1
    set h' := X⁻¹ * gv v γ * X with hh'
    have sc : SemiconjBy X.val h'.val (gv v γ).val := by
      show X.val * h'.val = (gv v γ).val * X.val
      rw [← Units.val_mul, ← Units.val_mul, hh']; congr 1; group
    set Q := ∑ i : Fin n, c i • h'.val ^ (i : ℕ)
    have e : (∑ i : Fin n, c i • (gv v γ).val ^ (i : ℕ)) * X.val = X.val * Q := by
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_mul_assoc, mul_smul_comm, (sc.pow_right (i : ℕ)).eq]
    have QI : IsIntegralMatrix₃ v Q := integralMatrix_sum _ _ fun i => integralMatrix_smul (hc i) (integralMatrix_pow (SymplecticTransfer.mem_integralGLSubgroup.1 hk).1 _)
    rw [hM, vecMul_vecMul, e, ← vecMul_vecMul]
    exact (SymplecticTransfer.norm_vecMul_le QI _).trans (h v)

def LatticeSpan (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (x : SimpleTraceFormula.GF F n) : Submodule (𝓞 K) K :=
  Submodule.span (𝓞 K) (Lam b x)

theorem mem_latticeSpan_iff (H : Hyp b θ γ S) (hx : Cond b γ S x) (α : K) : α ∈ LatticeSpan b x ↔ α ∈ Lam b x := by
  refine ⟨fun h => ?_, fun h => Submodule.subset_span h⟩
  induction h using Submodule.span_induction with
  | mem y hy => exact hy
  | zero => exact zero_mem_Lam
  | add y z _ _ hy hz => exact add_mem_Lam hy hz
  | smul r y _ hy =>
    rw [Algebra.smul_def, mul_comm]; exact mul_mem_Lam H hx hy r

end DedekindConjecture.goods
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃)
open AutomorphicComparison (GLv)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

theorem exists_int_mat {M : Matrix (Fin n) (Fin n) F} (h : ∀ i j, IsIntegralElement (M i j)) :
    ∃ Mo : Matrix (Fin n) (Fin n) (𝓞 F), M = Mo.map (algebraMap (𝓞 F) F) := by
  choose r hr using h
  exact ⟨of fun i j => r i j, by ext i j; simp [← hr]⟩

theorem isIntegralElement_map_algebraMap (Mo : Matrix (Fin n) (Fin n) (𝓞 F)) (i j : Fin n) : IsIntegralElement (Mo.map (algebraMap (𝓞 F) F) i j) :=
  ⟨Mo i j, rfl⟩

theorem coe_algebraMap_ringOfIntegers₂ (s : 𝓞 F) : ((algebraMap (𝓞 F) (𝓞 K) s : 𝓞 K) : K) = algebraMap F K (s : F) := by
  rw [show ((algebraMap (𝓞 F) (𝓞 K) s : 𝓞 K) : K) = algebraMap (𝓞 K) K (algebraMap (𝓞 F) (𝓞 K) s) from rfl,
    ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (𝓞 F) F K]

theorem det_map' {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (M : Matrix (Fin n) (Fin n) R) :
    (M.map f).det = f M.det := (RingHom.map_det f M).symm

theorem adj_map' {R T : Type} [CommRing R] [CommRing T] (f : R →+* T) (M : Matrix (Fin n) (Fin n) R) :
    (M.map f).adjugate = M.adjugate.map f := (RingHom.map_adjugate f M).symm

def LatticeColonIdeal (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (x : SimpleTraceFormula.GF F n) : Ideal (𝓞 K) where
  carrier := {β | ∀ α ∈ Lam b x, ∃ a : 𝓞 K, (a : K) = (β : K) * α}
  add_mem' := fun {p q} hp hq α hα => by
    obtain ⟨a, ha⟩ := hp α hα; obtain ⟨c, hc⟩ := hq α hα
    exact ⟨a + c, by
      rw [show ((a + c : 𝓞 K) : K) = (a : K) + (c : K) from rfl, show ((p + q : 𝓞 K) : K) = (p : K) + (q : K) from rfl,
        ha, hc]; ring⟩
  zero_mem' := fun α _ => ⟨0, by simp⟩
  smul_mem' := fun r p hp α hα => by
    obtain ⟨a, ha⟩ := hp α hα
    exact ⟨r * a, by
      rw [smul_eq_mul, show ((r * a : 𝓞 K) : K) = (r : K) * (a : K) from rfl,
        show ((r * p : 𝓞 K) : K) = (r : K) * (p : K) from rfl, ha]; ring⟩

variable {b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)} {θ : 𝓞 K} {γ : GL (Fin n) F} {S : Finset (Pl F)}
  {x : SimpleTraceFormula.GF F n}

section delta
variable (H : Hyp b θ γ S) (hx : Cond b γ S x) {δ : GL (Fin n) F}
  (hδ : ∀ v, (gv v δ)⁻¹ * SimpleTraceFormula.cp v x ∈ IntegralGLSubgroup v (Fin n))
include H hx hδ

theorem delta_int : ∀ i j, IsIntegralElement (δ.val i j) := by
  intro i j
  have hB : B b i ∈ Lam b x := by
    have := mul_mem_Lam H hx (one_mem_Lam hx) (b i); rwa [one_mul, ← B_apply] at this
  have := (mem_Lam_iff b x δ hδ _).1 hB j
  rwa [coords_B, row_eq] at this

theorem det_mul_mem {δo : Matrix (Fin n) (Fin n) (𝓞 F)} (hδo : δ.val = δo.map (algebraMap (𝓞 F) F))
    {α : K} (hα : α ∈ Lam b x) : ∃ a : 𝓞 K, (a : K) = ((algebraMap (𝓞 F) (𝓞 K) δo.det : 𝓞 K) : K) * α := by
  refine int_of_coords b fun j => ?_
  have hd : δ.val.det = (δo.det : F) := by rw [hδo, det_map']
  have e : coords b (((algebraMap (𝓞 F) (𝓞 K) δo.det : 𝓞 K) : K) * α) =
      (coords b α ᵥ* δ.val) ᵥ* δ.val.adjugate := by
    rw [coe_algebraMap_ringOfIntegers₂, ← Algebra.smul_def, coords_smul, vecMul_vecMul, mul_adjugate, ← hd, vecMul_smul, vecMul_one]
  rw [e]
  refine isIntegralElement_vecMul ((mem_Lam_iff b x δ hδ α).1 hα) (fun i k => ?_) j
  rw [hδo, adj_map']; exact isIntegralElement_map_algebraMap _ i k

theorem det_ne {δo : Matrix (Fin n) (Fin n) (𝓞 F)} (hδo : δ.val = δo.map (algebraMap (𝓞 F) F)) :
    δo.det ≠ 0 := by
  intro h0
  have hd : δ.val.det = (δo.det : F) := by rw [hδo, det_map']
  have := (Matrix.isUnits_det_units δ).ne_zero
  rw [hd, h0] at this; exact this (by simp)

theorem lam_frac : IsFractional (𝓞 K)⁰ (LatticeSpan b x) := by
  obtain ⟨δo, hδo⟩ := exists_int_mat (delta_int H hx hδ)
  have d0 := det_ne H hx hδ hδo
  refine ⟨algebraMap (𝓞 F) (𝓞 K) δo.det, mem_nonZeroDivisors_of_ne_zero ?_, fun y hy => ?_⟩
  · intro h; apply d0
    exact (FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 K)) (by rw [h, map_zero])
  · rw [mem_latticeSpan_iff H hx] at hy
    obtain ⟨a, ha⟩ := det_mul_mem H hx hδ hδo hy
    exact ⟨a, by rw [Algebra.smul_def, ← ha]⟩

theorem id_S : ∀ v ∈ S, ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ algebraMap (𝓞 F) (𝓞 K) s ∈ LatticeColonIdeal b x := by
  intro v hv
  obtain ⟨δo, hδo⟩ := exists_int_mat (delta_int H hx hδ)
  refine ⟨δo.det, fun hm => ?_, fun α hα => det_mul_mem H hx hδ hδo hα⟩
  have hk : gv v δ ∈ IntegralGLSubgroup v (Fin n) := by
    have := inv_mem (hδ v); rwa [hx.1 v hv, mul_one, inv_inv] at this
  have h1 := SymplecticTransfer.norm_det_integralGLSubgroup hk
  rw [localGL_val_eq_map, det_map', hδo, det_map'] at h1
  have h2 := (SymplecticTransfer.norm_toCompletion_lt_one_iff₂ (v := v) δo.det).2 hm
  have : ‖toV v ((δo.det : 𝓞 F) : F)‖ = 1 := h1
  linarith
end delta

def LatticeFractionalIdeal (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (x : SimpleTraceFormula.GF F n) (hf : IsFractional (𝓞 K)⁰ (LatticeSpan b x)) :
    FractionalIdeal (𝓞 K)⁰ K := ⟨LatticeSpan b x, hf⟩

section J
variable (H : Hyp b θ γ S) (hx : Cond b γ S x) (hf : IsFractional (𝓞 K)⁰ (LatticeSpan b x))
include H hx

theorem mem_latticeFractionalIdeal (y : K) : y ∈ LatticeFractionalIdeal b x hf ↔ y ∈ Lam b x := mem_latticeSpan_iff H hx y

theorem JF_ne_zero₂ : LatticeFractionalIdeal b x hf ≠ 0 := by
  intro h
  have := (mem_latticeFractionalIdeal H hx hf 1).2 (one_mem_Lam hx)
  rw [h, FractionalIdeal.mem_zero_iff] at this; exact one_ne_zero this

theorem one_le_latticeFractionalIdeal : 1 ≤ LatticeFractionalIdeal b x hf := by
  intro y hy
  obtain ⟨a, rfl⟩ := (FractionalIdeal.mem_one_iff _).1 hy
  have := mul_mem_Lam H hx (one_mem_Lam hx) a
  rw [one_mul] at this
  exact (mem_latticeFractionalIdeal H hx hf _).2 this

theorem id_coe : (LatticeColonIdeal b x : FractionalIdeal (𝓞 K)⁰ K) = (LatticeFractionalIdeal b x hf)⁻¹ := by
  ext y
  rw [FractionalIdeal.mem_coeIdeal, FractionalIdeal.mem_inv_iff (JF_ne_zero₂ H hx hf)]
  constructor
  · rintro ⟨β, hβ, rfl⟩ z hz
    obtain ⟨a, ha⟩ := hβ z ((mem_latticeFractionalIdeal H hx hf z).1 hz)
    exact (FractionalIdeal.mem_one_iff _).2 ⟨a, ha⟩
  · intro h
    obtain ⟨β, hβ⟩ := (FractionalIdeal.mem_one_iff _).1 (h 1 ((mem_latticeFractionalIdeal H hx hf 1).2 (one_mem_Lam hx)))
    rw [mul_one] at hβ
    refine ⟨β, fun α hα => ?_, hβ⟩
    obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).1 (h α ((mem_latticeFractionalIdeal H hx hf α).2 hα))
    exact ⟨a, by have h2 := ha; rw [← hβ] at h2; exact h2⟩

include hf in
theorem id_ne : LatticeColonIdeal b x ≠ ⊥ := by
  intro h
  have := id_coe H hx hf
  rw [h, FractionalIdeal.coeIdeal_bot, eq_comm, inv_eq_zero] at this
  exact JF_ne_zero₂ H hx hf this
end J

theorem adF_eq (x : SimpleTraceFormula.GF F n) : adF x = ∏ᶠ v, ‖(SimpleTraceFormula.cp v x).val.det‖ := by
  have : ∀ v, ‖(SimpleTraceFormula.cp v x).val.det‖ = ‖AutomorphicRepresentationsGL.ev v (AutomorphicRepresentationsGL.adelicDet ((1, x) : AutomorphicRepresentationsGL.GA F (Fin n))).2.val‖ := fun v => by
    rw [show (AutomorphicRepresentationsGL.adelicDet ((1, x) : AutomorphicRepresentationsGL.GA F (Fin n))).2.val = x.val.det from rfl]
    exact congrArg _ (RingHom.map_det (AutomorphicRepresentationsGL.ev v) x.val).symm
  simp only [this]
  simp [adF, RankinSelbergTheory.ad, AutomorphicRepresentationsGL.abI, AutomorphicRepresentationsGL.adelicDet]

theorem prod_formula {a : F} (ha : a ≠ 0) : ∏ᶠ v : Pl F, ‖toV v a‖ = |((Algebra.norm ℚ a : ℚ) : ℝ)|⁻¹ := by
  have h := FinitePlace.prod_eq_inv_abs_norm ha
  rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm] at h
  simp only [FinitePlace.equivHeightOneSpectrum_symm_apply] at h
  have e : (((|(Algebra.norm ℚ a)|⁻¹ : ℚ)) : ℝ) = |((Algebra.norm ℚ a : ℚ) : ℝ)|⁻¹ := by push_cast; rfl
  rw [← e, ← h]
  exact finprod_congr fun v => rfl

end DedekindConjecture.goods
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃)
open AutomorphicComparison (GLv)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

def phi (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (A : Matrix (Fin n) (Fin n) (𝓞 F)) : 𝓞 K →ₗ[𝓞 F] 𝓞 K :=
  (b.equivFun.symm : (Fin n → 𝓞 F) →ₗ[𝓞 F] 𝓞 K) ∘ₗ Matrix.toLin' Aᵀ ∘ₗ (b.equivFun : 𝓞 K →ₗ[𝓞 F] _)

variable (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K))

theorem det_phi (A : Matrix (Fin n) (Fin n) (𝓞 F)) : LinearMap.det (phi b A) = A.det := by
  have := LinearMap.det_conj (Matrix.toLin' Aᵀ) b.equivFun.symm
  rw [LinearMap.det_toLin', det_transpose] at this
  exact this

theorem coords_phi (A : Matrix (Fin n) (Fin n) (𝓞 F)) (β : 𝓞 K) :
    coords b ((phi b A β : 𝓞 K) : K) = coords b (β : K) ᵥ* A.map (algebraMap (𝓞 F) F) := by
  funext j
  rw [coords_int]
  have e : b.repr (phi b A β) j = (Aᵀ *ᵥ b.equivFun β) j := by
    have h1 : b.equivFun (phi b A β) = Aᵀ *ᵥ b.equivFun β := by
      simp only [phi, LinearMap.comp_apply, LinearEquiv.coe_coe, Matrix.toLin'_apply, LinearEquiv.apply_symm_apply]
    exact congrFun h1 j
  rw [e]
  simp only [mulVec, dotProduct, vecMul, transpose_apply, map_apply, coords_int,
    Module.Basis.equivFun_apply]
  rw [show (((∑ i, A i j * b.repr β i : 𝓞 F)) : F) = algebraMap (𝓞 F) F (∑ i, A i j * b.repr β i) from rfl,
    map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_mul, mul_comm]

theorem coords_comb (η : Fin n → F) : coords b (∑ i, η i • B b i) = η := by
  funext j
  simp only [coords, map_sum, map_smul, Module.Basis.repr_self, Finsupp.smul_single,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
  simp

include b in
theorem n_pos : 0 < n := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h
    exact absurd (b.repr.injective (Subsingleton.elim (b.repr 1) (b.repr 0))) one_ne_zero
  · exact h

include b in
theorem norm_alg_det (d : 𝓞 F) : (Algebra.norm ℤ (algebraMap (𝓞 F) (𝓞 K) d)) = Algebra.norm ℤ d ^ n := by
  have : Module.Free (𝓞 F) (𝓞 K) := Module.Free.of_basis b
  rw [← Algebra.norm_norm (S := 𝓞 F), Algebra.norm_algebraMap_of_basis b, map_pow, Fintype.card_fin]

variable {b} {θ : 𝓞 K} {γ : GL (Fin n) F} {S : Finset (Pl F)} {x : SimpleTraceFormula.GF F n}

section
variable (H : Hyp b θ γ S) (hx : Cond b γ S x) {δ : GL (Fin n) F}
  (hδ : ∀ v, (gv v δ)⁻¹ * SimpleTraceFormula.cp v x ∈ IntegralGLSubgroup v (Fin n)) {δo : Matrix (Fin n) (Fin n) (𝓞 F)}
  (hδo : δ.val = δo.map (algebraMap (𝓞 F) F))
include H hx hδ hδo

theorem phi_bij (I : Ideal (𝓞 K)) (hI : ∀ a : 𝓞 K, a ∈ I ↔ ∃ α ∈ Lam b x,
      (a : K) = ((algebraMap (𝓞 F) (𝓞 K) δo.det : 𝓞 K) : K) * α) :
    (∀ β, phi b δo.adjugate β ∈ I) ∧ Function.Injective (phi b δo.adjugate) ∧
      ∀ a ∈ I, ∃ β, phi b δo.adjugate β = a := by
  have hd : δ.val.det = (δo.det : F) := by rw [hδo, det_map']
  have hadj : δo.adjugate.map (algebraMap (𝓞 F) F) = δ.val.adjugate := by rw [hδo, adj_map']
  have d0 : (δo.det : F) ≠ 0 := by rw [← hd]; exact (Matrix.isUnits_det_units δ).ne_zero
  have hcd : ∀ α : K, coords b (((algebraMap (𝓞 F) (𝓞 K) δo.det : 𝓞 K) : K) * α) =
      (coords b α ᵥ* δ.val) ᵥ* δ.val.adjugate := fun α => by
    rw [coe_algebraMap_ringOfIntegers₂, ← Algebra.smul_def, coords_smul, vecMul_vecMul, mul_adjugate, ← hd, vecMul_smul, vecMul_one]
  have hδu : (δ.val * (δ⁻¹).val) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  refine ⟨fun β => ?_, fun β β' h => ?_, fun a ha => ?_⟩
  · rw [hI]
    refine ⟨∑ i, (coords b (β : K) ᵥ* (δ⁻¹).val) i • B b i, ?_, ?_⟩
    all_goals
      have h2 : (coords b (β : K) ᵥ* (δ⁻¹).val) ᵥ* δ.val = coords b (β : K) := by
        rw [vecMul_vecMul, ← Units.val_mul, inv_mul_cancel, Units.val_one, vecMul_one]
    · rw [mem_Lam_iff b x δ hδ, coords_comb, h2]
      exact fun j => isIntegralElement_coords b β j
    · refine coords_inj b ?_
      rw [hcd, coords_phi, coords_comb, h2, hadj]
  · have e : coords b (β : K) ᵥ* δ.val.adjugate = coords b (β' : K) ᵥ* δ.val.adjugate := by
      rw [← hadj, ← coords_phi, ← coords_phi, h]
    have e2 := congrArg (· ᵥ* δ.val) e
    simp only [vecMul_vecMul, adjugate_mul, vecMul_smul, vecMul_one] at e2
    have e3 : coords b (β : K) = coords b (β' : K) :=
      smul_right_injective _ (Matrix.isUnits_det_units δ).ne_zero e2
    exact RingOfIntegers.ext (coords_inj b e3)
  · obtain ⟨α, hα, e⟩ := (hI a).1 ha
    have hi := (mem_Lam_iff b x δ hδ α).1 hα
    have hK : ∃ β : 𝓞 K, coords b (β : K) = coords b α ᵥ* δ.val := by
      obtain ⟨β, hβ⟩ := int_of_coords b (α := ∑ i, (coords b α ᵥ* δ.val) i • B b i) (fun j => by
        rw [coords_comb]; exact hi j)
      exact ⟨β, by rw [hβ, coords_comb]⟩
    obtain ⟨β, hβ⟩ := hK
    refine ⟨β, RingOfIntegers.ext (coords_inj b ?_)⟩
    rw [coords_phi, hadj, hβ, e, hcd]

theorem absNorm_id (hf : IsFractional (𝓞 K)⁰ (LatticeSpan b x)) :
    Ideal.absNorm (LatticeColonIdeal b x) = (Algebra.norm ℤ δo.det).natAbs := by
  have : Module.Free (𝓞 F) (𝓞 K) := Module.Free.of_basis b
  set d : 𝓞 K := algebraMap (𝓞 F) (𝓞 K) δo.det with hdd
  set J := LatticeFractionalIdeal b x hf with hJ
  have hJ0 : J ≠ 0 := JF_ne_zero₂ H hx hf
  have d0 : δo.det ≠ 0 := det_ne H hx hδ hδo
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ (d : K) * J ≤ 1 := by
    intro y hy
    obtain ⟨y', hy', rfl⟩ := (FractionalIdeal.mem_singleton_mul).1 hy
    obtain ⟨a, ha⟩ := det_mul_mem H hx hδ hδo ((mem_latticeFractionalIdeal H hx hf y').1 hy')
    exact (FractionalIdeal.mem_one_iff _).2 ⟨a, ha⟩
  obtain ⟨I, hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle
  have hmem : ∀ a : 𝓞 K, a ∈ I ↔ ∃ α ∈ Lam b x, (a : K) = (d : K) * α := fun a => by
    have h1 : a ∈ I ↔ (a : K) ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [FractionalIdeal.mem_coeIdeal]
      exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨a', h, e⟩ => (RingOfIntegers.ext e : a' = a) ▸ h⟩
    rw [h1, hI, FractionalIdeal.mem_singleton_mul]
    exact ⟨fun ⟨y, hy, e⟩ => ⟨y, (mem_latticeFractionalIdeal H hx hf y).1 hy, e⟩, fun ⟨y, hy, e⟩ => ⟨y, (mem_latticeFractionalIdeal H hx hf y).2 hy, e⟩⟩
  obtain ⟨m1, inj, surj⟩ := phi_bij H hx hδ hδo I hmem
  let f0 : 𝓞 K →+ I :=
    { toFun := fun β => ⟨phi b δo.adjugate β, m1 β⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun p q => Subtype.ext (map_add _ p q) }
  let e : 𝓞 K ≃+ I := AddEquiv.ofBijective f0
    ⟨fun p q h => inj (congrArg Subtype.val h), fun ⟨a, ha⟩ => by
      obtain ⟨β, hβ⟩ := surj a ha; exact ⟨β, Subtype.ext hβ⟩⟩
  have hN := Ideal.natAbs_det_equiv I e
  have hcomp : (Submodule.subtype I).restrictScalars ℤ ∘ₗ (e : 𝓞 K →+ I).toIntLinearMap =
      (phi b δo.adjugate).restrictScalars ℤ := by
    ext β; rfl
  rw [hcomp, LinearMap.det_restrictScalars, det_phi, det_adjugate, map_pow, Fintype.card_fin,
    Int.natAbs_pow] at hN
  have hmul : LatticeColonIdeal b x * I = Ideal.span {d} := by
    apply FractionalIdeal.coeIdeal_injective (K := K)
    show ((LatticeColonIdeal b x * I : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = ((Ideal.span {d} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
    rw [FractionalIdeal.coeIdeal_mul, id_coe H hx hf, hI, FractionalIdeal.coeIdeal_span_singleton,
      mul_left_comm, inv_mul_cancel₀ hJ0, mul_one]
  have hn := congrArg Ideal.absNorm hmul
  rw [map_mul, ← hN, Ideal.absNorm_span_singleton, hdd, norm_alg_det b, Int.natAbs_pow] at hn
  set m := (Algebra.norm ℤ δo.det).natAbs with hm
  have m0 : m ≠ 0 := by
    rw [hm]; simpa [Int.natAbs_eq_zero] using d0
  have np := n_pos b
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel, pow_succ, mul_comm (m ^ k)] at hn
  exact Nat.eq_of_mul_eq_mul_right (pow_pos (Nat.pos_of_ne_zero m0) k) hn

theorem adF_id (hf : IsFractional (𝓞 K)⁰ (LatticeSpan b x)) : adF x = ((Ideal.absNorm (LatticeColonIdeal b x) : ℕ) : ℝ)⁻¹ := by
  have hd : δ.val.det = (δo.det : F) := by rw [hδo, det_map']
  have d0 : (δo.det : F) ≠ 0 := by rw [← hd]; exact (Matrix.isUnits_det_units δ).ne_zero
  have e : ∀ v, ‖(SimpleTraceFormula.cp v x).val.det‖ = ‖toV v (δo.det : F)‖ := fun v => by
    have h1 := SymplecticTransfer.norm_det_integralGLSubgroup (hδ v)
    have e1 : (SimpleTraceFormula.cp v x).val = (gv v δ).val * ((gv v δ)⁻¹ * SimpleTraceFormula.cp v x).val := by
      rw [← Units.val_mul, mul_inv_cancel_left]
    rw [e1, det_mul, norm_mul, h1, mul_one, localGL_val_eq_map, det_map', hd]
  rw [adF_eq]
  simp only [e]
  rw [prod_formula d0, absNorm_id H hx hδ hδo hf, ← Algebra.coe_norm_int, Nat.cast_natAbs]
  push_cast
  rfl
end

end DedekindConjecture.goods
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃)
open AutomorphicComparison (GLv)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}

theorem localGL_mul (v : Pl F) (a c : GL (Fin n) F) : gv v (a * c) = gv v a * gv v c := by
  simp [gv, map_mul]

theorem localGL_inv (v : Pl F) (a : GL (Fin n) F) : gv v a⁻¹ = (gv v a)⁻¹ := by
  simp [gv, map_inv]

variable {b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)} {θ : 𝓞 K} {γ : GL (Fin n) F} {S : Finset (Pl F)}
  {x y : SimpleTraceFormula.GF F n}

theorem gv_mem_integralGL_of_intM {v : Pl F} {g : GL (Fin n) F} (h1 : IsIntegralMatrix₃ v (g.val.map (toV v))) (h2 : IsIntegralMatrix₃ v ((g⁻¹).val.map (toV v))) :
    gv v g ∈ IntegralGLSubgroup v (Fin n) := by
  refine SymplecticTransfer.mem_integralGLSubgroup.2 ⟨h1, ?_⟩
  rw [← localGL_inv]; exact h2

theorem int_of_le {δ δ' : GL (Fin n) F} (hδ : ∀ v, (gv v δ)⁻¹ * SimpleTraceFormula.cp v x ∈ IntegralGLSubgroup v (Fin n))
    (hδ' : ∀ v, (gv v δ')⁻¹ * SimpleTraceFormula.cp v y ∈ IntegralGLSubgroup v (Fin n)) (h : Lam b x ⊆ Lam b y) (i j : Fin n) :
    IsIntegralElement ((δ⁻¹ * δ').val i j) := by
  set α := ∑ k, (δ⁻¹).val i k • B b k with hα
  have hc : coords b α = (δ⁻¹).val i := coords_comb b _
  have h1 : α ∈ Lam b x := by
    rw [mem_Lam_iff b x δ hδ, hc]
    intro k
    have e : (δ⁻¹).val i ᵥ* δ.val = Pi.single i 1 := by
      rw [← mul_row, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      funext l; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e]
    by_cases hk : k = i
    · subst hk; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [Pi.single_apply, hk]⟩
  have := (mem_Lam_iff b y δ' hδ' α).1 (h h1) j
  rwa [hc, ← mul_row, ← Units.val_mul] at this

theorem inj_id [IsPrincipalIdealRing (𝓞 F)] (h : ClassNumberOneGL) (H : Hyp b θ γ S) (hx : Cond b γ S x) (hy : Cond b γ S y)
    (e : LatticeColonIdeal b x = LatticeColonIdeal b y) (v : Pl F) : (SimpleTraceFormula.cp v x)⁻¹ * SimpleTraceFormula.cp v y ∈ IntegralGLSubgroup v (Fin n) := by
  obtain ⟨δ, hδ⟩ := h F n x
  obtain ⟨δ', hδ'⟩ := h F n y
  have hf := lam_frac H hx hδ
  have hf' := lam_frac H hy hδ'
  have hJ : LatticeFractionalIdeal b x hf = LatticeFractionalIdeal b y hf' := by
    have := id_coe H hx hf
    rw [e, id_coe H hy hf'] at this
    exact (inv_inj.1 this).symm
  have hL : ∀ α, α ∈ Lam b x ↔ α ∈ Lam b y := fun α => by
    rw [← mem_latticeFractionalIdeal H hx hf, ← mem_latticeFractionalIdeal H hy hf', hJ]
  have h1 := int_of_le (b := b) hδ hδ' (fun α => (hL α).1)
  have h2 := int_of_le (b := b) hδ' hδ (fun α => (hL α).2)
  have hk : gv v (δ⁻¹ * δ') ∈ IntegralGLSubgroup v (Fin n) := by
    refine gv_mem_integralGL_of_intM (integralMatrix_map_of_isIntegralElement h1) (integralMatrix_map_of_isIntegralElement ?_)
    simpa using h2
  have e1 : (SimpleTraceFormula.cp v x)⁻¹ * SimpleTraceFormula.cp v y =
      ((gv v δ)⁻¹ * SimpleTraceFormula.cp v x)⁻¹ * gv v (δ⁻¹ * δ') * ((gv v δ')⁻¹ * SimpleTraceFormula.cp v y) := by
    rw [localGL_mul, localGL_inv]; group
  rw [e1]
  exact mul_mem (mul_mem (inv_mem (hδ v)) hk) (hδ' v)

variable (b) in
theorem coords_lin (a : Fin n → F) (w : Fin n → K) :
    coords b (∑ i, a i • w i) = a ᵥ* (of fun i => coords b (w i)) := by
  funext j
  simp [coords, vecMul, dotProduct, map_sum]

theorem coe_smul' (r : 𝓞 F) (a : 𝓞 K) : ((r • a : 𝓞 K) : K) = (r : F) • (a : K) := by
  rw [Algebra.smul_def, show ((algebraMap (𝓞 F) (𝓞 K) r * a : 𝓞 K) : K) =
    ((algebraMap (𝓞 F) (𝓞 K) r : 𝓞 K) : K) * (a : K) from rfl, coe_algebraMap_ringOfIntegers₂, ← Algebra.smul_def]

theorem exists_mat [IsPrincipalIdealRing (𝓞 F)] (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (𝔞 : Ideal (𝓞 K)) (h0 : 𝔞 ≠ ⊥) :
    ∃ g : GL (Fin n) F, (∀ i j, IsIntegralElement (g.val i j)) ∧ ∀ y : K,
      y ∈ (𝔞 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ ↔ ∀ j, IsIntegralElement ((coords b y ᵥ* g.val) j) := by
  set J := (𝔞 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ with hJ
  have hA0 : (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rwa [Ne, FractionalIdeal.coeIdeal_eq_zero]
  have hJ0 : J ≠ 0 := inv_ne_zero hA0
  have hmem : ∀ y : K, y ∈ J ↔ ∀ a ∈ 𝔞, ∃ r : 𝓞 K, (r : K) = y * (a : K) := fun y => by
    rw [hJ, FractionalIdeal.mem_inv_iff hA0]
    constructor
    · intro h a ha
      obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1
        (h _ (FractionalIdeal.mem_coeIdeal _ |>.2 ⟨a, ha, rfl⟩))
      exact ⟨r, hr⟩
    · intro h z hz
      obtain ⟨a, ha, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hz
      obtain ⟨r, hr⟩ := h a ha
      exact (FractionalIdeal.mem_one_iff _).2 ⟨r, hr⟩
  have hint : ∀ r : 𝓞 K, (r : K) ∈ J := fun r => (hmem _).2 fun a _ => ⟨r * a, rfl⟩
  set N := Ideal.absNorm 𝔞 with hN
  have N0 : N ≠ 0 := fun h => h0 (Ideal.absNorm_eq_zero_iff.1 h)
  set c : 𝓞 F := (N : 𝓞 F) with hc
  have c0 : (c : F) ≠ 0 := by
    rw [hc]; simpa using N0
  have cK : algebraMap (𝓞 F) (𝓞 K) c = (N : 𝓞 K) := by simp [hc]
  have cmem : algebraMap (𝓞 F) (𝓞 K) c ∈ 𝔞 := by rw [cK]; exact Ideal.absNorm_mem 𝔞
  set cc : 𝓞 K := algebraMap (𝓞 F) (𝓞 K) c with hcc
  have hle : FractionalIdeal.spanSingleton (𝓞 K)⁰ (cc : K) * J ≤ 1 := by
    intro y hy
    obtain ⟨y', hy', rfl⟩ := (FractionalIdeal.mem_singleton_mul).1 hy
    obtain ⟨r, hr⟩ := (hmem y').1 hy' cc cmem
    exact (FractionalIdeal.mem_one_iff _).2 ⟨r, by rw [mul_comm]; exact hr⟩
  obtain ⟨I, hI⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle
  have hImem : ∀ a : 𝓞 K, a ∈ I ↔ ∃ y ∈ J, (a : K) = (cc : K) * y := fun a => by
    have h1 : a ∈ I ↔ (a : K) ∈ (I : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [FractionalIdeal.mem_coeIdeal]
      exact ⟨fun h => ⟨a, h, rfl⟩, fun ⟨a', h, e⟩ => (RingOfIntegers.ext e : a' = a) ▸ h⟩
    rw [h1, hI, FractionalIdeal.mem_singleton_mul]
  have ccK : (cc : K) = algebraMap F K (c : F) := coe_algebraMap_ringOfIntegers₂ c
  have cc0 : (cc : K) ≠ 0 := by
    rw [ccK]; exact (map_ne_zero _).2 c0
  have hI0 : I ≠ ⊥ := by
    intro hb
    have : cc ∈ I := (hImem cc).2 ⟨1, by simpa using hint 1, by simp⟩
    rw [hb, Ideal.mem_bot] at this
    exact cc0 (by rw [this]; rfl)
  let bI := Ideal.selfBasis b I hI0
  let Wm : Matrix (Fin n) (Fin n) F := of fun i => coords b (((bI i : I) : 𝓞 K) : K)
  have hexp : ∀ t : I, ((t : 𝓞 K) : K) = ∑ i, ((bI.repr t i : 𝓞 F) : F) • (((bI i : I) : 𝓞 K) : K) := fun t => by
    conv_lhs => rw [← bI.sum_repr t]
    rw [show ((((∑ i, bI.repr t i • bI i : I) : 𝓞 K)) : K) =
      algebraMap (𝓞 K) K ((∑ i, bI.repr t i • bI i : I) : 𝓞 K) from rfl, Submodule.coe_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => coe_smul' _ _
  have hcrd : ∀ t : I, coords b ((t : 𝓞 K) : K) = (fun i => ((bI.repr t i : 𝓞 F) : F)) ᵥ* Wm := fun t => by
    rw [hexp t, coords_lin]
  have hcb : ∀ j, cc * b j ∈ I := fun j => (hImem _).2 ⟨(b j : K), hint _, rfl⟩
  let C : Matrix (Fin n) (Fin n) F := of fun j i => ((bI.repr ⟨cc * b j, hcb j⟩ i : 𝓞 F) : F)
  have hCW : C * Wm = (c : F) • 1 := by
    refine Matrix.ext fun j l => ?_
    have e1 := congrFun (hcrd ⟨cc * b j, hcb j⟩) l
    have e2 : coords b (((cc * b j : 𝓞 K)) : K) = (c : F) • Pi.single j 1 := by
      rw [show ((cc * b j : 𝓞 K) : K) = (cc : K) * (b j : K) from rfl, ccK, ← Algebra.smul_def, coords_smul,
        ← B_apply, coords_B]
    have e3 := congrFun e2 l
    have e4 : (C * Wm) j l = ((fun i => ((bI.repr ⟨cc * b j, hcb j⟩ i : 𝓞 F) : F)) ᵥ* Wm) l := by
      simp only [mul_apply, vecMul, dotProduct]; rfl
    rw [e4, ← e1]
    show coords b (((cc * b j : 𝓞 K)) : K) l = _
    rw [e3]
    simp [Matrix.smul_apply, Matrix.one_apply, Pi.single_apply, eq_comm]
  let A : Matrix (Fin n) (Fin n) F := (c : F)⁻¹ • Wm
  have hCA : C * A = 1 := by
    rw [Matrix.mul_smul, hCW, smul_smul, inv_mul_cancel₀ c0, one_smul]
  have hAC : A * C = 1 := mul_eq_one_comm.1 hCA
  refine ⟨⟨C, A, hCA, hAC⟩, fun i j => isIntegralElement_coe _, fun y => ?_⟩
  show y ∈ J ↔ ∀ j, IsIntegralElement ((coords b y ᵥ* C) j)
  have hWA : Wm = (c : F) • A := by
    rw [smul_smul, mul_inv_cancel₀ c0, one_smul]
  constructor
  · intro hy j
    have hm : ∃ t : 𝓞 K, (t : K) = (cc : K) * y := by
      obtain ⟨r, hr⟩ := (hmem y).1 hy cc cmem
      exact ⟨r, by rw [hr, mul_comm]⟩
    obtain ⟨t, ht⟩ := hm
    have htI : t ∈ I := (hImem t).2 ⟨y, hy, ht⟩
    have e1 := hcrd ⟨t, htI⟩
    have e2 : coords b (t : K) = (c : F) • coords b y := by
      rw [ht, ccK, ← Algebra.smul_def, coords_smul]
    set u : Fin n → F := fun i => ((bI.repr ⟨t, htI⟩ i : 𝓞 F) : F) with hu
    have e3 : coords b y = u ᵥ* A := by
      have : (c : F) • coords b y = (c : F) • (u ᵥ* A) := by
        rw [← e2, ← vecMul_smul, ← hWA]; exact e1
      exact smul_right_injective _ c0 this
    rw [e3, vecMul_vecMul, hAC, vecMul_one]
    exact isIntegralElement_coe _
  · intro hy
    choose r hr using hy
    set t : I := ∑ i, r i • bI i with ht
    have hrep : ∀ i, ((bI.repr t i : 𝓞 F) : F) = (coords b y ᵥ* C) i := fun i => by
      have : bI.repr t i = r i := by
        rw [ht, map_sum]
        simp [Finsupp.single_apply, Finsupp.smul_single]
      rw [this, hr]
    have e1 : coords b ((t : 𝓞 K) : K) = (c : F) • coords b y := by
      rw [hcrd t]
      have : (fun i => ((bI.repr t i : 𝓞 F) : F)) = coords b y ᵥ* C := funext hrep
      rw [this, vecMul_vecMul, hCW, vecMul_smul, vecMul_one]
    obtain ⟨y', hy', e2⟩ := (hImem t).1 t.2
    have e3 : ((t : 𝓞 K) : K) = (cc : K) * y := by
      refine coords_inj b ?_
      rw [e1, ccK, ← Algebra.smul_def, coords_smul]
    rw [e3] at e2
    rwa [mul_left_cancel₀ cc0 e2]

end DedekindConjecture.goods
end
end
section
open NumberField Matrix IsDedekindDomain
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture.goods
open AdelicSymplecticBasics (Pl Fv toV)
open SymplecticTransfer (IntegralGLSubgroup IsIntegralMatrix₃)
open AutomorphicComparison (GLv)
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}
variable {b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)} {θ : 𝓞 K} {γ : GL (Fin n) F} {S : Finset (Pl F)}

theorem det_conj' {v : Pl F} (a c : GLv (Fin n) v) : (a⁻¹ * c * a).val.det = c.val.det := by
  rw [Units.val_mul, Units.val_mul, det_mul, det_mul, mul_comm (det _) (det c.val), mul_assoc, ← det_mul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one, mul_one]

theorem norm_unit_of {v : Pl F} {s : 𝓞 F} (hs : s ∉ v.asIdeal) : ‖toV v (s : F)‖ = 1 :=
  le_antisymm (SymplecticTransfer.norm_toCompletion_integer_le_one s) (not_lt.1 fun h => hs ((SymplecticTransfer.norm_toCompletion_lt_one_iff₂ s).1 h))

theorem exists_of_ideal [IsPrincipalIdealRing (𝓞 F)] (Sf : SimpleTraceFormula.Soft F n) (H : Hyp b θ γ S) (𝔞 : Ideal (𝓞 K))
    (h0 : 𝔞 ≠ ⊥) (hS : ∀ v ∈ S, ∃ s : 𝓞 F, s ∉ v.asIdeal ∧ algebraMap (𝓞 F) (𝓞 K) s ∈ 𝔞) :
    ∃ x : SimpleTraceFormula.GF F n, Cond b γ S x ∧ LatticeColonIdeal b x = 𝔞 := by
  obtain ⟨g, gI, hg⟩ := exists_mat b 𝔞 h0
  set J := (𝔞 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ with hJ
  have hA0 : (𝔞 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    rwa [Ne, FractionalIdeal.coeIdeal_eq_zero]
  have hJS : ∀ y ∈ J, ∀ v ∈ S, ∀ j, ‖toV v (coords b y j)‖ ≤ 1 := fun y hy v hv j => by
    obtain ⟨s, hs, hsa⟩ := hS v hv
    have h1 := (FractionalIdeal.mem_inv_iff hA0).1 hy _
      ((FractionalIdeal.mem_coeIdeal _).2 ⟨_, hsa, rfl⟩)
    obtain ⟨r, hr⟩ := (FractionalIdeal.mem_one_iff _).1 h1
    have hr' : (r : K) = (s : F) • y := by
      have e : (r : K) = y * ((algebraMap (𝓞 F) (𝓞 K) s : 𝓞 K) : K) := hr
      rw [e, coe_algebraMap_ringOfIntegers₂, Algebra.smul_def, mul_comm]
    have h2 := congrFun (congrArg (coords b) hr') j
    rw [coords_smul, Pi.smul_apply, smul_eq_mul] at h2
    have h3 : ‖toV v ((s : F) * coords b y j)‖ ≤ 1 := by
      rw [← h2]; exact (isIntegralElement_iff_norm_le_one _).1 (isIntegralElement_coords b r j) v
    rwa [map_mul, norm_mul, norm_unit_of hs, one_mul] at h3
  have hrow : ∀ i, (∑ k, (g⁻¹).val i k • B b k) ∈ J := fun i => by
    rw [hg, coords_comb]
    intro k
    have e : (g⁻¹).val i ᵥ* g.val = Pi.single i 1 := by
      rw [← mul_row, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      funext l; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
    rw [e]
    by_cases hk : k = i
    · subst hk; exact ⟨1, by simp⟩
    · exact ⟨0, by simp [hk]⟩
  have hKS : ∀ v ∈ S, gv v g ∈ IntegralGLSubgroup v (Fin n) := fun v hv => by
    refine gv_mem_integralGL_of_intM (integralMatrix_map_of_isIntegralElement gI) fun i j => ?_
    have := hJS _ (hrow i) v hv j
    rwa [coords_comb] at this
  obtain ⟨x, hx⟩ := Sf.glue (fun v => if v ∈ S then 1 else gv v g) (by
    filter_upwards [Sf.ae (AutomorphicRepresentationsGL.rationalToAdelicGL₄ F _ g).2] with v hv
    split_ifs
    · exact one_mem _
    · exact hv)
  have hxS : ∀ v ∈ S, SimpleTraceFormula.cp v x = 1 := fun v hv => by rw [hx, if_pos hv]
  have hxN : ∀ v, v ∉ S → SimpleTraceFormula.cp v x = gv v g := fun v hv => by rw [hx, if_neg hv]
  have hδ : ∀ v, (gv v g)⁻¹ * SimpleTraceFormula.cp v x ∈ IntegralGLSubgroup v (Fin n) := fun v => by
    by_cases hv : v ∈ S
    · rw [hxS v hv, mul_one]; exact inv_mem (hKS v hv)
    · rw [hxN v hv, inv_mul_cancel]; exact one_mem _
  have hLam : ∀ α, α ∈ Lam b x ↔ α ∈ J := fun α => (mem_Lam_iff b x g hδ α).trans (hg α).symm
  have h1J : (1 : K) ∈ J := by
    refine (FractionalIdeal.mem_inv_iff hA0).2 fun z hz => ?_
    obtain ⟨a, _, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hz
    exact (FractionalIdeal.mem_one_iff _).2 ⟨a, by rw [one_mul]⟩
  have hθ : ∀ y ∈ J, y * (θ : K) ∈ J := fun y hy => by
    have := Submodule.smul_mem (J : Submodule (𝓞 K) K) θ (FractionalIdeal.mem_coe.2 hy)
    rw [Algebra.smul_def, mul_comm] at this
    exact FractionalIdeal.mem_coe.1 this
  have hxc : Cond b γ S x := by
    refine ⟨hxS, fun w hw => ⟨?_, ?_⟩⟩
    · rw [hxN w hw]
      refine SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨?_, by rw [det_conj']; exact (H.good w hw).1⟩
      rw [← localGL_inv, ← localGL_mul, ← localGL_mul, localGL_val_eq_map]
      refine integralMatrix_map_of_isIntegralElement fun i j => ?_
      have h2 := (hg _).1 (hθ _ (hrow i)) j
      rw [coords_mul, coords_comb, ← H.eq] at h2
      have e : (g⁻¹ * γ * g).val i = ((g⁻¹).val i ᵥ* γ.val) ᵥ* g.val := by
        rw [Units.val_mul, Units.val_mul, mul_row, mul_row]
      rw [show (g⁻¹ * γ * g).val i j = _ from congrFun e j]; exact h2
    · rw [hxN w hw, localGL_val_eq_map, ← xv_vecMul_eq_vecMul_map]
      refine norm_localVec_le_one fun j => ?_
      rw [vec_eq]; exact (hg 1).1 h1J j
  have hf := lam_frac H hxc hδ
  refine ⟨x, hxc, ?_⟩
  have hJF : LatticeFractionalIdeal b x hf = J := by
    ext y; rw [mem_latticeFractionalIdeal H hxc hf, hLam]
  apply FractionalIdeal.coeIdeal_injective (K := K)
  show ((LatticeColonIdeal b x : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) = (𝔞 : FractionalIdeal (𝓞 K)⁰ K)
  rw [id_coe H hxc hf, hJF, hJ, inv_inv]

end DedekindConjecture.goods
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open SimpleTraceFormula (IsLocallyConstantCompactSupport₂ BiInv)
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace locs
variable {F : Type} [Field F] [NumberField F] {v : Pl F} {n : ℕ}
def IsCongruentModPower (m : ℕ) (A B : Matrix (Fin n) (Fin n) (Fv F v)) : Prop := ∀ i j, ‖(A - B) i j‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m
theorem q0 (v : Pl F) (m : ℕ) : 0 ≤ (SymplecticTransfer.qv v)⁻¹ ^ m := (pow_pos (SymplecticTransfer.inv_residueCard_pos₂ v) m).le
theorem q1 (v : Pl F) (m : ℕ) : (SymplecticTransfer.qv v)⁻¹ ^ m ≤ 1 := pow_le_one₀ (SymplecticTransfer.inv_residueCard_pos₂ v).le (SymplecticTransfer.inv_residueCard_lt_one₂ v).le
theorem integralMatrix_mul₄ {A B : Matrix (Fin n) (Fin n) (Fv F v)} (hA : SymplecticTransfer.IsIntegralMatrix₃ v A) (hB : SymplecticTransfer.IsIntegralMatrix₃ v B) : SymplecticTransfer.IsIntegralMatrix₃ v (A * B) :=
  fun i j => by simpa using SymplecticTransfer.norm_mul_entry_le_nonarchimedean zero_le_one zero_le_one hA hB i j
theorem integralMatrix_npow {A : Matrix (Fin n) (Fin n) (Fv F v)} (hA : SymplecticTransfer.IsIntegralMatrix₃ v A) (i : ℕ) : SymplecticTransfer.IsIntegralMatrix₃ v (A ^ i) := by
  induction i with
  | zero => simpa using SymplecticTransfer.IsIntegralMatrix₃.one
  | succ i ih => rw [pow_succ]; exact integralMatrix_mul₄ ih hA
theorem IsCongruentModPower.integralMatrix_of_isCongruentModPower {m : ℕ} {A B : Matrix (Fin n) (Fin n) (Fv F v)} (h : IsCongruentModPower m A B) (hB : SymplecticTransfer.IsIntegralMatrix₃ v B) : SymplecticTransfer.IsIntegralMatrix₃ v A := fun i j => by
  rw [show A i j = (A - B) i j + B i j by simp]
  exact SymplecticTransfer.norm_add_le_of_le_local ((h i j).trans (q1 v m)) (hB i j)
theorem IsCongruentModPower.mul {m : ℕ} {A B A' B' : Matrix (Fin n) (Fin n) (Fv F v)} (h : IsCongruentModPower m A B) (h' : IsCongruentModPower m A' B')
    (hA' : SymplecticTransfer.IsIntegralMatrix₃ v A') (hB : SymplecticTransfer.IsIntegralMatrix₃ v B) : IsCongruentModPower m (A * A') (B * B') := fun i j => by
  rw [show A * A' - B * B' = (A - B) * A' + B * (A' - B') by noncomm_ring, Matrix.add_apply]
  exact SymplecticTransfer.norm_add_le_of_le_local (by simpa using SymplecticTransfer.norm_mul_entry_le_nonarchimedean (q0 v m) zero_le_one h hA' i j)
    (by simpa using SymplecticTransfer.norm_mul_entry_le_nonarchimedean zero_le_one (q0 v m) hB h' i j)
theorem IsCongruentModPower.pow {m : ℕ} {A B : Matrix (Fin n) (Fin n) (Fv F v)} (h : IsCongruentModPower m A B) (hB : SymplecticTransfer.IsIntegralMatrix₃ v B) (i : ℕ) :
    IsCongruentModPower m (A ^ i) (B ^ i) := by
  induction i with
  | zero => intro a b; simpa using q0 v m
  | succ i ih => rw [pow_succ, pow_succ]; exact ih.mul h (h.integralMatrix_of_isCongruentModPower hB) (integralMatrix_npow hB i)
theorem norm_vecMul_sub_vecMul_le_of_congruent {m : ℕ} {ζ ξ : Fin n → Fv F v} {A B : Matrix (Fin n) (Fin n) (Fv F v)}
    (h : ∀ i, ‖ζ i - ξ i‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m) (hξ : ∀ i, ‖ξ i‖ ≤ 1) (hAB : IsCongruentModPower m A B) (hA : SymplecticTransfer.IsIntegralMatrix₃ v A) (j) :
    ‖(ζ ᵥ* A - ξ ᵥ* B) j‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m := by
  rw [show ζ ᵥ* A - ξ ᵥ* B = (ζ - ξ) ᵥ* A + ξ ᵥ* (A - B) by simp [Matrix.sub_vecMul, Matrix.vecMul_sub], Pi.add_apply]
  refine SymplecticTransfer.norm_add_le_of_le_local (SymplecticTransfer.norm_sum_le_of_le_local _ _ (q0 v m) fun k _ => ?_) (SymplecticTransfer.norm_sum_le_of_le_local _ _ (q0 v m) fun k _ => ?_)
  · rw [norm_mul]; simpa using mul_le_mul (h k) (hA k j) (norm_nonneg _) (q0 v m)
  · rw [norm_mul]; simpa using mul_le_mul (hξ k) (hAB k j) (norm_nonneg _) zero_le_one
theorem cyc_conj (γ x : GLv (Fin n) v) (ξ : Fin n → Fv F v) :
    cyc (x⁻¹ * γ * x).val (ξ ᵥ* x.val) = cyc γ.val ξ * x.val := by
  ext i j
  have e : (x⁻¹ * γ * x).val ^ i.val = (x⁻¹).val * γ.val ^ i.val * x.val := by
    have : (x⁻¹ * γ * x) ^ i.val = x⁻¹ * γ ^ i.val * x := by simpa using conj_pow (a := x⁻¹) (b := γ) (i := i.val)
    simpa using congrArg Units.val this
  have e2 : x.val * (x⁻¹).val = 1 := x.mul_inv
  simp only [cyc, of_apply, Matrix.mul_apply]
  rw [e, vecMul_vecMul, ← mul_assoc, ← mul_assoc, e2, one_mul, ← vecMul_vecMul]; rfl
theorem exists_bd (A : Matrix (Fin n) (Fin n) (Fv F v)) : ∃ a : ℕ, ∀ i j, ‖A i j‖ ≤ SymplecticTransfer.qv v ^ a := by
  obtain ⟨a, ha⟩ := pow_unbounded_of_one_lt (‖(show Fin n → Fin n → Fv F v from A)‖) (SymplecticTransfer.one_lt_residueCard₇ v)
  exact ⟨a, fun i j => ((norm_le_pi_norm (A i) j).trans (norm_le_pi_norm (show Fin n → Fin n → Fv F v from A) i)).trans ha.le⟩
theorem small {A X Y : Matrix (Fin n) (Fin n) (Fv F v)} {a m : ℕ} (hA : ∀ i j, ‖A i j‖ ≤ SymplecticTransfer.qv v ^ a) (hm : a + 1 ≤ m)
    (h : IsCongruentModPower m X Y) : IsCongruentModPower 1 (A * X) (A * Y) := fun i j => by
  rw [← Matrix.mul_sub]
  refine (SymplecticTransfer.norm_mul_entry_le_nonarchimedean (by positivity [SymplecticTransfer.residueCard_pos₃ v]) (q0 v m) hA h i j).trans ?_
  have h1 : (SymplecticTransfer.qv v)⁻¹ ^ m ≤ (SymplecticTransfer.qv v)⁻¹ ^ (a + 1) := pow_le_pow_of_le_one (SymplecticTransfer.inv_residueCard_pos₂ v).le (SymplecticTransfer.inv_residueCard_lt_one₂ v).le hm
  have h2 : SymplecticTransfer.qv v ^ a * (SymplecticTransfer.qv v)⁻¹ ^ a = 1 := by rw [← mul_pow, mul_inv_cancel₀ (SymplecticTransfer.residueCard_ne_zero₄ v), one_pow]
  calc SymplecticTransfer.qv v ^ a * (SymplecticTransfer.qv v)⁻¹ ^ m ≤ SymplecticTransfer.qv v ^ a * (SymplecticTransfer.qv v)⁻¹ ^ (a + 1) :=
        mul_le_mul_of_nonneg_left h1 (pow_pos (SymplecticTransfer.residueCard_pos₃ v) a).le
    _ = (SymplecticTransfer.qv v)⁻¹ ^ 1 := by rw [pow_succ, ← mul_assoc, h2]; simp
theorem lc_ite {X : Type} [TopologicalSpace X] {p : X → Prop} [DecidablePred p] (h : IsClopen {x | p x}) :
    IsLocallyConstant fun x => if p x then (1 : ℂ) else 0 :=
  (IsLocallyConstant.iff_eventually_eq _).2 fun x => by
    by_cases hx : p x
    · filter_upwards [h.isOpen.mem_nhds hx] with y hy
      rw [if_pos hx, if_pos (show p y from hy)]
    · filter_upwards [h.compl.isOpen.mem_nhds hx] with y hy
      rw [if_neg hx, if_neg (show ¬ p y from hy)]
theorem isClopen_isCongruentModPower {X : Type} [TopologicalSpace X] {f : X → Matrix (Fin n) (Fin n) (Fv F v)} (hf : Continuous f) (B) (m : ℕ) :
    IsClopen {x | IsCongruentModPower m (f x) B} := by
  simp only [IsCongruentModPower, Set.ofPred_forall]
  exact isClopen_iInter_of_finite fun i => isClopen_iInter_of_finite fun j =>
    (SymplecticTransfer.isClopen_ball v _ (pow_pos (SymplecticTransfer.inv_residueCard_pos₂ v) m).ne').preimage ((hf.sub continuous_const).matrix_elem i j)
theorem vec_clopen {X : Type} [TopologicalSpace X] {f : X → Fin n → Fv F v} (hf : Continuous f) (ξ : Fin n → Fv F v) (m : ℕ) :
    IsClopen {x | ∀ i, ‖f x i - ξ i‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m} := by
  simp only [Set.ofPred_forall]
  exact isClopen_iInter_of_finite fun i =>
    (SymplecticTransfer.isClopen_ball v _ (pow_pos (SymplecticTransfer.inv_residueCard_pos₂ v) m).ne').preimage
      (((continuous_apply i).comp hf).sub continuous_const)
theorem matrixCongruenceIndicator_def (γ : GLv (Fin n) v) (m : ℕ) (g : GLv (Fin n) v) : MatrixCongruenceIndicator γ m g = if IsCongruentModPower m g.val γ.val then 1 else 0 :=
  if_congr Iff.rfl rfl rfl
theorem isCongruentModPower_mul_left {m : ℕ} {γ g k : Matrix (Fin n) (Fin n) (Fv F v)} (hγ : SymplecticTransfer.IsIntegralMatrix₃ v γ) (hk : SymplecticTransfer.Cong v m k) (h : IsCongruentModPower m g γ) :
    IsCongruentModPower m (k * g) γ := fun i j => by
  rw [show k * g - γ = k * (g - γ) + (k - 1) * γ by noncomm_ring, Matrix.add_apply]
  exact SymplecticTransfer.norm_add_le_of_le_local (by simpa using SymplecticTransfer.norm_mul_entry_le_nonarchimedean zero_le_one (q0 v m) hk.integralMatrix_of_congruent h i j)
    (by simpa using SymplecticTransfer.norm_mul_entry_le_nonarchimedean (q0 v m) zero_le_one hk hγ i j)
theorem isCongruentModPower_mul_right {m : ℕ} {γ g k : Matrix (Fin n) (Fin n) (Fv F v)} (hγ : SymplecticTransfer.IsIntegralMatrix₃ v γ) (hk : SymplecticTransfer.Cong v m k) (h : IsCongruentModPower m g γ) :
    IsCongruentModPower m (g * k) γ := fun i j => by
  rw [show g * k - γ = (g - γ) * k + γ * (k - 1) by noncomm_ring, Matrix.add_apply]
  exact SymplecticTransfer.norm_add_le_of_le_local (by simpa using SymplecticTransfer.norm_mul_entry_le_nonarchimedean (q0 v m) zero_le_one h hk.integralMatrix_of_congruent i j)
    (by simpa using SymplecticTransfer.norm_mul_entry_le_nonarchimedean zero_le_one (q0 v m) hγ hk i j)
theorem matrixCongruenceIndicator_biInvariant {γ : GLv (Fin n) v} (hγ : SymplecticTransfer.IsIntegralMatrix₃ v γ.val) (m : ℕ) : BiInv (SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m) (MatrixCongruenceIndicator γ m) := by
  intro k hk x
  have hk' := inv_mem hk
  constructor
  · rw [matrixCongruenceIndicator_def, matrixCongruenceIndicator_def]
    refine if_congr ⟨fun h => ?_, fun h => isCongruentModPower_mul_left hγ hk.1 h⟩ rfl rfl
    have := isCongruentModPower_mul_left hγ hk'.1 h
    simpa using this
  · rw [matrixCongruenceIndicator_def, matrixCongruenceIndicator_def]
    refine if_congr ⟨fun h => ?_, fun h => isCongruentModPower_mul_right hγ hk.1 h⟩ rfl rfl
    have := isCongruentModPower_mul_right hγ hk'.1 h
    simpa using this
theorem inv_mul_mem_principalCongruence_of_congruent {γ g : GLv (Fin n) v} {b m : ℕ} (hb : ∀ i j, ‖(γ⁻¹).val i j‖ ≤ SymplecticTransfer.qv v ^ b) (hm : b + 1 ≤ m)
    (h : IsCongruentModPower m g.val γ.val) : γ⁻¹ * g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) 1 := by
  rw [SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos one_pos]
  have := small hb hm h
  rw [show (γ⁻¹).val * γ.val = 1 from γ.inv_mul] at this
  exact this
theorem matrixCongruenceIndicator_locConst_compactSupport {γ : GLv (Fin n) v} {b m : ℕ} (hb : ∀ i j, ‖(γ⁻¹).val i j‖ ≤ SymplecticTransfer.qv v ^ b) (hm : b + 1 ≤ m) : IsLocallyConstantCompactSupport₂ (MatrixCongruenceIndicator γ m) := by
  have e : MatrixCongruenceIndicator γ m = fun g => if IsCongruentModPower m g.val γ.val then 1 else 0 := funext (matrixCongruenceIndicator_def γ m)
  refine ⟨by rw [e]; exact lc_ite (isClopen_isCongruentModPower Units.continuous_val _ m), ?_⟩
  have h2 : T2Space (GLv (Fin n) v) := SymplecticTransfer.gl_closedEmb.isEmbedding.t2Space
  have h3 : R1Space (GLv (Fin n) v) := @T2Space.r1Space _ _ h2
  refine HasCompactSupport.intro ((SymplecticTransfer.principalCongruenceSubgroupGL_compact (v := v) (ι := Fin n) 1).image (continuous_const_mul γ)) fun g hg => ?_
  rw [matrixCongruenceIndicator_def, if_neg]
  exact fun h => hg ⟨_, inv_mul_mem_principalCongruence_of_congruent hb hm h, by simp⟩
theorem matrixCongruenceIndicator_one_ne_zero_iff {m : ℕ} (hm : 0 < m) (g : GLv (Fin n) v) : MatrixCongruenceIndicator 1 m g ≠ 0 ↔ g ∈ SymplecticTransfer.PrincipalCongruenceSubgroupGL v (Fin n) m := by
  rw [SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos hm, matrixCongruenceIndicator_def]
  by_cases h : SymplecticTransfer.Cong v m g.val
  · rw [if_pos (show IsCongruentModPower m g.val (1 : GLv (Fin n) v).val from h)]; simpa using h
  · rw [if_neg (show ¬ IsCongruentModPower m g.val (1 : GLv (Fin n) v).val from h)]; simpa using h
theorem Xv_apply_eq_ite (ξ : Fin n → Fv F v) (m : ℕ) (ζ : Fin n → Fv F v) :
    VectorCongruenceIndicator ξ m ζ = if ∀ i, ‖ζ i - ξ i‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m then 1 else 0 := if_congr Iff.rfl rfl rfl
theorem Xv_mem_SB_of_norm_le_one {ξ : Fin n → Fv F v} (hξ : ‖ξ‖ ≤ 1) (m : ℕ) : VectorCongruenceIndicator ξ m ∈ SymplecticTransfer.SchwartzBruhatSpace n v := by
  have e : VectorCongruenceIndicator ξ m = fun ζ => if ∀ i, ‖ζ i - ξ i‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m then 1 else 0 := funext (Xv_apply_eq_ite ξ m)
  have hc : IsCompact {x : Fin n → Fv F v | ∀ i, ‖x i‖ ≤ 1} := by
    have := isCompact_univ_pi fun _ : Fin n => SymplecticTransfer.isCompact_int v
    convert this using 1; ext x; simp
  show IsLocallyConstant _ ∧ HasCompactSupport _
  have hcl : IsClopen {ζ : Fin n → Fv F v | ∀ i, ‖ζ i - ξ i‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m} := vec_clopen continuous_id ξ m
  refine ⟨by rw [e]; exact lc_ite hcl, HasCompactSupport.intro hc fun ζ hζ => ?_⟩
  rw [Xv_apply_eq_ite, if_neg]
  intro h; apply hζ; intro i
  have := SymplecticTransfer.norm_add_le_of_le_local ((h i).trans (q1 v m)) ((norm_le_pi_norm ξ i).trans hξ)
  simpa using this
def PP (γ : GLv (Fin n) v) (ξ : Fin n → Fv F v) (m : ℕ) (x : GLv (Fin n) v) : Prop :=
  IsCongruentModPower m (x⁻¹ * γ * x).val γ.val ∧ ∀ i, ‖(ξ ᵥ* x.val) i - ξ i‖ ≤ (SymplecticTransfer.qv v)⁻¹ ^ m
theorem mem_integralGL_of_PP {γ : GLv (Fin n) v} {ξ : Fin n → Fv F v} {a m : ℕ} {x : GLv (Fin n) v} (hγ : SymplecticTransfer.IsIntegralMatrix₃ v γ.val)
    (hξ : ∀ i, ‖ξ i‖ ≤ 1) (hdet : (cyc γ.val ξ).det ≠ 0) (ha : ∀ i j, ‖(cyc γ.val ξ)⁻¹ i j‖ ≤ SymplecticTransfer.qv v ^ a)
    (hm : a + 1 ≤ m) (h : PP γ ξ m x) : x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := by
  obtain ⟨h1, h2⟩ := h
  have hg := h1.integralMatrix_of_isCongruentModPower hγ
  have hc : IsCongruentModPower m (cyc (x⁻¹ * γ * x).val (ξ ᵥ* x.val)) (cyc γ.val ξ) := fun i j =>
    norm_vecMul_sub_vecMul_le_of_congruent h2 hξ (h1.pow hγ i.val) (integralMatrix_npow hg _) j
  rw [cyc_conj] at hc
  have := small ha hm hc
  rw [← mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdet), one_mul] at this
  exact SymplecticTransfer.principalCongruenceSubgroupGL_le₄ 1 ((SymplecticTransfer.mem_principalCongruenceSubgroupGL_pos one_pos).2 this)
theorem orbitalIntegrand_congruenceIndicator_eq_indicator {γ : GLv (Fin n) v} {ξ : Fin n → Fv F v} {m : ℕ} (hK : ∀ x, PP γ ξ m x → x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n)) (s : ℂ)
    (x : GLv (Fin n) v) : oI (MatrixCongruenceIndicator γ m) (VectorCongruenceIndicator ξ m) γ ξ s x = {x | PP γ ξ m x}.indicator (fun _ => (1 : ℂ)) x := by
  by_cases h : PP γ ξ m x
  · rw [Set.indicator_of_mem (show x ∈ {x | PP γ ξ m x} from h), oI, matrixCongruenceIndicator_def, Xv_apply_eq_ite, if_pos h.1, if_pos h.2,
      SymplecticTransfer.norm_det_K (hK x h)]
    simp
  · rw [Set.indicator_of_notMem (show x ∉ {x | PP γ ξ m x} from h), oI, matrixCongruenceIndicator_def, Xv_apply_eq_ite]
    by_cases h1 : IsCongruentModPower m (x⁻¹ * γ * x).val γ.val
    · rw [if_neg (fun h2 => h ⟨h1, h2⟩)]; simp
    · rw [if_neg h1]; simp
theorem isClopen_setOf_PP (γ : GLv (Fin n) v) (ξ : Fin n → Fv F v) (m : ℕ) : IsClopen {x : GLv (Fin n) v | PP γ ξ m x} := by
  have c1 : Continuous fun x : GLv (Fin n) v => (x⁻¹ * γ * x).val :=
    Units.continuous_val.comp ((continuous_inv.mul continuous_const).mul continuous_id)
  have c2 : Continuous fun x : GLv (Fin n) v => ξ ᵥ* x.val := continuous_const.matrix_vecMul Units.continuous_val
  exact (isClopen_isCongruentModPower c1 _ m).inter (vec_clopen c2 ξ m)
theorem localCongruenceCondition_one (γ : GLv (Fin n) v) (ξ : Fin n → Fv F v) (m : ℕ) : PP γ ξ m 1 :=
  ⟨fun i j => by simpa using q0 v m, fun i => by simpa using q0 v m⟩
theorem localOtherBadPlaces_proof : LocalOtherBadPlaces := by
  intro F _ _ v n γ ξ hγ hξ hdet
  have hξ' : ∀ i, ‖ξ i‖ ≤ 1 := fun i => (norm_le_pi_norm ξ i).trans hξ
  obtain ⟨a, ha⟩ := locs.exists_bd (cyc γ.val ξ)⁻¹
  obtain ⟨b, hb⟩ := locs.exists_bd (γ⁻¹).val
  refine ⟨a + b + 1, fun m hm => ⟨locs.matrixCongruenceIndicator_locConst_compactSupport hb (by omega), locs.matrixCongruenceIndicator_biInvariant hγ m, locs.matrixCongruenceIndicator_one_ne_zero_iff (by omega), locs.Xv_mem_SB_of_norm_le_one hξ m, ?_⟩⟩
  intro _ _ μ _
  have hK : ∀ x, locs.PP γ ξ m x → x ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) := fun x h =>
    locs.mem_integralGL_of_PP hγ hξ' hdet ha (by omega) h
  have hU := locs.isClopen_setOf_PP γ ξ m
  have h0 : μ {x | locs.PP γ ξ m x} ≠ 0 := (hU.isOpen.measure_pos μ ⟨1, locs.localCongruenceCondition_one γ ξ m⟩).ne'
  have h1 : μ {x | locs.PP γ ξ m x} ≠ ⊤ :=
    ((measure_mono fun x hx => hK x hx).trans_lt SymplecticTransfer.integralGLSubgroup_compact.measure_lt_top).ne
  refine ⟨μ.real {x | locs.PP γ ξ m x}, ENNReal.toReal_pos h0 h1, fun s => ?_⟩
  have e : oI (MatrixCongruenceIndicator γ m) (VectorCongruenceIndicator ξ m) γ ξ s = {x | locs.PP γ ξ m x}.indicator fun _ => (1 : ℂ) := funext (locs.orbitalIntegrand_congruenceIndicator_eq_indicator hK s)
  rw [e]
  refine ⟨(integrable_indicator_iff hU.isOpen.measurableSet).2 (integrableOn_const h1), ?_⟩
  rw [integral_indicator_const _ hU.isOpen.measurableSet]; simp
end locs
end DedekindConjecture
end
end
section
open NumberField Matrix Polynomial IntermediateField
open scoped Classical nonZeroDivisors
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace DedekindConjecture
namespace deg1
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] {n : ℕ}
def B (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) : Module.Basis (Fin n) F K :=
  haveI := IsIntegralClosure.isLocalization (𝓞 F) F K (𝓞 K)
  b.localizationLocalization F (𝓞 F)⁰ K
def coords (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) (α : K) : Fin n → F := fun j => (B b).repr α j
variable (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K))
theorem B_apply (i : Fin n) : B b i = ((b i : 𝓞 K) : K) := by
  have := IsIntegralClosure.isLocalization (𝓞 F) F K (𝓞 K)
  exact b.localizationLocalization_apply F (𝓞 F)⁰ K i
theorem coords_int (a : 𝓞 K) (j : Fin n) : coords b (a : K) j = ((b.repr a j : 𝓞 F) : F) := by
  have := IsIntegralClosure.isLocalization (𝓞 F) F K (𝓞 K)
  exact b.localizationLocalization_repr_algebraMap F (𝓞 F)⁰ K a j
theorem vec_eq : vec b = coords b 1 := by
  ext j; rw [vec, show (1 : K) = ((1 : 𝓞 K) : K) by simp, coords_int]
theorem coords_add (α β : K) : coords b (α + β) = coords b α + coords b β := by
  ext j; simp [coords]
theorem coords_smul (a : F) (α : K) : coords b (a • α) = a • coords b α := by
  ext j; simp [coords]
theorem coords_sum (α : K) : α = ∑ i, coords b α i • B b i := ((B b).sum_repr α).symm
theorem coords_inj {α β : K} (h : coords b α = coords b β) : α = β := by
  rw [coords_sum b α, coords_sum b β, h]
theorem coords_B (i : Fin n) : coords b (B b i) = Pi.single i 1 := by
  ext j; simp [coords, Module.Basis.repr_self, Finsupp.single_apply, Pi.single_apply, eq_comm]
theorem coords_B_mul (i : Fin n) (β : 𝓞 K) : coords b (B b i * β) = mat b β i := by
  ext j
  rw [B_apply, show ((b i : 𝓞 K) : K) * (β : K) = ((β * b i : 𝓞 K) : K) by push_cast; ring, coords_int]
  rfl
theorem coords_mul (α : K) (β : 𝓞 K) : coords b (α * β) = coords b α ᵥ* mat b β := by
  conv_lhs => rw [coords_sum b α]
  rw [Finset.sum_mul]
  have : ∀ (s : Finset (Fin n)), coords b (∑ i ∈ s, coords b α i • B b i * β) =
      ∑ i ∈ s, coords b α i • mat b β i := by
    intro s
    induction s using Finset.induction_on with
    | empty => ext j; simp [coords]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, coords_add, ih, smul_mul_assoc, coords_smul,
        coords_B_mul]
  rw [this]
  ext j
  simp [vecMul, dotProduct, Finset.sum_apply, mul_comm]
theorem coords_pow (θ : 𝓞 K) (i : ℕ) : coords b ((θ : K) ^ i) = vec b ᵥ* mat b θ ^ i := by
  induction i with
  | zero => simp [vec_eq]
  | succ i ih => rw [pow_succ, coords_mul, ih, pow_succ, Matrix.vecMul_vecMul]
theorem coords_aeval (θ : 𝓞 K) (q : F[X]) : coords b (aeval (θ : K) q) = vec b ᵥ* aeval (mat b θ) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, coords_add, hp, hq, Matrix.vecMul_add]
  | monomial k a =>
    rw [aeval_monomial, aeval_monomial, ← Algebra.smul_def, ← Algebra.smul_def, coords_smul, coords_pow,
      Matrix.vecMul_smul]
theorem charpoly_eq (θ : 𝓞 K) (hd : (minpoly F (θ : K)).natDegree = n) :
    (mat b θ).charpoly = minpoly F (θ : K) := by
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have hi : IsIntegral F (θ : K) := .of_finite _ _
  have h0 : aeval (θ : K) (mat b θ).charpoly = 0 := by
    apply coords_inj b
    rw [coords_aeval, Matrix.aeval_self_charpoly]
    ext j; simp [coords]
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (Matrix.charpoly_monic _)
    (minpoly.dvd F _ h0) ?_
  rw [Matrix.charpoly_natDegree_eq_dim, hd]; simp
theorem cyc_ne (θ : 𝓞 K) (hd : (minpoly F (θ : K)).natDegree = n) : (cyc (mat b θ) (vec b)).det ≠ 0 := by
  have hl : LinearIndependent F (fun i : Fin n => (θ : K) ^ (i : ℕ)) := by
    subst hd
    exact linearIndependent_pow _
  have h2 := hl.map' (B b).equivFun.toLinearMap (LinearEquiv.ker _)
  have h3 : (cyc (mat b θ) (vec b)).row = (B b).equivFun.toLinearMap ∘ fun i : Fin n => (θ : K) ^ (i : ℕ) := by
    ext i j
    have := congrFun (coords_pow b θ i) j
    simp only [coords] at this
    simpa [cyc, Matrix.row] using this.symm
  rw [← h3, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det] at h2
  exact h2.ne_zero
theorem det_ne (θ : 𝓞 K) (h0 : θ ≠ 0) : (mat b θ).det ≠ 0 := by
  intro h
  obtain ⟨w, hw, e⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h
  have h1 : coords b ((B b).equivFun.symm w) = w := by
    ext j
    simp only [coords]
    exact congrFun ((B b).equivFun.apply_symm_apply w) j
  have h2 := coords_mul b ((B b).equivFun.symm w) θ
  rw [h1, e] at h2
  have h3 : (B b).equivFun.symm w * (θ : K) = 0 := by
    apply coords_inj b
    rw [h2]; ext j; simp [coords]
  have h4 : (θ : K) ≠ 0 := by exact_mod_cast h0
  have h5 := (mul_eq_zero.1 h3).resolve_right h4
  apply hw
  rw [← h1, h5]; ext j; simp [coords]
theorem exists_gamma (θ : 𝓞 K) (h0 : θ ≠ 0) (hd : (minpoly F (θ : K)).natDegree = n) :
    ∃ γ : GL (Fin n) F, γ.val = mat b θ ∧ γ.val.charpoly = minpoly F (θ : K) ∧ Irreducible γ.val.charpoly ∧
      (cyc γ.val (vec b)).det ≠ 0 := by
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have hi : IsIntegral F (θ : K) := .of_finite _ _
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (mat b θ) (det_ne b θ h0), rfl, ?_, ?_, ?_⟩
  · exact charpoly_eq b θ hd
  · have : (mat b θ).charpoly = _ := charpoly_eq b θ hd
    change Irreducible (mat b θ).charpoly
    rw [this]; exact minpoly.irreducible hi
  · exact cyc_ne b θ hd
theorem finrank_eq (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) : Module.finrank F K = n := by
  rw [Module.finrank_eq_card_basis (B b)]; simp
theorem natDegree_gen (b : Module.Basis (Fin n) (𝓞 F) (𝓞 K)) {x : K} (hx : F⟮x⟯ = ⊤) : (minpoly F x).natDegree = n := by
  have : FiniteDimensional F K := FiniteDimensional.right ℚ F K
  have hi : IsIntegral F x := .of_finite _ _
  rw [← adjoin.finrank hi, hx, finrank_top', finrank_eq b]
end deg1
end DedekindConjecture
end
end
