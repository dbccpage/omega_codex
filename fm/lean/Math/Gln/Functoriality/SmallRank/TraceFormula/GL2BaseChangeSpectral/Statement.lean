import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChange.Statement
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.LocalStatements
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.GaugeCalculus
import Gln.Functoriality.SmallRank.Analysis.ExponentialPolynomials.MellinStrips
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsSec IsLocalFactorData pW Adm)
open DedekindConjecture (tf RightConvolution₄ n2 IsHaarFundamentalDomainSetting Pure)
open SimpleTraceFormula (SmI IsLocallyConstantCompactSupport₂)
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def WW (b : Bool) (k : G K n → G K n → ℂ) (z y : G K n) : ℂ := PartialWhittakerCoefficient (χb K b) 1 (fun x => PartialWhittakerCoefficient (χb K b) 1 (fun y' => k x (iT y')) y) z
def wt (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) (z y : G K n) : ℂ :=
  (C.χ₁ (adelicDet z) * √(ad z) * (C.χ₂ (adelicDet y) * √(ad y)) : ℂ) * κ (-Real.log (ad z * ad y))
def FourVectorIntegrand (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) (φ₁ φ₁' φ₂ φ₂' : G K n → ℂ) (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ) (z y : G K n) : ℂ :=
  wt C κ z y * (PartialWhittakerCoefficient (χb K true) 1 φ₁ z * φ₁' z * Φ₁ (lr z)) * (PartialWhittakerCoefficient (χb K true) 1 φ₂ y * φ₂' y * Φ₂ (lr y))
def Lam (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K n)) (D : Set (G K n)) (κ : ℝ → ℂ) (φ₁ φ₁' φ₂ φ₂' : G K n → ℂ) (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ) : ℂ :=
  ∫ z in D, ∫ y in D, FourVectorIntegrand C κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂ z y ∂μ ∂μ
def TwoKernelTerm (C : UnitaryIdeleCharacterPair K) (κ : ℝ → ℂ) (k₁ k₂ : G K n → G K n → ℂ) (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ) (z y : G K n) : ℂ :=
  wt C κ z y * WW true k₁ z y * k₂ z (iT y) * Φ₁ (lr z) * Φ₂ (lr y)
def st (ψ : G K n → ℂ) : G K n → ℂ := ti (star ψ)
def IsKernelExpansion {ι : Type} (k : G K n → G K n → ℂ) (φ ψ : ι → G K n → ℂ) : Prop := Countable ι ∧
  (∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ ∀ i, IsSmoothBoundedCuspidal (φ i) ∧ IsSmoothBoundedCuspidal (ψ i) ∧ Fix U (φ i) ∧ Fix U (ψ i)) ∧
  (∀ m, ∃ a b : ι → ℝ, (∀ i, RightDerivativesBounded₂ m (a i) (φ i) ∧ RightDerivativesBounded₂ m (b i) (ψ i)) ∧ (Summable fun i => a i ^ 2) ∧ Summable fun i => b i ^ 2) ∧
  ∀ x y, HasSum (fun i => φ i x * conj (ψ i y)) (k x y)
def IsKernelOn (μ : Measure (G K n)) (D : Set (G K n)) (π : Cusp K (Fin n)) (h : G K n → ℂ) (k : G K n → G K n → ℂ) : Prop :=
  ∀ x, star (k x) ∈ π.1 ∧ ∀ φ ∈ π.1, ∫ y in D, k x y * φ y ∂μ = RightConvolution₄ μ h φ x
def Kf (h : G K n → ℂ) (x y : G K n) : ℂ := ∑' γ : GL (Fin n) K, ∫ r : ℝ, h (scA (aI r) * (x⁻¹ * rationalToAdelicGL₄ K _ γ * y))
def hI (ν : Measure (ArchimedeanGL₃ K n)) (υ α β : ArchimedeanGL₃ K n → ℂ) : ArchimedeanGL₃ K n → ℂ := SimpleTraceFormula.cv ν (SimpleTraceFormula.cv ν υ α) (SimpleTraceFormula.adj (SimpleTraceFormula.cv ν υ β))
def Gd (w : ArchimedeanGL₃ K n → ℂ) : Prop := ∀ ε > (0 : ℝ), ∀ N, ∃ C : ℝ, ∀ g, ‖w g‖ ≤ C * ∏ v : CP K, ArchimedeanWhittakerTheory.GodementSections.gg ε N (g.2 v)
def IsPureWithGoodArchFactor (b : Bool) (π : Cusp K (Fin n)) (φ : G K n → ℂ) : Prop := ∃ w W, Pure b π φ w W ∧ Gd w
def IsSharpGaugeLimit (b : Bool) (π : Cusp K (Fin n)) (φ : G K n → ℂ) : Prop := IsSmoothBoundedCuspidal φ ∧ ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ Fix U φ ∧
  ∀ m, ∀ ε > (0 : ℝ), ∃ φ' ∈ Submodule.span ℂ {ψ | IsPureWithGoodArchFactor b π ψ}, IsSmoothBoundedCuspidal φ' ∧ Fix U φ' ∧ RightDerivativesBounded₂ m ε (φ - φ')
def IsSmoothedVector (μ : Measure (G K n)) (π : Cusp K (Fin n)) (φ : G K n → ℂ) : Prop := ∃ υ u φ₀, SmI υ ∧ IsLocallyConstantCompactSupport₂ u ∧ φ₀ ∈ π.1 ∧ φ = RightConvolution₄ μ (tf υ u) φ₀
def Kap (κ : ℝ → ℂ) : Prop := ContDiff ℝ ∞ κ ∧ HasCompactSupport κ
def TOi (C : UnitaryIdeleCharacterPair K) (F : Y (G K n) (AdelicRowVector K (Fin n)) → ℂ) (z y : G K n) : ℂ :=
  (C.χ₁ (adelicDet z) * √(ad z) * (C.χ₂ (adelicDet y) * √(ad y)) : ℂ) * ∑' b : GL (Fin n) K,
    NN fun a g => F (z⁻¹ * LocalHarmonicAnalysis.FlathNumberField.tG g * iT y, z⁻¹ * rationalToAdelicGL₄ K _ b * iT y, lr z, lr y)
structure HomogeneousDecomposition (T : Top K n) where
  m : Pl K → ℕ
  p : ∀ v, Fin (m v) → Fin 2 → GLv (Fin n) v → ℂ
  q : ∀ v, Fin (m v) → Fin 2 → (Fin n → Fv K v) → ℂ
  r : Pl K → Fin 2 → ℝ
  lc : ∀ v a i, IsLocallyConstantCompactSupport₂ (p v a i) ∧ q v a i ∈ SymplecticTransfer.SchwartzBruhatSpace n v
  eq : ∀ v ∈ T.S', ∀ x, T.F v x = ∑ a, p v a 0 x.1 * p v a 1 x.2.1 * q v a 0 x.2.2.1 * q v a 1 x.2.2.2
  hom : ∀ v a i g, 0 < r v i ∧ (p v a i g ≠ 0 → ‖g.val.det‖ = r v i)
  e₂ : ∀ a, ∀ j ∈ T.t₂.J, ∀ g, p T.v₂ a 0 (g * j) = conj (T.t₂.χ j) * p T.v₂ a 0 g
  e₃ : ∀ a, ∀ j ∈ T.t₃.J, ∀ g, p T.v₃ a 1 (g * j) = conj (T.t₃.χ j) * p T.v₃ a 1 g
variable {T : Top K n}
abbrev HomogeneousDecomposition.I (d : HomogeneousDecomposition T) := ∀ v : T.S', Fin (d.m v.1)
def HomogeneousDecomposition.A (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) (g : GF K n) : ℂ :=
  (∏ v : T.S', d.p v.1 (a v) i (cp v.1 g)) * if ∀ v ∉ T.S', cp v g ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n) then 1 else 0
def HomogeneousDecomposition.LocalVectorFunction (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) (v : Pl K) : (Fin n → Fv K v) → ℂ :=
  if h : v ∈ T.S' then d.q v (a ⟨v, h⟩) i else SymplecticTransfer.integralVectorIndicator n v
def HomogeneousDecomposition.HomogeneousVectorTensor (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) : AdelicRowVector K (Fin n) → ℂ := RankinSelbergTheory.pureTensor₃ (T.P i) (RankinSelbergTheory.EqualRankIntegral.PhF (d.LocalVectorFunction a i))
def HomogeneousDecomposition.h (d : HomogeneousDecomposition T) (a : d.I) (i : Fin 2) : G K n → ℂ :=
  tf (if i = 0 then hI T.ν (T.h 4) (T.h 0) (T.h 1) else hI T.ν (T.h 5) (T.h 2) (T.h 3)) (d.A a i)
def HomogeneousDecomposition.κ (d : HomogeneousDecomposition T) (x : ℝ) : ℂ := T.κ 0 (x - Real.log (∏ v ∈ T.S', d.r v 0)) * T.κ 1 (x - Real.log (∏ v ∈ T.S', d.r v 1))
def swapKernel₂ (k : G K n → G K n → ℂ) (x y : G K n) : ℂ := k y x
end defs
def AllK (P : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), Prop) : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), 0 < n → P K n
def HomogeneousReduction : Prop := AllK fun K _ _ n => ∀ T : Top K n, ∃ (m : ℕ) (T' : Fin m → Top K n), (∀ b, Nonempty (HomogeneousDecomposition (T' b)) ∧ (T' b).S' = T.S' ∧
    (T' b).v₂ = T.v₂ ∧ (T' b).v₃ = T.v₃ ∧ ∀ (C : UnitaryIdeleCharacterPair K), ∀ v ∈ T.S', (Mono C (T.F v) → Mono C ((T' b).F v)) ∧
      (Mono C (Fdv (T.F v)) → Mono C (Fdv ((T' b).F v)))) ∧
  ∀ (C : UnitaryIdeleCharacterPair K) z y, TOi C T.f z y = ∑ b, TOi C (T' b).f z y ∧ TOi C (DualTestFunction T.f) z y = ∑ b, TOi C (DualTestFunction (T' b).f) z y
def SumThroughKernels : Prop := AllK fun K _ _ n => ∀ (T : Top K n) (d : HomogeneousDecomposition T), Kap d.κ ∧ (∀ a i, AdmΦ (d.LocalVectorFunction a i) ∧ IsLocallyConstantCompactSupport₂ (d.A a i) ∧ RapidDecayWithFourier (d.HomogeneousVectorTensor a i)) ∧
  ∀ (C : UnitaryIdeleCharacterPair K) z y, TOi C T.f z y = ∑ a, TwoKernelTerm C d.κ (Kf (d.h a 0)) (Kf (d.h a 1)) (d.HomogeneousVectorTensor a 0) (d.HomogeneousVectorTensor a 1) z y ∧
    TOi C (DualTestFunction T.f) z y = ∑ a, TwoKernelTerm C (fun x => d.κ (-x)) (swapKernel₂ (Kf (d.h a 0))) (swapKernel₂ (Kf (d.h a 1))) (FT (d.HomogeneousVectorTensor a 1)) (FT (d.HomogeneousVectorTensor a 0)) z y
def KernelSpectralExpansionStatement : Prop := AllK fun K _ _ n => ∀ (c : ℝ) (μ : Measure (G K n)) D (ν : Measure (ArchimedeanGL₃ K n)) (υ α β : ArchimedeanGL₃ K n → ℂ) (A : GF K n → ℂ)
  (v : Pl K) (t : SimpleTraceFormula.SimpleSupercuspidalType v n), IsHaarFundamentalDomainSetting c μ D → ν.IsHaarMeasure → SmI υ → SmI α → SmI β → IsLocallyConstantCompactSupport₂ A →
  (∀ j ∈ t.J, ∀ g, A (g * (finitePlaceEmbeddingGL v j).2) = conj (t.χ j) * A g) → ∃ (ι : Type) (π : ι → Cusp K (Fin n)) (φ ψ : ι → G K n → ℂ),
    IsKernelExpansion (fun x y => (c : ℂ)⁻¹ * Kf (tf (hI ν υ α β) A) x y) φ ψ ∧
    (∀ i, Cen (π i).1 0 ∧ (π i).Unitary ∧ IsSmoothedVector μ (π i) (φ i) ∧ IsSmoothedVector μ (π i) (ψ i) ∧ AutomorphicRepresentationsGL.SCusp ((π i).loc v)) ∧
    ∀ σ, Cen σ.1 0 → IsKernelOn μ D σ (tf (hI ν υ α β) A) fun x y => ∑' i : {i // π i = σ}, φ i.1 x * conj (ψ i.1 y)
def WhittakerL1Bound : Prop := AllK fun K _ _ n => ∃ σ : ℝ, ∀ (μ : Measure (G K n)) D (U : Subgroup (GF K n)) (Φ : AdelicRowVector K (Fin n) → ℂ), μ.IsHaarMeasure →
  IsRationalFundamentalDomain 0 μ D → IsOpen (U : Set (GF K n)) → Rap Φ → ∀ σ' ≥ σ, ∃ (m : ℕ) (C : ℝ), ∀ b (φ : G K n → ℂ) B, IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ m B φ →
    IntegrableOn (fun z => ‖PartialWhittakerCoefficient (χb K b) 1 φ z‖ * ‖Φ (lr z)‖ * ad z ^ σ') D μ ∧
    ∫ z in D, ‖PartialWhittakerCoefficient (χb K b) 1 φ z‖ * ‖Φ (lr z)‖ * ad z ^ σ' ∂μ ≤ C * B
def TermwiseIntegration : Prop := AllK fun K _ _ n => ∀ (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K n)) D κ (k₁ k₂ : G K n → G K n → ℂ) (ι₁ ι₂ : Type)
  (φ₁ ψ₁ : ι₁ → G K n → ℂ) (φ₂ ψ₂ : ι₂ → G K n → ℂ) Φ₁ Φ₂, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D → Kap κ → IsKernelExpansion k₁ φ₁ ψ₁ → IsKernelExpansion k₂ φ₂ ψ₂ → Rap Φ₁ → Rap Φ₂ →
  Integrable (fun p : G K n × G K n => TwoKernelTerm C κ k₁ k₂ Φ₁ Φ₂ p.1 p.2) ((μ.restrict D).prod (μ.restrict D)) ∧
  HasSum (fun p : ι₁ × ι₂ => Lam C μ D κ (φ₁ p.1) (φ₂ p.2) (st (ψ₁ p.1)) (st (ψ₂ p.2)) Φ₁ Φ₂)
    (∫ z in D, ∫ y in D, TwoKernelTerm C κ k₁ k₂ Φ₁ Φ₂ z y ∂μ ∂μ)
def TmI {K : Type} [Field K] [NumberField K] {n : ℕ} (π : Cusp K (Fin n)) : Prop :=
  ∃ e u l z, RankinSelbergTheory.Ind π e u l z ∧ ∀ w i, (z w i).re = 0
def SharpGaugeDensity : Prop := AllK fun K _ _ n => IsTotallyComplex K → ∀ (μ : Measure (G K n)) (π : Cusp K (Fin n)) (b : Bool) φ, μ.IsHaarMeasure →
  Cen π.1 0 → π.Unitary → TmI π → IsSmoothedVector μ π φ → IsSharpGaugeLimit b π φ ∧ IsSharpGaugeLimit b π (st φ)
def FourVectorIdentity {K : Type} [Field K] [NumberField K] {n : ℕ} (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K n)) (D : Set (G K n)) (κ : ℝ → ℂ)
    (φ₁ φ₁' φ₂ φ₂' : G K n → ℂ) (Φ₁ Φ₂ : AdelicRowVector K (Fin n) → ℂ) : Prop :=
  Lam C μ D κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂ = Lam C.dual μ D (fun x => κ (-x)) (ti φ₂) (ti φ₂') (ti φ₁) (ti φ₁') (FT Φ₂) (FT Φ₁)
def SpectralPassageToLimit : Prop := AllK fun K _ _ n => ∀ (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K n)) D κ (σ τ : Cusp K (Fin n)) Φ₁ Φ₂, μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D →
  Kap κ → RapidDecayWithFourier Φ₁ → RapidDecayWithFourier Φ₂ → (∀ φ₁ φ₁' φ₂ φ₂', IsPureWithGoodArchFactor true σ φ₁ → IsPureWithGoodArchFactor false τ φ₁' → IsPureWithGoodArchFactor true σ φ₂ → IsPureWithGoodArchFactor false τ φ₂' →
    FourVectorIdentity C μ D κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂) → ∀ φ₁ φ₁' φ₂ φ₂', IsSharpGaugeLimit true σ φ₁ → IsSharpGaugeLimit false τ φ₁' → IsSharpGaugeLimit true σ φ₂ → IsSharpGaugeLimit false τ φ₂' →
    FourVectorIdentity C μ D κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂
end CyclicBaseChange.E.S
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC SC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv Rp)
open AdelicSymplecticBasics (Fv Pl)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain ad adI lr iT PartialWhittakerCoefficient χb IsSmoothBoundedCuspidal RightDerivativesBounded₂ Fix ti FT RapidDecayWithFourier Rap AdmΦ IsSec IsLocalFactorData pW Adm)
open DedekindConjecture (tf RightConvolution₄ n2 IsHaarFundamentalDomainSetting Pure zI IsUnipotentEquivariant₂)
open UnitaryConverseTheorem.Cp (dualWhittaker₃)
open BaseChangeAndInduction (MeromorphicEq rankinSelbergGammaFactor gC)
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def Zad (χ : IdeleGroup₃ K →* ℂˣ) (μ : Measure (G K n)) (D : Set (G K n)) (W W' : G K n → ℂ) (Φ : AdelicRowVector K (Fin n) → ℂ) (s : ℂ) : ℂ :=
  ∫ x in D, W x * W' x * Φ (lr x) * (χ (adelicDet x) * (ad x : ℂ) ^ s) ∂μ
def kh (κ : ℝ → ℂ) (s : ℂ) : ℂ := ∫ x : ℝ, κ x * Complex.exp (s * x)
def TwistedArchimedeanZetaIntegral (ν : Measure (ArchimedeanGL₃ K n)) (w w' : ArchimedeanGL₃ K n → ℂ) (P : ArchimedeanRowVector K (Fin n) → ℂ) (l : CP K → ℤ) (t : CP K → ℝ) (s : ℂ) : ℂ :=
  ∫ h, zI w w' P s h * ∏ v, chC (l v) (t v * Complex.I) (h.2 v).val.det ∂ν
def archimedeanDualFunction (w : ArchimedeanGL₃ K n → ℂ) (h : ArchimedeanGL₃ K n) : ℂ := w (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn n K) * iT ((h, 1) : G K n)).1
def IsCh (χ : IdeleGroup₃ K →* ℂˣ) (l : CP K → ℤ) (t : CP K → ℝ) (z : Pl K → ℂ) : Prop := Continuous χ ∧
  (∀ x : CP K → ℂˣ, (χ ((1, x), 1) : ℂ) = ∏ w, chC (l w) (t w * Complex.I) (x w)) ∧
  ∀ v, (z v).re = 0 ∧ ∀ x : (Fv K v)ˣ, (χ (localIdeleEmbedding₂ v x) : ℂ) = (‖x.val‖ : ℂ) ^ z v
def sg (τ : Cusp K (Fin n)) : ℂ := ∏ᶠ v, centralCharacterNegOne (τ.loc v) ^ (n - 1)
def gI (l l' : CP K → Fin n → ℤ) (z z' : CP K → Fin n → ℂ) (l₀ : CP K → ℤ) (t : CP K → ℝ) (s : ℂ) : ℂ :=
  ∏ w, ∏ a, ∏ b, gC (l w a + l' w b + l₀ w) (z w a + z' w b + t w * Complex.I) s
def HasShiftedEulerProduct (P : Pl K → Polynomial ℂ) (z : Pl K → ℂ) (s a : ℂ) : Prop := HasProd (fun v => ((P v).eval ((SymplecticTransfer.qv v : ℂ) ^ (-(s + z v))))⁻¹) a
def Hol (f : ℂ → ℂ) : Prop := DifferentiableOn ℂ f {s | 0 < s.re} ∧
  ∀ a b : ℝ, 0 < a → ∃ (C : ℝ) (N : ℕ), ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * (1 + |s.im|) ^ N
def IsMonomialGammaProduct {v : Pl K} (ρ ρ' : Rp (GLv (Fin n) v)) (z₁ z₂ : ℂ) : Prop := ∃ (c : ℂ) (j : ℤ), c ≠ 0 ∧
  MeromorphicEq (fun s => rankinSelbergGammaFactor ρ ρ' (psi v) (s + z₁) * rankinSelbergGammaFactor ρ ρ' (psi v) (s + z₂)) fun s => c * (SymplecticTransfer.qv v : ℂ) ^ (-(j * s))
def IsMonomialFarRight (f : ℂ → ℂ) : Prop := ∃ (c : ℂ) (r x : ℝ), 0 < r ∧ ∀ s : ℂ, x < s.re → f s = c * (r : ℂ) ^ s
end defs
def FoldingMellinInversion : Prop := AllK fun K _ _ n => ∃ A₀ : ℝ, ∀ (C : UnitaryIdeleCharacterPair K) (μ : Measure (G K n)) D κ (φ₁ φ₁' φ₂ φ₂' : G K n → ℂ) Φ₁ Φ₂, ∀ A ≥ A₀,
  μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D → Kap κ → IsSmoothBoundedCuspidal φ₁ → IsSmoothBoundedCuspidal φ₁' → IsSmoothBoundedCuspidal φ₂ → IsSmoothBoundedCuspidal φ₂' → Rap Φ₁ → Rap Φ₂ →
  Lam C μ D κ φ₁ φ₁' φ₂ φ₂' Φ₁ Φ₂ = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, kh κ (A + t * Complex.I) *
    (Zad C.χ₁ μ D (PartialWhittakerCoefficient (χb K true) 1 φ₁) (PartialWhittakerCoefficient (χb K false) 1 φ₁') Φ₁ (1 / 2 + (A + t * Complex.I)) *
      Zad C.χ₂ μ D (PartialWhittakerCoefficient (χb K true) 1 φ₂) (PartialWhittakerCoefficient (χb K false) 1 φ₂') Φ₂ (1 / 2 + (A + t * Complex.I)))
def AdditiveCharacterChange : Prop := AllK fun K _ _ n => ∃ e : Kˣ, ∀ (χ : IdeleGroup₃ K →* ℂˣ) (μ : Measure (G K n)) D (φ φ' : G K n → ℂ) Φ s, Continuous χ →
  μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D → IsSmoothBoundedCuspidal φ → IsSmoothBoundedCuspidal φ' → Continuous Φ →
  Zad χ μ D (PartialWhittakerCoefficient (χb K true) 1 (ti φ)) (PartialWhittakerCoefficient (χb K false) 1 (ti φ')) Φ s =
    χ (principalIdele₂ K e) * Zad χ μ D (dualWhittaker₃ (PartialWhittakerCoefficient (χb K true) 1 φ)) (dualWhittaker₃ (PartialWhittakerCoefficient (χb K false) 1 φ')) Φ s
def AdelicEulerProduct : Prop := AllK fun K _ _ n => IsTotallyComplex K → ∀ (μ : Measure (G K n)) D (ν : Measure (ArchimedeanGL₃ K n)), μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ D →
  IsSec ν → ∃ c : ℂ, c ≠ 0 ∧ ∀ (σ τ : Cusp K (Fin n)) φ φ' w w' W W' (P Pd : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) Φv χ l t z, σ.Unitary → τ.Unitary →
    Pure true σ φ w W → Pure false τ φ' w' W' → AdmΦ Φv → ⇑Pd = RankinSelbergTheory.ArchimedeanFourierTransform₂ P → IsCh χ l t z → ∃ x : ℝ, ∀ s : ℂ, x < s.re →
    (∀ a, HasProd (fun v => PsiE (W v) (W' v) (Φv v) (s + z v)) a →
      Zad χ μ D (PartialWhittakerCoefficient (χb K true) 1 φ) (PartialWhittakerCoefficient (χb K false) 1 φ') (RankinSelbergTheory.pureTensor₃ P (RankinSelbergTheory.EqualRankIntegral.PhF Φv)) s = c * TwistedArchimedeanZetaIntegral ν w w' P l t s * a) ∧
    ∀ a, HasProd (fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φv v)) (s + (-z) v)) a →
      Zad χ⁻¹ μ D (dualWhittaker₃ (PartialWhittakerCoefficient (χb K true) 1 φ)) (dualWhittaker₃ (PartialWhittakerCoefficient (χb K false) 1 φ')) (FT (RankinSelbergTheory.pureTensor₃ P (RankinSelbergTheory.EqualRankIntegral.PhF Φv))) s =
        c * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd (-l) (-t) s * a
def FinitePlacesStatement : Prop := AllK fun K _ _ n => ∀ (σ τ : Cusp K (Fin n)) W W' Φv P Pd ε (z : Pl K → ℂ), σ.Unitary → τ.Unitary → Adm true σ W →
  Adm false τ W' → AdmΦ Φv → IsLocalFactorData σ τ P Pd ε → (∀ v, (z v).re = 0) → ∃ (e e' : ℂ → ℂ) (x : ℝ), Differentiable ℂ e ∧ RankinSelbergTheory.Poly e ∧
    Differentiable ℂ e' ∧ RankinSelbergTheory.Poly e' ∧ (∀ s, e' (1 - s) = sg τ * (∏ᶠ v, ε v (s + z v)) * e s) ∧ ∀ s : ℂ, x < s.re →
    (∀ a, HasShiftedEulerProduct P z s a → HasProd (fun v => PsiE (W v) (W' v) (Φv v) (s + z v)) (e s * a)) ∧
    ∀ a, HasShiftedEulerProduct Pd (-z) s a → HasProd (fun v => PsiE (tilde (W v)) (tilde (W' v)) (hat (psi v) (Φv v)) (s + (-z) v)) (e' s * a)
def ArchimedeanConvergence : Prop := AllK fun K _ _ n => IsTotallyComplex K → (∀ w : ArchimedeanGL₃ K n → ℂ, Gd w → Gd (archimedeanDualFunction w)) ∧
  (∀ P : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ, ∃ Pd : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ, ⇑Pd = RankinSelbergTheory.ArchimedeanFourierTransform₂ P) ∧
  ∀ (ν : Measure (ArchimedeanGL₃ K n)) (w w' : ArchimedeanGL₃ K n → ℂ) (P : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) l, IsSec ν → Continuous w → Continuous w' →
    (∀ u, LocalHarmonicAnalysis.StrongMultiplicityOne₂.IsArchimedeanUnitriangular u → ∀ g, w (u * g) * w' (u * g) = w g * w' g) → Gd w → Gd w' →
    (∀ t, Hol (TwistedArchimedeanZetaIntegral ν w w' P l t)) ∧ ∀ s : ℂ, 0 < s.re → Continuous fun t => TwistedArchimedeanZetaIntegral ν w w' P l t s
def ArchimedeanFunctionalEquation₂ : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (ν : Measure (ArchimedeanGL₃ k n)) (σ τ : Cusp k (Fin n)) φ φ' w w' W W'
  (P Pd : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ) e u l z e' u' l' z' l₀ t, 0 < n → IsSec ν → σ.Unitary → τ.Unitary → Pure true σ φ w W →
  Pure false τ φ' w' W' → φ ≠ 0 → φ' ≠ 0 → Gd w → Gd w' → ⇑Pd = RankinSelbergTheory.ArchimedeanFourierTransform₂ P → RankinSelbergTheory.Ind σ e u l z → RankinSelbergTheory.Ind τ e' u' l' z' →
  (∀ v a, (z v a).re = 0 ∧ (z' v a).re = 0) → ∀ s : ℂ, 0 < s.re → s.re < 1 →
  sg τ * TwistedArchimedeanZetaIntegral ν (archimedeanDualFunction w) (archimedeanDualFunction w') Pd (-l₀) (-t) (1 - s) = gI l l' z z' l₀ t s * TwistedArchimedeanZetaIntegral ν w w' P l₀ t s
def ContourShift : Prop := ∀ (κ : ℝ → ℂ) (E E' : ℂ → ℂ) (A : ℝ), Kap κ → Hol E → Hol E' → (∀ s : ℂ, 0 < s.re → s.re < 1 → E s = E' (1 - s)) → 0 ≤ A →
  ∫ t : ℝ, kh κ (A + t * Complex.I) * E (1 / 2 + (A + t * Complex.I)) =
    ∫ t : ℝ, kh (fun x => κ (-x)) (A + t * Complex.I) * E' (1 / 2 + (A + t * Complex.I))
def LocalMonomialRelation : Prop := AllK fun K _ _ n => ∀ (v : Pl K) (ρ ρ' : Rp (GLv (Fin n) v)) (z₁ z₂ : ℂ) (m : ℕ) (W₁ W₁' W₂ W₂' : Fin m → GLv (Fin n) v → ℂ)
  (P₁ P₂ : Fin m → (Fin n → Fv K v) → ℂ), (∃ P Pd ε, AutomorphicRepresentationsGL.HasPairLAndEpsilonFactors ρ ρ' (psi v) P Pd ε) → ρ'.Good → ¬ IsMonomialGammaProduct ρ ρ' z₁ z₂ →
  (∀ c, W₁ c ∈ Wh ρ (psi v) ∧ W₂ c ∈ Wh ρ (psi v) ∧ W₁' c ∈ Wh ρ' (psi v)⁻¹ ∧ W₂' c ∈ Wh ρ' (psi v)⁻¹ ∧ P₁ c ∈ SymplecticTransfer.SchwartzBruhatSpace n v ∧ P₂ c ∈ SymplecticTransfer.SchwartzBruhatSpace n v) →
  let J := fun s => ∑ c, PsiE (W₁ c) (W₁' c) (P₁ c) (s + z₁) * PsiE (W₂ c) (W₂' c) (P₂ c) (s + z₂)
  let Jd := fun s => ∑ c, PsiE (tilde (W₂ c)) (tilde (W₂' c)) (hat (psi v) (P₂ c)) (s - z₂) *
    PsiE (tilde (W₁ c)) (tilde (W₁' c)) (hat (psi v) (P₁ c)) (s - z₁)
  IsMonomialFarRight J → IsMonomialFarRight Jd → ∃ x : ℝ, ∀ s : ℂ, x < s.re → J s = 0 ∧ Jd s = 0
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section
variable {k : Fld} [NumberField k] {n : ℕ}
def Tm (π : Cusp k (Fin n)) (hn : 0 < n) : Prop := π.Unitary ∧ Cen π.1 0 ∧ TmI π ∧ ∀ v, TensorProductLocalParameters.TpF (cf π hn) v
def HasCharacterExponents (D : Dat k) (z : Fin 2 → AutomorphicTensorProduct.Pl k → ℂ) : Prop := IsCh D.C.χ₁ (D.l 0) (D.t 0) (z 0) ∧ IsCh D.C.χ₂ (D.l 1) (D.t 1) (z 1)
def Ok (D : Dat k) (z : Fin 2 → AutomorphicTensorProduct.Pl k → ℂ) (u : AutomorphicTensorProduct.Pl k) (σ τ : Cusp k (Fin n)) : Prop :=
  ∀ v ∈ insert u D.Sig, IsMonomialGammaProduct (σ.loc v) (τ.loc v) (z 0 v) (z 1 v)
end
def ExponentsAndTemperedness : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => (∀ D : Dat k, ∃ z, HasCharacterExponents D z) ∧ ∀ (n : ℕ) (hn : 0 < n) (π : Cusp k (Fin n)) v, π.Unitary → Cen π.1 0 →
  AutomorphicRepresentationsGL.SCusp (π.loc v) → Tm π hn
def TripleProductLFunction₂ : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (D : Dat k) z u (n : ℕ) (hn : 0 < n) (σ τ : Cusp k (Fin n)) P Pd ε e₁ u₁ l y e₂ u₂ l' y', HasCharacterExponents D z →
  u ∉ D.Sig → Tm σ hn → Tm τ hn → Ok D z u σ τ → IsLocalFactorData σ τ P Pd ε → RankinSelbergTheory.Ind σ e₁ u₁ l y → RankinSelbergTheory.Ind τ e₂ u₂ l' y' →
  (∀ v a, (y v a).re = 0 ∧ (y' v a).re = 0) → ∃ (f g : ℂ → ℂ) (x : ℝ), Hol f ∧ Hol g ∧
    (∀ s : ℂ, x < s.re → ∃ a₁ a₂ b₁ b₂, HasShiftedEulerProduct P (z 0) s a₁ ∧ HasShiftedEulerProduct P (z 1) s a₂ ∧ HasShiftedEulerProduct Pd (-z 0) s b₁ ∧ HasShiftedEulerProduct Pd (-z 1) s b₂ ∧
      f s = a₁ * a₂ ∧ g s = b₁ * b₂) ∧ ∀ s : ℂ, 0 < s.re → s.re < 1 →
    f s = gI l l' y y' (D.l 0) (D.t 0) s * gI l l' y y' (D.l 1) (D.t 1) s * ((∏ᶠ v, ε v (s + z 0 v)) * ∏ᶠ v, ε v (s + z 1 v)) * g (1 - s)
def GoodPairsStatement : Prop := TensorProductLocalParameters.ForallBaseFields fun k _ _ => ∀ (D : Dat k) z u (n : ℕ) (hn : 0 < n) (σ τ : Cusp k (Fin n)) (μ : Measure (G k n)) E κ
  (P₁ P₂ : SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ) Φ₁ Φ₂, HasCharacterExponents D z → u ∉ D.Sig → Tm σ hn → Tm τ hn → Ok D z u σ τ → μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ E → Kap κ →
  AdmΦ Φ₁ → AdmΦ Φ₂ → ∀ φ₁ φ₁' φ₂ φ₂', IsPureWithGoodArchFactor true σ φ₁ → IsPureWithGoodArchFactor false τ φ₁' → IsPureWithGoodArchFactor true σ φ₂ → IsPureWithGoodArchFactor false τ φ₂' →
  FourVectorIdentity D.C μ E κ φ₁ φ₁' φ₂ φ₂' (RankinSelbergTheory.pureTensor₃ P₁ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₁)) (RankinSelbergTheory.pureTensor₃ P₂ (RankinSelbergTheory.EqualRankIntegral.PhF Φ₂))
def OtherPairsVanish : Prop := AllK fun K _ _ n => ∀ (C : UnitaryIdeleCharacterPair K) (T : Top K n) (d : HomogeneousDecomposition T) (c : ℝ) (μ : Measure (G K n)) D₀ D (σ τ : Cusp K (Fin n))
  (v : AdelicSymplecticBasics.Pl K) (z₁ z₂ : ℂ) (k₁ k₂ : d.I → G K n → G K n → ℂ), IsHaarFundamentalDomainSetting c μ D₀ → IsRationalFundamentalDomain 0 μ D → σ.Unitary → τ.Unitary → Cen σ.1 0 → Cen τ.1 0 →
  v ∈ T.S' → v ≠ T.v₂ → v ≠ T.v₃ → (∀ x : (Fv K v)ˣ, (C.χ₁ (localIdeleEmbedding₂ v x) : ℂ) = (‖x.val‖ : ℂ) ^ z₁ ∧ (C.χ₂ (localIdeleEmbedding₂ v x) : ℂ) = (‖x.val‖ : ℂ) ^ z₂) →
  Mono C (T.F v) → Mono C.dual (Fdv (T.F v)) → ¬ IsMonomialGammaProduct (σ.loc v) (τ.loc v) z₁ z₂ →
  (∀ a, IsKernelOn μ D₀ σ (d.h a 0) (k₁ a) ∧ IsKernelOn μ D₀ τ (d.h a 1) (k₂ a)) →
  (∫ z in D, ∫ y in D, ∑ a, TwoKernelTerm C d.κ (k₁ a) (k₂ a) (d.HomogeneousVectorTensor a 0) (d.HomogeneousVectorTensor a 1) z y ∂μ ∂μ) = 0 ∧
  (∫ z in D, ∫ y in D, ∑ a, TwoKernelTerm C.dual (fun x => d.κ (-x)) (swapKernel₂ (k₁ a)) (swapKernel₂ (k₂ a)) (FT (d.HomogeneousVectorTensor a 1)) (FT (d.HomogeneousVectorTensor a 0)) z y ∂μ ∂μ) = 0
end CyclicBaseChange.E.S
end
end
section
open MeasureTheory Filter Topology Complex
open scoped ContDiff FourierTransform
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S
namespace UnipotentFoldingMellin
theorem kap_cont {κ : ℝ → ℂ} (h : Kap κ) : Continuous κ := h.1.continuous
theorem kap_deriv {κ : ℝ → ℂ} (h : Kap κ) : Kap (deriv κ) :=
  ⟨(contDiff_infty_iff_deriv.1 h.1).2, h.2.deriv⟩
theorem kap_neg {κ : ℝ → ℂ} (h : Kap κ) : Kap fun x => κ (-x) :=
  ⟨h.1.comp contDiff_neg, h.2.comp_homeomorph (Homeomorph.neg ℝ)⟩
theorem kap_int {κ : ℝ → ℂ} (h : Kap κ) {f : ℝ → ℂ} (hf : Continuous f) : Integrable fun x => κ x * f x :=
  ((kap_cont h).mul hf).integrable_of_hasCompactSupport h.2.mul_right
theorem kh_deriv_eq_neg_mul {κ : ℝ → ℂ} (h : Kap κ) (s : ℂ) : kh (deriv κ) s = -s * kh κ s := by
  have hc : Continuous fun x : ℝ => cexp (s * x) := by fun_prop
  have d : ∀ x : ℝ, HasDerivAt (fun x : ℝ => κ x * cexp (s * x))
      (deriv κ x * cexp (s * x) + s * (κ x * cexp (s * x))) x := fun x => by
    have h1 : HasDerivAt κ (deriv κ x) x := (h.1.differentiable (by simp) x).hasDerivAt
    have h2 : HasDerivAt (fun x : ℝ => s * (x : ℂ)) s x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul s
    exact (h1.mul h2.cexp).congr_deriv (by ring)
  have i1 := kap_int (kap_deriv h) hc
  have i2 := kap_int h hc
  have z := integral_eq_zero_of_hasDerivAt_of_integrable d (i1.add (i2.const_mul s)) i2
  rw [integral_add i1 (i2.const_mul s), integral_const_mul] at z
  simp only [kh]
  linear_combination z
theorem norm_kh_bounded_on_strip {κ : ℝ → ℂ} (h : Kap κ) (M : ℝ) : ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ M → ‖kh κ s‖ ≤ C := by
  have hc : Continuous fun x : ℝ => (Real.exp (M * |x|) : ℂ) := by fun_prop
  refine ⟨∫ x, ‖κ x * (Real.exp (M * |x|) : ℂ)‖, fun s hs => ?_⟩
  refine norm_integral_le_of_norm_le (kap_int h hc).norm (.of_forall fun x => ?_)
  rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  have : (s * (x : ℂ)).re = s.re * x := by simp
  rw [this]
  calc s.re * x ≤ |s.re * x| := le_abs_self _
    _ = |s.re| * |x| := abs_mul _ _
    _ ≤ M * |x| := by gcongr
theorem one_add_norm_pow_mul_norm_kh_le (k : ℕ) (M : ℝ) : ∀ {κ : ℝ → ℂ}, Kap κ → ∃ C : ℝ, ∀ s : ℂ, |s.re| ≤ M → (1 + ‖s‖) ^ k * ‖kh κ s‖ ≤ C := by
  induction k with
  | zero => intro κ h; simpa using norm_kh_bounded_on_strip h M
  | succ k ih =>
    intro κ h
    obtain ⟨C₁, h₁⟩ := ih h
    obtain ⟨C₂, h₂⟩ := ih (kap_deriv h)
    refine ⟨C₁ + C₂, fun s hs => ?_⟩
    have e := h₂ s hs
    rw [kh_deriv_eq_neg_mul h, norm_mul, norm_neg] at e
    have := h₁ s hs
    calc _ = (1 + ‖s‖) ^ k * ‖kh κ s‖ + (1 + ‖s‖) ^ k * (‖s‖ * ‖kh κ s‖) := by ring
      _ ≤ _ := add_le_add this e
theorem kh_rapid_decay_on_strip {κ : ℝ → ℂ} (h : Kap κ) (k : ℕ) (a b : ℝ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ s : ℂ, a ≤ s.re → s.re ≤ b →
    ‖kh κ s‖ * (1 + |s.im|) ^ k ≤ C := by
  obtain ⟨C, hC⟩ := one_add_norm_pow_mul_norm_kh_le k (max |a| |b|) h
  refine ⟨|C|, abs_nonneg _, fun s h1 h2 => ?_⟩
  have m : |s.re| ≤ max |a| |b| := abs_le_max_abs_abs h1 h2
  have := hC s m
  have l : 1 + |s.im| ≤ 1 + ‖s‖ := by have := Complex.abs_im_le_norm s; linarith
  calc _ = (1 + |s.im|) ^ k * ‖kh κ s‖ := mul_comm _ _
    _ ≤ (1 + ‖s‖) ^ k * ‖kh κ s‖ := by gcongr
    _ ≤ C := this
    _ ≤ |C| := le_abs_self _
theorem differentiable_kh {κ : ℝ → ℂ} (h : Kap κ) : Differentiable ℂ (kh κ) := by
  intro s₀
  set M := |s₀.re| + 1 with hM
  have hc : Continuous fun x : ℝ => ((|x| * Real.exp (M * |x|) : ℝ) : ℂ) := by fun_prop
  have r := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (𝕜 := ℂ)
    (F := fun (z : ℂ) (x : ℝ) => κ x * cexp (z * x)) (F' := fun (z : ℂ) (x : ℝ) => κ x * (x * cexp (z * x)))
    (x₀ := s₀) (s := Metric.ball s₀ 1) (bound := fun x => ‖κ x * ((|x| * Real.exp (M * |x|) : ℝ) : ℂ)‖)
    (Metric.ball_mem_nhds _ one_pos)
    (.of_forall fun z => ((kap_cont h).mul (by fun_prop)).aestronglyMeasurable)
    (kap_int h (by fun_prop))
    (((kap_cont h).mul (by fun_prop)).aestronglyMeasurable)
    (.of_forall fun x z hz => ?_) (kap_int h hc).norm
    (.of_forall fun x z _ => ?_)
  · exact r.2.differentiableAt
  · rw [norm_mul, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_mul, abs_abs, abs_of_pos (Real.exp_pos (M * |x|))]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (abs_nonneg _)) (norm_nonneg _)
    have e : (z * (x : ℂ)).re = z.re * x := by simp
    rw [e]
    have d : |z.re - s₀.re| ≤ 1 := by
      have : ‖z - s₀‖ < 1 := by simpa [dist_eq_norm] using hz
      have := Complex.abs_re_le_norm (z - s₀)
      simp only [sub_re] at this
      linarith
    have : |z.re| ≤ M := by
      have := abs_sub_abs_le_abs_sub z.re s₀.re
      rw [hM]; linarith
    calc z.re * x ≤ |z.re * x| := le_abs_self _
      _ = |z.re| * |x| := abs_mul _ _
      _ ≤ M * |x| := by gcongr
  · have h2 : HasDerivAt (fun z : ℂ => z * (x : ℂ)) (x : ℂ) z := by simpa using (hasDerivAt_id z).mul_const (x : ℂ)
    exact ((h2.cexp).const_mul (κ x)).congr_deriv (by ring)
theorem kh_comp_neg (κ : ℝ → ℂ) (s : ℂ) : kh (fun x => κ (-x)) s = kh κ (-s) := by
  simp only [kh]
  rw [← integral_neg_eq_self]
  simp
theorem exists_strip_bound {κ : ℝ → ℂ} (h : Kap κ) (a b : ℝ) : ∃ K, CellEstimates.ExpPolynomialsAndLatticeHeights.Strip (kh κ) a b K := by
  obtain ⟨C, -, hC⟩ := kh_rapid_decay_on_strip h 2 a b
  exact ⟨C, (differentiable_kh h).continuous.continuousOn, (differentiable_kh h).differentiableOn, hC⟩
theorem line_int {κ : ℝ → ℂ} (h : Kap κ) (A : ℝ) : Integrable fun t : ℝ => kh κ (A + t * I) := by
  obtain ⟨K, hK⟩ := exists_strip_bound h A A
  exact hK.line_int le_rfl le_rfl
theorem kh_inversion_formula {κ : ℝ → ℂ} (h : Kap κ) (A x : ℝ) :
    κ x = (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, kh κ (A + t * I) * cexp (-((A : ℂ) + t * I) * x) := by
  set f : ℝ → ℂ := fun y => κ y * cexp (A * y) with hf
  have hc : Continuous f := (kap_cont h).mul (by fun_prop)
  have hi : Integrable f := kap_int h (by fun_prop)
  have e : ∀ w : ℝ, 𝓕 f w = kh κ (A + ((-(2 * Real.pi) * w : ℝ) : ℂ) * I) := fun w => by
    rw [Real.fourier_real_eq_integral_exp_smul]
    simp only [kh, hf, smul_eq_mul]
    congr 1; ext v
    rw [add_mul, Complex.exp_add]
    push_cast
    rw [show -2 * (Real.pi : ℂ) * v * w * I = -(2 * Real.pi) * w * I * v by ring]
    ring
  have hF : Integrable (𝓕 f) := by
    have := (line_int h A).comp_mul_left' (R := -(2 * Real.pi)) (by simp [Real.pi_ne_zero])
    exact this.congr (.of_forall fun w => (e w).symm)
  have key := congrFun (hc.fourierInv_fourier_eq hi hF) x
  rw [Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul] at key
  set Hh : ℝ → ℂ := fun t => kh κ (A + t * I) * cexp (-(t * I) * x) with hH
  have k2 : ∫ v : ℝ, cexp (((-2 * Real.pi * v * -x : ℝ) : ℂ) * I) • 𝓕 f v = ∫ v : ℝ, Hh (-(2 * Real.pi) * v) := by
    congr 1; ext v
    rw [e, smul_eq_mul, mul_comm]
    simp only [hH]
    congr 2
    push_cast
    ring
  rw [k2, Measure.integral_comp_mul_left Hh] at key
  have p0 : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [abs_inv, abs_neg, abs_of_pos p0] at key
  have k3 : ∫ t : ℝ, kh κ (A + t * I) * cexp (-((A : ℂ) + t * I) * x) = cexp (-(A * x)) * ∫ t, Hh t := by
    rw [← integral_const_mul]
    congr 1; ext t
    simp only [hH]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2
    ring
  have k4 : cexp (A * x) * cexp (-(A * x)) = 1 := by rw [← Complex.exp_add]; simp
  rw [k3]
  have key' : (2 * Real.pi : ℂ)⁻¹ * ∫ t, Hh t = κ x * cexp (A * x) := by
    have k5 : ((2 * Real.pi)⁻¹ : ℝ) • ∫ y, Hh y = κ x * cexp (A * x) := key
    rw [← k5, Complex.real_smul]
    push_cast
    ring
  calc κ x = κ x * cexp (A * x) * cexp (-(A * x)) := by rw [mul_assoc, k4, mul_one]
    _ = _ := by rw [← key']; ring
theorem strip_E {κ : ℝ → ℂ} {E : ℂ → ℂ} (h : Kap κ) (hE : Hol E) {A : ℝ} (hA : 0 ≤ A) :
    ∃ K, CellEstimates.ExpPolynomialsAndLatticeHeights.Strip (fun s => kh κ s * E (1 / 2 + s)) 0 A K := by
  obtain ⟨C, N, hC⟩ := hE.2 (1 / 2) (1 / 2 + A) (by norm_num)
  obtain ⟨K, K0, hK⟩ := kh_rapid_decay_on_strip h (N + 2) 0 A
  have hd : ∀ s : ℂ, 0 ≤ s.re → 0 < (1 / 2 + s).re := fun s hs => by
    simp only [add_re]; norm_num; linarith
  have dE : DifferentiableOn ℂ (fun s => E (1 / 2 + s)) {s | 0 ≤ s.re ∧ s.re ≤ A} :=
    hE.1.comp (by fun_prop) fun s hs => hd s hs.1
  have dG : DifferentiableOn ℂ (fun s => kh κ s * E (1 / 2 + s)) {s | 0 ≤ s.re ∧ s.re ≤ A} :=
    (differentiable_kh h).differentiableOn.mul dE
  refine ⟨|C| * K, dG.continuousOn, dG.mono fun s hs => ⟨hs.1.le, hs.2.le⟩, fun s h1 h2 => ?_⟩
  have b1 := hC (1 / 2 + s) (by simp only [add_re]; norm_num; linarith) (by simp only [add_re]; norm_num; linarith)
  have im : (1 / 2 + s).im = s.im := by simp
  rw [im] at b1
  have b2 := hK s h1 h2
  have p : (0 : ℝ) < 1 + |s.im| := by positivity
  calc _ = ‖E (1 / 2 + s)‖ * (‖kh κ s‖ * (1 + |s.im|) ^ 2) := by rw [norm_mul]; ring
    _ ≤ (|C| * (1 + |s.im|) ^ N) * (‖kh κ s‖ * (1 + |s.im|) ^ 2) := by
        gcongr
        exact b1.trans (by gcongr; exact le_abs_self C)
    _ = |C| * (‖kh κ s‖ * (1 + |s.im|) ^ (N + 2)) := by ring
    _ ≤ _ := by gcongr
end UnipotentFoldingMellin
open UnipotentFoldingMellin in
theorem UnipotentFoldingMellin.shiftA : ContourShift := by
  intro κ E E' A h hE hE' fe hA
  obtain ⟨K, hK⟩ := strip_E h hE hA
  obtain ⟨K', hK'⟩ := strip_E (kap_neg h) hE' hA
  have s1 := hK.shift hA
  have s2 := hK'.shift hA
  rw [← s1, ← s2, ← integral_neg_eq_self]
  congr 1; ext t
  rw [kh_comp_neg]
  have e := fe (1 / 2 + ((0 : ℝ) + ((-t : ℝ) : ℂ) * I)) (by simp) (by simp <;> norm_num)
  rw [show (1 : ℂ) - (1 / 2 + (((0 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I)) = 1 / 2 + (((0 : ℝ) : ℂ) + (t : ℂ) * I) by push_cast; ring] at e
  rw [e, show -(((0 : ℝ) : ℂ) + (t : ℂ) * I) = ((0 : ℝ) : ℂ) + ((-t : ℝ) : ℂ) * I by push_cast; ring]
end CyclicBaseChange.E.S
end
end
section
open MeasureTheory Filter Topology Complex
open scoped ContDiff
set_option linter.unusedVariables false
noncomputable section
namespace CyclicBaseChange.E.S
namespace UnipotentFoldingMellin
theorem ofReal_cpow_eq_exp_mul_log {x : ℝ} (hx : 0 < x) (w : ℂ) : (x : ℂ) ^ w = cexp (w * Real.log x) := by
  rw [Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hx.ne'), Complex.ofReal_log hx.le, mul_comm]
theorem sq_eq {x : ℝ} (hx : 0 < x) : ((√x : ℝ) : ℂ) = cexp ((1 / 2) * Real.log x) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx, Complex.ofReal_exp]
  congr 1
  push_cast
  ring
variable {X : Type} [MeasurableSpace X] {ν : Measure X} [SFinite ν]
theorem mellin_integral_fubini {κ : ℝ → ℂ} (h : Kap κ) (A : ℝ) {d : X → ℝ} (hd : Measurable d) (d0 : ∀ x, 0 < d x) {a b : X → ℂ}
    (ha : Integrable (fun x => a x * cexp ((1 / 2 + (A : ℂ)) * Real.log (d x))) ν)
    (hb : Integrable (fun x => b x * cexp ((1 / 2 + (A : ℂ)) * Real.log (d x))) ν) :
    ∫ z, ∫ y, (a z * (√(d z) : ℝ)) * (b y * (√(d y) : ℝ)) * κ (-Real.log (d z * d y)) ∂ν ∂ν =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ, kh κ (A + t * I) *
        ((∫ z, a z * (d z : ℂ) ^ (1 / 2 + ((A : ℂ) + t * I)) ∂ν) * ∫ y, b y * (d y : ℂ) ^ (1 / 2 + ((A : ℂ) + t * I)) ∂ν) := by
  set L : X → ℝ := fun x => Real.log (d x) with hL
  have Lm : Measurable L := hd.log
  set u : X → ℂ := fun x => a x * cexp ((1 / 2 + (A : ℂ)) * L x) with hu
  set v : X → ℂ := fun x => b x * cexp ((1 / 2 + (A : ℂ)) * L x) with hv
  set k : ℝ → ℂ := fun t => kh κ (A + t * I) with hk
  have ki : Integrable k := line_int h A
  let Φ : X × X → ℝ → ℂ := fun p t => u p.1 * v p.2 * k t * cexp ((t * I) * ((L p.1 : ℂ) + L p.2))
  have Φi : Integrable (Function.uncurry Φ) ((ν.prod ν).prod volume) := by
    have i0 := ((ha.mul_prod hb).mul_prod ki)
    have mE : Measurable fun q : (X × X) × ℝ => cexp ((q.2 * I) * ((L q.1.1 : ℂ) + L q.1.2)) := by
      have m1 : Measurable fun q : (X × X) × ℝ => (L q.1.1 : ℂ) := (Complex.measurable_ofReal.comp (Lm.comp (measurable_fst.comp measurable_fst)))
      have m2 : Measurable fun q : (X × X) × ℝ => (L q.1.2 : ℂ) := (Complex.measurable_ofReal.comp (Lm.comp (measurable_snd.comp measurable_fst)))
      have m3 : Measurable fun q : (X × X) × ℝ => (q.2 : ℂ) := Complex.measurable_ofReal.comp measurable_snd
      exact Complex.measurable_exp.comp ((m3.mul_const I).mul (m1.add m2))
    refine (i0.mul_bdd (c := 1) mE.aestronglyMeasurable (.of_forall fun q => ?_)).congr (.of_forall fun q => rfl)
    rw [show ((q.2 : ℂ) * I) * ((L q.1.1 : ℂ) + L q.1.2) = ((q.2 * (L q.1.1 + L q.1.2) : ℝ) : ℂ) * I by push_cast; ring]
    exact (Complex.norm_exp_ofReal_mul_I _).le
  have pt : ∀ z y, (a z * (√(d z) : ℝ)) * (b y * (√(d y) : ℝ)) * κ (-Real.log (d z * d y)) =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t, Φ (z, y) t := fun z y => by
    have e := kh_inversion_formula h A (-Real.log (d z * d y))
    rw [Real.log_mul (d0 z).ne' (d0 y).ne'] at e ⊢
    rw [e, sq_eq (d0 z), sq_eq (d0 y), mul_left_comm, ← integral_const_mul]
    congr 1
    congr 1; ext t
    simp only [Φ, hu, hv, hk, hL]
    have : cexp ((1 / 2 + (A : ℂ)) * Real.log (d z)) * cexp ((1 / 2 + (A : ℂ)) * Real.log (d y)) * cexp ((t * I) * ((Real.log (d z) : ℂ) + Real.log (d y))) =
        cexp ((1 / 2) * Real.log (d z)) * cexp ((1 / 2) * Real.log (d y)) * cexp (-((A : ℂ) + t * I) * ((-(Real.log (d z) + Real.log (d y)) : ℝ) : ℂ)) := by
      simp only [← Complex.exp_add]
      congr 1
      push_cast
      ring
    linear_combination (-(a z * b y * kh κ (A + t * I))) * this
  have row : ∀ z, ∫ y, (a z * (√(d z) : ℝ)) * (b y * (√(d y) : ℝ)) * κ (-Real.log (d z * d y)) ∂ν =
      (2 * Real.pi : ℂ)⁻¹ * ∫ y, (∫ t, Φ (z, y) t) ∂ν := fun z => by
    simp only [pt]
    rw [integral_const_mul]
  simp only [row]
  rw [integral_const_mul]
  congr 1
  have i1 : Integrable (fun p : X × X => ∫ t, Φ p t) (ν.prod ν) := Φi.integral_prod_left
  rw [← integral_prod _ i1, integral_integral_swap Φi]
  congr 1; ext t
  have e : ∀ p : X × X, Φ p t = k t * ((u p.1 * cexp ((t * I) * L p.1)) * (v p.2 * cexp ((t * I) * L p.2))) := fun p => by
    simp only [Φ, mul_add, Complex.exp_add]
    ring
  simp only [e]
  rw [integral_const_mul, integral_prod_mul (μ := ν) (ν := ν) (fun x => u x * cexp ((t * I) * L x)) (fun x => v x * cexp ((t * I) * L x))]
  congr 2
  · congr 1; ext x
    simp only [hu, hL]
    rw [ofReal_cpow_eq_exp_mul_log (d0 x), mul_assoc, ← Complex.exp_add]
    congr 2
    ring
  · congr 1; ext x
    simp only [hv, hL]
    rw [ofReal_cpow_eq_exp_mul_log (d0 x), mul_assoc, ← Complex.exp_add]
    congr 2
    ring
end UnipotentFoldingMellin
end CyclicBaseChange.E.S
end
end
