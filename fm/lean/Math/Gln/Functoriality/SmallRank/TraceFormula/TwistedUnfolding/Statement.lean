import Gln.Functoriality.SmallRank.TraceFormula.TwistedTruncation.Statement
open NumberField Matrix Module MeasureTheory Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace C
variable {E : Type} [Field E] [NumberField E] {N : ℕ}
variable (E) in
def AdelicRelativeParabolic (I I' : Finset ℕ) : Subgroup (AdelicGeneralLinear E N) := AdelicParabolic₃ E I' ⊓ AdelicLevi₂ E I
structure Step (N : ℕ) (I I' : Finset ℕ) (i : ℕ) : Prop where
  sym : IsThetaStableBreakSet N I
  ni : i ∉ I
  i1 : 1 ≤ i
  i2 : 2 * i ≤ N
  eq : I' = I ∪ {i, N - i}
def BiinvariantBall (R : ℝ) (y : AdelicGeneralLinear E N) : Prop :=
  ∃ k₁ ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N, ∃ k₂ ∈ AutomorphicRepresentationsGL.StandardMaximalCompactAdelic E N, lip (k₁ * y * k₂) ≤ R ∧ lip (k₁ * y * k₂)⁻¹ ≤ R
section cm
variable [IsCMField E]
def OnlyParabolicContributes : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → PolygonSymmetryOfKernelSupport → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  (I I' : Finset ℕ) (i : ℕ), Step N I I' i → ∀ (h : AdelicGeneralLinear E N → ℂ) (R : ℝ) (x : AdelicGeneralLinear E N) (δ : GL (Fin N) E) (k : ℤ), 0 ≤ R →
  (∀ z ∈ AdelicLevi₂ E (N := N) I, h z ≠ 0 → lip z ≤ R ∧ lip z⁻¹ ≤ R) → x ∈ AdelicLevi₂ E (N := N) I → δ ∈ RationalLevi E (N := N) I → standardFlagPolygonIndicator h2 I' x = 1 →
  6 * R * N < (adelicDegreeFunction h2 x).gap i → 6 * R * N < (adelicDegreeFunction h2 x).gap (N - i) →
  h ((thJ x)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * x) ≠ 0 → δ ∈ RationalParabolic₃ E (N := N) I'
def ParabolicLeviDecomposition : Prop := ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (I I' : Finset ℕ) (i : ℕ), Step N I I' i →
  (∀ x ∈ AdelicRelativeParabolic E (N := N) I I', ∃ n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I, ∃ m ∈ AdelicLevi₂ E (N := N) I', x = n * m) ∧
  ∀ δ ∈ RationalParabolic₃ E (N := N) I' ⊓ RationalLevi E I, ∃ η ∈ RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I, ∃ μ ∈ RationalLevi E (N := N) I', δ = μ * η
def GapsAgreeUnderUnipotent : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), ∀ (E : Type) [Field E] [NumberField E] (N : ℕ) (I I' : Finset ℕ) (i : ℕ),
  Step N I I' i → ∀ n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I, ∀ m ∈ AdelicLevi₂ E (N := N) I',
  ((standardFlagPolygonIndicator h2 I' (n * m) = 1 ∧ 0 < (adelicDegreeFunction h2 (n * m)).gap i ∧ 0 < (adelicDegreeFunction h2 (n * m)).gap (N - i)) ∨
    (standardFlagPolygonIndicator h2 I' m = 1 ∧ 0 < (adelicDegreeFunction h2 m).gap i ∧ 0 < (adelicDegreeFunction h2 m).gap (N - i))) →
  standardFlagPolygonIndicator h2 I' (n * m) = standardFlagPolygonIndicator h2 I' m ∧ (∀ j, j ≤ N → pol h2 (n * m) j = pol h2 m j) ∧ ∀ j, 1 ≤ j → j < N → (adelicDegreeFunction h2 (n * m)).gap j = (adelicDegreeFunction h2 m).gap j
def GapSeparation : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) (I I' : Finset ℕ) (i : ℕ),
  Step N I I' i → ∃ C : ℝ, ∀ n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I, ∀ m ∈ AdelicLevi₂ E (N := N) I', ∀ (δ : GL (Fin N) E) (k : ℤ) (R T : ℝ), 1 ≤ R →
  δ ∈ RationalLevi E (N := N) I' → BiinvariantBall R ((thJ m)⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * sc2 E k * m) → standardFlagPolygonIndicator h2 I' (n * m) = 1 → C * R ≤ T →
  T ≤ (adelicDegreeFunction h2 (n * m)).gap i + (adelicDegreeFunction h2 (n * m)).gap (N - i) →
  standardFlagPolygonIndicator h2 I' m = 1 ∧ T / 2 - C * R ≤ (adelicDegreeFunction h2 m).gap i ∧ T / 2 - C * R ≤ (adelicDegreeFunction h2 m).gap (N - i)
structure IsMod (I I' : Finset ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] (ν : Measure (AdelicRelativeUnipotent E N I I')) (d : AdelicGeneralLinear E N → ℝ) : Prop where
  pos : ∀ m, 0 < d m
  meas : Measurable d
  mul : ∀ m ∈ AdelicLevi₂ E (N := N) I', ∀ m' ∈ AdelicLevi₂ E (N := N) I', d (m * m') = d m * d m'
  rat : ∀ γ ∈ RationalLeviTwoPowerGroup E (N := N) I', d γ = 1
  cpt : ∀ k ∈ LeviMaximalCompact₃ E (N := N) I', d k = 1
  sc : ∀ (F : AdelicGeneralLinear E N → ℂ), ∀ m ∈ AdelicLevi₂ E (N := N) I', ∫ n : AdelicRelativeUnipotent E N I I', F (m⁻¹ * n.1 * m) ∂ν = d m * ∫ n : AdelicRelativeUnipotent E N I I', F n.1 ∂ν
def UnipotentUnimodularModulus : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
  (I I' : Finset ℕ) (i : ℕ), Step N I I' i → ∀ ν : Measure (AdelicRelativeUnipotent E N I I'), ν.IsHaarMeasure →
  ν.IsMulRightInvariant ∧ ∃ d : AdelicGeneralLinear E N → ℝ, IsMod I I' ν d ∧
    ∃ C : ℝ, ∀ (h2 : DegreeSupermodularNorthcott) (m : AdelicGeneralLinear E N), m ∈ AdelicLevi₂ E (N := N) I' → standardFlagPolygonIndicator h2 I' m = 1 → ∀ S : ℝ, 0 ≤ S → (∀ j, j ≤ N → pol h2 m j ≤ S) →
      d m ≤ Real.exp (C * (S + 1)) ∧ (d m)⁻¹ ≤ Real.exp (C * (S + 1))
def IwasawaIntegrationFormula : Prop := ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ) [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)]
  (I I' : Finset ℕ) (i : ℕ), Step N I I' i →
  ∀ (μ : Measure (AdelicLeviType E N I)) (μ' : Measure (AdelicLeviType E N I')) (ν : Measure (AdelicRelativeUnipotent E N I I')) (αQ : AdelicLeviType E N I → ℝ) (α' : AdelicLeviType E N I' → ℝ)
    (d : AdelicGeneralLinear E N → ℝ), μ.IsHaarMeasure → μ'.IsHaarMeasure → ν.IsHaarMeasure → IsMod I I' ν d →
  FdW ((RationalParabolicLeviTwoPowerGroup E (N := N) I I').subgroupOf (AdelicLevi₂ E I)) αQ → FdW ((RationalLeviTwoPowerGroup E (N := N) I').subgroupOf (AdelicLevi₂ E I')) α' →
  ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ β : AdelicGeneralLinear E N → AdelicGeneralLinear E N, Measurable β → IwP I I' β → ∀ f : AdelicGeneralLinear E N → ℝ≥0∞, Measurable f →
    (∀ n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I, ∀ x ∈ AdelicRelativeParabolic E (N := N) I I', f (n * x) = f x) →
    (∀ γ ∈ RationalLeviTwoPowerGroup E (N := N) I', ∀ x ∈ AdelicRelativeParabolic E (N := N) I I', f (γ * x) = f x) →
    (∀ k ∈ LeviMaximalCompact₃ E (N := N) I', ∀ x ∈ AdelicRelativeParabolic E (N := N) I I', f (x * k) = f x) →
    ∫⁻ m : AdelicLeviType E N I, ENNReal.ofReal (αQ m) * f (β m) ∂μ =
      ENNReal.ofReal C₀ * ∫⁻ m : AdelicLeviType E N I', ENNReal.ofReal (α' m) * ENNReal.ofReal (d m)⁻¹ * f m ∂μ'
def PoissonEstimate₂ : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (I I' : Finset ℕ) (i : ℕ) (J : Subgroup (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))),
  Step N I I' i → IsOpen (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) → IsCompact (J : Set (GL (Fin N) (AutomorphicRepresentationsGL.FiniteAdeles₄ E))) →
  ∀ ν : Measure (AdelicRelativeUnipotent E N I I'), ν.IsHaarMeasure → ∃ (c₁ : ℝ) (κ C T1 : ℝ) (r₀ : ℕ), 0 < c₁ ∧ 0 < κ ∧ ∀ r ≥ r₀, ∃ Cr : ℝ,
  ∀ (R B g S : ℝ) (t : ProductTestFunction₄ E N) (n : AdelicGeneralLinear E N) (m : AdelicGeneralLinear E N) (δ : GL (Fin N) E) (k : ℤ), 1 ≤ R → 1 ≤ B → T1 * R ≤ g →
  LeviLevelData I I' J R r B Set.univ t → n ∈ AdelicUnipotentRadical₂ E (N := N) I' ⊓ AdelicLevi₂ E I → m ∈ AdelicLevi₂ E (N := N) I' → δ ∈ RationalLevi E (N := N) I' →
  standardFlagPolygonIndicator h2 I' m = 1 → g ≤ (adelicDegreeFunction h2 m).gap i → g ≤ (adelicDegreeFunction h2 m).gap (N - i) → (∀ j, j ≤ N → pol h2 m j ≤ S) →
  ‖(∑' η : ↥(RationalUnipotentRadical E (N := N) I' ⊓ RationalLevi E I), t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ (δ * η.1) * sc2 E k * (n * m))) -
    c₁ * ∫ u : AdelicRelativeUnipotent E N I I', t.fn ((thJ (n * m))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ δ * u.1 * sc2 E k * (n * m)) ∂ν‖ ≤
    Cr * Real.exp (C * (S + R)) * B ^ (Fintype.card (AutomorphicRepresentationsGL.CP E) + 1) * Real.exp (-(r : ℝ) * κ * g)
open Classical in
def ExponentialTwistedCount : Prop := DegreeInvariance → ∀ (h2 : DegreeSupermodularNorthcott), DegreeDuality → MahlerCompactness → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (N : ℕ)
  [MeasurableSpace (AdelicGeneralLinear E N)] [BorelSpace (AdelicGeneralLinear E N)] (I' : Finset ℕ) (μ' : Measure (AdelicLeviType E N I')) (α' : AdelicLeviType E N I' → ℝ), IsThetaStableBreakSet N I' →
  μ'.IsHaarMeasure → FdW ((RationalLeviTwoPowerGroup E (N := N) I').subgroupOf (AdelicLevi₂ E I')) α' → ∃ C : ℝ, ∀ R S : ℝ, 1 ≤ R → 1 ≤ S →
  ∫⁻ m : AdelicLeviType E N I', ENNReal.ofReal (α' m) * (if ∀ j, j ≤ N → pol h2 (m : AdelicGeneralLinear E N) j ≤ S then
      ∑' p : ↥(RationalLevi E (N := N) I') × ℤ, (if BiinvariantBall R ((thJ (m : AdelicGeneralLinear E N))⁻¹ * AutomorphicRepresentationsGL.rationalToAdelicGL₄ E _ p.1.1 * sc2 E p.2 * (m : AdelicGeneralLinear E N)) then 1 else 0) else 0) ∂μ'
    ≤ ENNReal.ofReal (Real.exp (C * (R + S)))
end cm
end C
end TwistedTraceFormula
