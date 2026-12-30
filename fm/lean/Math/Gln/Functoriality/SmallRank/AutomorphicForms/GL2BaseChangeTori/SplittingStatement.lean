import Gln.Functoriality.SmallRank.AutomorphicForms.GL2BaseChangeTori.GlobalStatement
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.QuotientIntegrals
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
import Gln.Functoriality.SmallRank.Statements.SimpleTraceFormula.AdelicGeneralLinearGroup
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
structure Spl (A A₁ : Type) [Group A] [TopologicalSpace A] [Group A₁] [TopologicalSpace A₁] where
  p : A →* A₁
  j : A₁ →* A
  cp : Continuous p
  cj : Continuous j
  pj : ∀ a, p (j a) = a
  com : ∀ a y, p y = 1 → Commute (j a) y
def IsNonnegCompactlySupported {A : Type} [TopologicalSpace A] (β : A → ℝ) : Prop := Continuous β ∧ HasCompactSupport β ∧ ∀ x, 0 ≤ β x
section abs
variable {A A₁ : Type} [Group A] [TopologicalSpace A] [Group A₁] [TopologicalSpace A₁]
def Spl.r (s : Spl A A₁) (x : A) : s.p.ker := ⟨(s.j (s.p x))⁻¹ * x, by simp [MonoidHom.mem_ker, s.pj]⟩
def IsSplitProductMeasure [MeasurableSpace A] [MeasurableSpace A₁] (s : Spl A A₁) (μ : Measure A) (μ₁ : Measure A₁) (μ₂ : Measure s.p.ker) : Prop :=
  ∀ f : A → ℂ, ∫ x, f x ∂μ = ∫ z : A₁ × s.p.ker, f (s.j z.1 * z.2.1) ∂μ₁.prod μ₂
end abs
def ForAllGroupSplittings (P : ∀ (A A₁ : Type) [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [Group A₁] [TopologicalSpace A₁]
    [MeasurableSpace A₁] [LG A₁], Spl A A₁ → Prop) : Prop := ∀ (A A₁ : Type) [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A]
    [Group A₁] [TopologicalSpace A₁] [MeasurableSpace A₁] [LG A₁] (s : Spl A A₁), P A A₁ s
def HaarMeasureSplitting₂ : Prop := ForAllGroupSplittings fun A A₁ _ _ _ _ _ _ _ _ s => ∀ (μ : Measure A) (μ₁ : Measure A₁), μ.IsHaarMeasure → μ₁.IsHaarMeasure →
  ∃ μ₂ : Measure s.p.ker, μ₂.IsHaarMeasure ∧ IsSplitProductMeasure s μ μ₁ μ₂
def BruhatFunctionExists : Prop := ∀ (A : Type) [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] (T : Subgroup A) (ν : Measure T) (Q : Set A),
  IsClosed (T : Set A) → (∀ a ∈ T, ∀ b ∈ T, a * b = b * a) → ν.IsHaarMeasure → IsCompact Q →
  ∃ β : A → ℝ, IsNonnegCompactlySupported β ∧ 0 < β 1 ∧ ∀ t₀ ∈ T, ∀ x ∈ Q, ∫ t : T, β (t.1 * (t₀ * x)) ∂ν = 1
def SplittingUnfolding : Prop := ForAllGroupSplittings fun A A₁ _ _ _ _ _ _ _ _ s => ∀ (μ : Measure A) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] (μ₁ : Measure A₁) (μ₂ : Measure s.p.ker) (γ : A)
  (T : Subgroup A) (ν : Measure T) (ν₁ : Measure (SimpleTraceFormula.ElementCentralizer (s.p γ))) (β₁ : A₁ → ℝ) (φ : A → ℂ), μ₁.IsHaarMeasure → μ₂.IsHaarMeasure →
  IsSplitProductMeasure s μ μ₁ μ₂ → (∀ x, x ∈ T ↔ Commute x γ) → (∀ a ∈ T, ∀ b ∈ T, a * b = b * a) → ν.IsHaarMeasure → ν₁.IsHaarMeasure → IsNonnegCompactlySupported β₁ →
  Continuous φ → (∀ t ∈ T, ∀ x, φ (t * x) = φ x) → SimpleTraceFormula.CptMod T.subtype {x | φ x ≠ 0} →
  (∀ a (y : s.p.ker), φ (s.j a * y.1) ≠ 0 → ∫ t, β₁ (t.1 * a) ∂ν₁ = 1) → ∫ x, φ x ∂SimpleTraceFormula.qm T.subtype ν μ = 0 →
  ∃ β₂ : s.p.ker → ℝ, IsNonnegCompactlySupported β₂ ∧ 0 < β₂ 1 ∧ ∫ y, β₂ y * ∫ a, β₁ a * φ (s.j a * y.1) ∂μ₁ ∂μ₂ = 0
def ApproximateIdentityLimit : Prop := ForAllGroupSplittings fun A A₁ _ _ _ _ _ _ _ _ s => ∀ (μ₂ : Measure s.p.ker) (γ : A) (T : Subgroup A) (d : s.p.ker → s.p.ker → ℂ),
  μ₂.IsHaarMeasure → (∀ x, x ∈ T ↔ Commute x γ) → SimpleTraceFormula.IsTwistedConjProperMod T.subtype id γ → Continuous (Function.uncurry d) →
  (∀ t : s.p.ker, t.1 ∈ T → ∀ y B, d (t * y) B = d y B) →
  (∀ V₁ ∈ 𝓝 (s.r γ), ∀ V₂ ∈ 𝓝 (1 : s.p.ker), ∃ A₁ A₂ β : s.p.ker → ℝ, IsNonnegCompactlySupported A₁ ∧ IsNonnegCompactlySupported A₂ ∧ IsNonnegCompactlySupported β ∧ Function.support A₁ ⊆ V₁ ∧
    Function.support A₂ ⊆ V₂ ∧ 0 < A₁ (s.r γ) ∧ 0 < A₂ 1 ∧ 0 < β 1 ∧
    ∫ y, β y * ∫ B, (A₁ (y⁻¹ * s.r γ * y * B) * A₂ B : ℝ) * d y B ∂μ₂ ∂μ₂ = 0) → d 1 1 = 0
section gen
open AdelicSymplecticBasics (Pl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
scoped instance mGv (v : Pl K) : MeasurableSpace (GLv (Fin n) v) := borel _
scoped instance hasCompactOpenSubgroupBasis_local (v : Pl K) : LG (GLv (Fin n) v) := SimpleTraceFormula.Soft.locallyCompactGroup_localGL v
scoped instance lgA : LG (G K n) := SimpleTraceFormula.Soft.locallyCompactGroup_adelicGL
abbrev G1 (n : ℕ) (S : Finset (Pl K)) := ∀ v : S, GLv (Fin n) v.1
example (S : Finset (Pl K)) : LG (G1 n S) := inferInstance
def IsSplittingAt {S : Finset (Pl K)} (s : Spl (G K n) (G1 n S)) : Prop :=
  (∀ x v, s.p x v = cp v.1 x.2) ∧ ∀ a, (s.j a).1 = 1 ∧ ∀ w ∉ S, cp w (s.j a).2 = 1
def γG (γ : SquareMatrix₅ K n) (h : γ.det ≠ 0) : G K n := rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero γ h)
def mu1 (C : UnitaryIdeleCharacterPair K) {S : Finset (Pl K)} (a : G1 n S) : ℂ :=
  ∏ v : S, (C.χ₁ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v))) / C.χ₂ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v))) : ℂ)
def tw (g g' : G K n) (Ψ : AdelicRowColumn K n → ℂ) (p : AdelicRowColumn K n) : ℂ := Ψ (Sum.elim (p ∘ .inl ᵥ* adelicMatrixHom₂ g) (adelicMatrixHom₂ g'⁻¹ *ᵥ p ∘ .inr))
def IsUniformlyRapidFamily {Ω ι : Type} [TopologicalSpace Ω] [Fintype ι] [DecidableEq ι] (Ψ : Ω → AdelicRowVector K ι → ℂ) : Prop :=
  Continuous (Function.uncurry Ψ) ∧ ∀ Q, IsCompact Q → ∃ N, 0 < N ∧ ∀ k, ∃ A, ∀ ω ∈ Q, Bd N k A (Ψ ω)
def pt (S S' : Finset (Pl K)) (P Q : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (B : ∀ v : Pl K, (Fin n → Fv K v) × (Fin n → Fv K v) → ℂ)
    (x y : AdelicRowVector K (Fin n)) : ℂ := P (RankinSelbergTheory.inf x) * Q (RankinSelbergTheory.inf y) * (∏ v ∈ S' \ S, B v (cv v x, cv v y)) *
  if ∀ v ∉ S', ‖cv v x‖ ≤ 1 ∧ ‖cv v y‖ ≤ 1 then 1 else 0
def ph0 (C : UnitaryIdeleCharacterPair K) {S : Finset (Pl K)} (μ₁ : Measure (G1 n S)) (β : G1 n S → ℝ) (γ : SquareMatrix₅ K n) (g : ∀ v : Pl K, X (Fv K v) n → ℂ)
    (p : AdelicRowColumn K n) : ℂ := ∫ a, β a * (mu1 C a * ∏ v : S, g v.1 (act (a v) (mk (gL v.1 γ) (cv v.1 (p ∘ .inl)) (cv v.1 (p ∘ .inr))))) ∂μ₁
def IsBruhatFunctionOnOrbit {S : Finset (Pl K)} (γ₁ : G1 n S) (ν₁ : Measure (SimpleTraceFormula.ElementCentralizer γ₁)) (g : ∀ v : Pl K, X (Fv K v) n → ℂ) (β : G1 n S → ℝ) : Prop :=
  IsNonnegCompactlySupported β ∧ ∀ a : G1 n S, (∀ v : S, ∃ x y, g v.1 (mk ((a v)⁻¹ * γ₁ v * a v).val x y) ≠ 0) → ∫ t, β (t.1 * a) ∂ν₁ = 1
def IsInvertibleSupportedTestFamily (S : Finset (Pl K)) (g : ∀ v : Pl K, X (Fv K v) n → ℂ) : Prop := ∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (g v) ∧ ∀ p, g v p ≠ 0 → (mt p).det ≠ 0
def IsRowColumnTestFunctionAtPlaces (S : Finset (Pl K)) (Ψ : AdelicRowColumn K n → ℂ) : Prop :=
  ∃ f : (∀ v : S, Fin n ⊕ Fin n → Fv K v.1) → ℂ, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ f ∧ ∀ p, Ψ p = f fun v => cv v.1 p
end gen
def SplittingAndTorusExistence : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => (∀ S, ∃ s : Spl (G K n) (G1 n S), IsSplittingAt s) ∧ (∀ S (s : Spl (G K n) (G1 n S)), IsSplittingAt s → ∀ a,
    (∀ χ : IdeleGroup₃ K →* ℂˣ, χ (adelicDet (s.j a)) = ∏ v : S, χ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v)))) ∧ ad (s.j a) = ∏ v : S, ‖(a v).val.det‖) ∧
  ∀ (γ : SquareMatrix₅ K n) (h : γ.det ≠ 0), 0 < n → Irreducible γ.charpoly → (∀ x, x ∈ AdelicCentraliser γ ↔ Commute x (γG γ h)) ∧
    (∀ a ∈ AdelicCentraliser γ, ∀ b ∈ AdelicCentraliser γ, a * b = b * a) ∧ SimpleTraceFormula.IsTwistedConjProperMod (AdelicCentraliser γ).subtype id (γG γ h)
def CentralizerBruhatFunction : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ S (s : Spl (G K n) (G1 n S)) (γ : SquareMatrix₅ K n) (h : γ.det ≠ 0) g (ν₁ : Measure (SimpleTraceFormula.ElementCentralizer (s.p (γG γ h)))),
  IsSplittingAt s → 0 < n → Irreducible γ.charpoly → IsInvertibleSupportedTestFamily S g → ν₁.IsHaarMeasure → ∃ β, IsBruhatFunctionOnOrbit (s.p (γG γ h)) ν₁ g β
def IsolationOfCharpoly : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ S (s : Spl (G K n) (G1 n S)) (γ : SquareMatrix₅ K n) (h : γ.det ≠ 0) (Q : Set (G1 n S)), IsSplittingAt s → 0 < n →
  IsCompact Q → ∃ V ∈ 𝓝 (s.r (γG γ h)), ∀ (δ : GL (Fin n) K) (x : G K n), ∀ a ∈ Q, ∀ y ∈ V, x⁻¹ * rationalToAdelicGL₄ K _ δ * x = s.j a * y.1 →
    δ.val.charpoly = γ.charpoly
def ArchimedeanBumpFunctions : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ (ν : Measure (RankinSelbergTheory.ArchimedeanGL₃ K n)) (g₀ : RankinSelbergTheory.ArchimedeanGL₃ K n), 0 < n → ν.IsHaarMeasure → ∀ V ∈ 𝓝 g₀,
  ∃ (h h' h'' : RankinSelbergTheory.ArchimedeanGL₃ K n → ℂ) (κ : ℝ → ℂ) (a : RankinSelbergTheory.ArchimedeanGL₃ K n → ℝ), SimpleTraceFormula.SmI h ∧ SimpleTraceFormula.SmI h' ∧ SimpleTraceFormula.SmI h'' ∧ ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) κ ∧
    HasCompactSupport κ ∧ IsNonnegCompactlySupported a ∧ Function.support a ⊆ V ∧ 0 < a g₀ ∧ ∀ g, splitCentreAverage₂ ν (SimpleTraceFormula.cv ν h'' h) (SimpleTraceFormula.cv ν h'' h') κ g = a g
def TestDataExistence : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ (S S₀ S₁ : Finset (AdelicSymplecticBasics.Pl K)) (s : Spl (G K n) (G1 n S)) (F : ∀ v : AdelicSymplecticBasics.Pl K, YL v n → ℂ) v₂ v₃
  (t₂ : SimpleTraceFormula.SimpleSupercuspidalType v₂ n) (t₃ : SimpleTraceFormula.SimpleSupercuspidalType v₃ n) P Q B (y₀ : s.p.ker), IsSplittingAt s → 0 < n → S ⊆ S₀ → (∀ v ∈ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (F v)) → v₂ ∈ S → v₃ ∈ S →
  (∀ j ∈ t₂.J, ∀ a b x y, F v₂ (a * j, b, x, y) = conj (t₂.χ j) * F v₂ (a, b, x, y)) →
  (∀ j ∈ t₃.J, ∀ a b x y, F v₃ (a, b * j, x, y) = conj (t₃.χ j) * F v₃ (a, b, x, y)) → (∀ v ∈ S₀ \ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (B v)) →
  ∀ V₁ ∈ 𝓝 y₀, ∀ V₂ ∈ 𝓝 (1 : s.p.ker), ∃ (T : Top K n) (A₁ A₂ : s.p.ker → ℝ), T.v₂ = v₂ ∧ T.v₃ = v₃ ∧ S ⊆ T.S' ∧ S₁ ⊆ T.S' ∧
    (∀ v ∈ S, T.F v = F v) ∧ IsNonnegCompactlySupported A₁ ∧ IsNonnegCompactlySupported A₂ ∧ Function.support A₁ ⊆ V₁ ∧ Function.support A₂ ⊆ V₂ ∧ 0 < A₁ y₀ ∧ 0 < A₂ 1 ∧
    ∀ a b x y, T.f (a, b, x, y) = (∏ v : S, F v.1 (s.p a v, s.p b v, cv v.1 x, cv v.1 y)) *
      ((A₁ (s.r a) * A₂ (s.r b) : ℝ) * pt S S₀ P Q B x y)
def ReductionFactorises : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ (C : UnitaryIdeleCharacterPair K) S (s : Spl (G K n) (G1 n S)) (F : ∀ v : AdelicSymplecticBasics.Pl K, YL v n → ℂ)
  (g : ∀ v : AdelicSymplecticBasics.Pl K, X (Fv K v) n → ℂ) (μ : Measure (G K n)) (μ₁ : Measure (G1 n S)) (μ₂ : Measure s.p.ker), IsSplittingAt s →
  (∀ v ∈ S, IsLocalReduction C (F v) (g v)) → μ₁.IsHaarMeasure → μ₂.IsHaarMeasure → IsSplitProductMeasure s μ μ₁ μ₂ → ∃ c : ℂ, c ≠ 0 ∧
  ∀ (f : Y (G K n) (AdelicRowVector K (Fin n)) → ℂ) (f₂ : s.p.ker → s.p.ker → AdelicRowVector K (Fin n) → AdelicRowVector K (Fin n) → ℂ),
    (∀ a b x y, f (a, b, x, y) = (∏ v : S, F v.1 (s.p a v, s.p b v, cv v.1 x, cv v.1 y)) * f₂ (s.r a) (s.r b) x y) →
    (∀ a b x y y', RankinSelbergTheory.inf y = RankinSelbergTheory.inf y' → (∀ v ∉ S, cv v y = cv v y') → f₂ a b x y = f₂ a b x y') → ∀ a x y,
    Red C μ f a x y = c * (∏ v : S, g v.1 (mk (s.p a v).val (cv v.1 x) (cv v.1 y))) *
      ∫ B : s.p.ker, f₂ (s.r a * B) B x (adelicMatrixHom₂ B.1⁻¹ *ᵥ y) * (C.χ₂ (adelicDet B.1) * √(ad B.1) : ℂ)⁻¹ ∂μ₂
def UniformRapidBounds : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => (∀ (Φ : X (AdeleRingProduct K) n → ℂ) (γ : SquareMatrix₅ K n), Rap Φ → IsUniformlyRapidFamily (slc Φ γ)) ∧
  ∀ Θ : AdelicRowColumn K n → ℂ, Rap Θ → Rap (RowColumnPairFourier 1 Θ) → IsUniformlyRapidFamily (fun z : G K n × G K n => tw z.1 z.2 Θ) ∧
    IsUniformlyRapidFamily fun z : G K n × G K n => RowColumnPairFourier 1 (tw z.1 z.2 Θ)
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
section fr
variable {k L : Fld} [NumberField k] [NumberField L] {n : ℕ} {h : k ≤ L} {θ : L} {γ : SquareMatrix₅ k n}
def VoronoiDifference (F : Fr h θ γ) (C' : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (Ψ : AdelicRowColumn k n → ℂ) : ℂ :=
  ∑' a : Lˣ, VoronoiWhittakerFunction C' m (F.pull Ψ) (principalIdele₂ L a) - ∑' a : Lˣ, VoronoiWhittakerFunction C' m (swappedFourierTransform (F.pull Ψ)) (principalIdele₂ L a)
end fr
def AllF (P : ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L) (n : ℕ) (θ : L) (γ : SquareMatrix₅ k n), Fr h θ γ → UnitaryIdeleCharacterPair k → UnitaryIdeleCharacterPair L → Prop) : Prop :=
  ∀ (k L : Fld) [NumberField k] [NumberField L] (h : k ≤ L) (n : ℕ) (θ : L) (γ : SquareMatrix₅ k n) (F : Fr h θ γ) C C', IsNormPullbackCharacters h C C' → P k L h n θ γ F C C'
def TorusInvarianceOfDifference : Prop := AllF fun k L _ _ h n θ γ F C C' => ∀ (m : Measure (IdeleGroup₃ L)) Ψ, m.IsHaarMeasure → ∀ t ∈ AdelicCentraliser γ,
  C.mu t * VoronoiDifference F C' m (tw t t Ψ) = VoronoiDifference F C' m Ψ
def VoronoiDefectExchange : Prop := AllF fun k L _ _ h n θ γ F C C' => ∀ m : Measure (IdeleGroup₃ L), m.IsHaarMeasure →
  (∀ (r : ℕ) (Ψ : Fin r → AdelicRowColumn k n → ℂ), (∀ i, Rap (Ψ i) ∧ Rap (RowColumnPairFourier 1 (Ψ i))) → VoronoiDifference F C' m (fun p => ∑ i, Ψ i p) = ∑ i, VoronoiDifference F C' m (Ψ i)) ∧
  ∀ (Ω : Type) [TopologicalSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] [LocallyCompactSpace Ω] [SecondCountableTopology Ω] [T2Space Ω]
    (Ψ : Ω → AdelicRowColumn k n → ℂ), IsUniformlyRapidFamily Ψ → IsUniformlyRapidFamily (fun ω => RowColumnPairFourier 1 (Ψ ω)) → Continuous (fun ω => VoronoiDifference F C' m (Ψ ω)) ∧
    ∀ (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] (ρ : Ω → ℂ), Continuous ρ → HasCompactSupport ρ →
      VoronoiDifference F C' m (fun p => ∫ ω, ρ ω * Ψ ω p ∂μ) = ∫ ω, ρ ω * VoronoiDifference F C' m (Ψ ω) ∂μ
def CharpolyLocalisation : Prop := AllF fun k L _ _ h n θ γ F C C' => ∀ (hγ : γ.det ≠ 0) (T : Top k n) (μ : Measure (G k n)) (m : Measure (IdeleGroup₃ L)), 0 < n →
  Irreducible γ.charpoly → μ.IsHaarMeasure → m.IsHaarMeasure → thS T.S' γ.det = 1 →
  (∀ (δ : GL (Fin n) k) (x B : G k n) v w, T.f (x⁻¹ * rationalToAdelicGL₄ k _ δ * x * B, B, v, w) ≠ 0 → δ.val.charpoly = γ.charpoly) →
  SR C μ (Red C μ T.f) = SR C μ (VectorPairFourier (Red C μ T.f)) → ∃ Φ, IsAdelicSchwartzBruhat Φ ∧
    (∀ x p, slc Φ γ x p = Red C μ T.f (x⁻¹ * γG γ hγ * x) (p ∘ .inl ᵥ* adelicMatrixHom₂ x) (adelicMatrixHom₂ x⁻¹ *ᵥ p ∘ .inr)) ∧
    ∫ x, C.mu x * VoronoiDifference F C' m (slc Φ γ x) ∂SimpleTraceFormula.qm (AdelicCentraliser γ).subtype (m.map F.τ) μ = 0
def AveragedFunctionIsLocal : Prop := AllF fun k L _ _ h n θ γ F C C' => ∀ (S : Finset (AutomorphicTensorProduct.Pl k)),
  (∀ (μ₁ : Measure (G1 n S)) β g, μ₁.IsHaarMeasure → IsNonnegCompactlySupported β → IsInvertibleSupportedTestFamily S g → IsRowColumnTestFunctionAtPlaces S (ph0 C μ₁ β γ g)) ∧
  ∀ Ψ, IsRowColumnTestFunctionAtPlaces S Ψ → IsPairTestFunctionAtPlaces (ovS h S) (F.pull Ψ)
def KirillovFunctionFormula : Prop := AllF fun k L _ _ h n θ γ F C C' => ∀ (hγ : γ.det ≠ 0) (S : Finset (AutomorphicTensorProduct.Pl k)) (s : Spl (G k n) (G1 n S))
  (μ₁ : Measure (G1 n S)) (ν₁ : Measure (SimpleTraceFormula.ElementCentralizer (s.p (γG γ hγ)))) β g, IsSplittingAt s → 0 < n → Irreducible γ.charpoly → μ₁.IsHaarMeasure →
  ν₁.IsHaarMeasure → IsInvertibleSupportedTestFamily S g → IsBruhatFunctionOnOrbit (s.p (γG γ hγ)) ν₁ g β →
  ∀ (m : Measure (IdelesSupportedAt (ovS h S))) (μ : ∀ v : AutomorphicTensorProduct.Pl k, Measure (GLv (Fin n) v)), m.IsHaarMeasure → (∀ v, (μ v).IsHaarMeasure) →
    ∃ c ≠ 0, ∀ a : IdeleGroup₃ L, WL C' (ovS h S) m (F.pull (ph0 C μ₁ β γ g)) a =
      c * ∏ v ∈ S, localOrbitalIntegral C (μ v) (g v) (mk (gL v γ) (cv v (F.R.symm (ideleToAdele a))) (cv v (rv F.w₀)))
def PureTensorDecomposition₂ : Prop := AllF fun k L _ _ h n θ γ F C C' => ∀ (S : Finset (AutomorphicTensorProduct.Pl k)) Φ, Away (ovS h S) Φ → PuI Φ →
  ∃ (r : ℕ) (S' : Fin r → Finset (AutomorphicTensorProduct.Pl k)) (P Q : Fin r → SchwartzMap (ArchimedeanRowVector k (Fin n)) ℂ)
    (B : Fin r → ∀ v : AutomorphicTensorProduct.Pl k, (Fin n → Fv k v) × (Fin n → Fv k v) → ℂ), (∀ i, S ⊆ S' i ∧ ∀ v ∈ S' i \ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (B i v)) ∧
    ∀ x y, Φ ![F.R x, F.Cc y] = ∑ i, pt S (S' i) (P i) (Q i) (B i) x y
def LocalProductSchwartzBruhat : Prop := ForAllNumberFieldsAndRanks fun K _ _ n => ∀ (S S' : Finset (AdelicSymplecticBasics.Pl K)) P Q B (Ψ : AdelicRowColumn K n → ℂ), S ⊆ S' → (∀ v ∈ S' \ S, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (B v)) →
  IsRowColumnTestFunctionAtPlaces S Ψ → IsAdelicSchwartzBruhat fun p => Ψ p * pt S S' P Q B (p ∘ .inl) (p ∘ .inr)
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting.SplittingKernelUnfolding
section spl
variable {A A₁ : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [SimpleTraceFormula.LG A]
  [Group A₁] [TopologicalSpace A₁] [MeasurableSpace A₁] [SimpleTraceFormula.LG A₁]
theorem ker_closed (s : Spl A A₁) : IsClosed (s.p.ker : Set A) := by
  have : (s.p.ker : Set A) = s.p ⁻¹' {1} := by ext; simp [MonoidHom.mem_ker]
  rw [this]; exact isClosed_singleton.preimage s.cp
theorem lgk (s : Spl A A₁) : SimpleTraceFormula.LG s.p.ker := SimpleTraceFormula.LG.sub _ (ker_closed s)
theorem splitting_proj_section_mul_ker (s : Spl A A₁) (a : A₁) (y : s.p.ker) : s.p (s.j a * y.1) = a := by
  have := y.2
  rw [MonoidHom.mem_ker] at this
  rw [map_mul, this, s.pj, mul_one]
theorem splitting_retraction_section_mul_ker (s : Spl A A₁) (a : A₁) (y : s.p.ker) : s.r (s.j a * y.1) = y := by
  apply Subtype.ext
  simp only [Spl.r, splitting_proj_section_mul_ker]
  group
theorem jr (s : Spl A A₁) (x : A) : s.j (s.p x) * (s.r x).1 = x := by
  simp [Spl.r]
theorem cr (s : Spl A A₁) : Continuous s.r :=
  Continuous.subtype_mk (((s.cj.comp s.cp).inv).mul continuous_id) _
def SplittingMulEquiv (s : Spl A A₁) : (A₁ × s.p.ker) ≃* A where
  toFun z := s.j z.1 * z.2.1
  invFun x := (s.p x, s.r x)
  left_inv z := by
    apply Prod.ext
    · exact splitting_proj_section_mul_ker s _ _
    · exact splitting_retraction_section_mul_ker s _ _
  right_inv x := jr s x
  map_mul' z w := by
    have h := s.com w.1 z.2.1 z.2.2
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, map_mul]
    calc s.j z.1 * s.j w.1 * (z.2.1 * w.2.1) = s.j z.1 * (s.j w.1 * z.2.1) * w.2.1 := by group
      _ = s.j z.1 * (z.2.1 * s.j w.1) * w.2.1 := by rw [h.eq]
      _ = _ := by group
theorem r_mul (s : Spl A A₁) (x y : A) : s.r (x * y) = s.r x * s.r y :=
  congrArg Prod.snd ((SplittingMulEquiv s).symm.map_mul x y)
theorem r_j_mul (s : Spl A A₁) (a : A₁) (x : A) : s.r (s.j a * x) = s.r x := by
  have : s.r (s.j a) = 1 := by simpa using splitting_retraction_section_mul_ker s a 1
  rw [r_mul, this, one_mul]
theorem r_ker_mul (s : Spl A A₁) (w : s.p.ker) (x : A) : s.r (w.1 * x) = w * s.r x := by
  have : s.r w.1 = w := by simpa using splitting_retraction_section_mul_ker s 1 w
  rw [r_mul, this]
def SplittingContinuousMulEquiv (s : Spl A A₁) : (A₁ × s.p.ker) ≃ₜ* A :=
  { SplittingMulEquiv s with
    continuous_toFun := (s.cj.comp continuous_fst).mul (continuous_subtype_val.comp continuous_snd)
    continuous_invFun := s.cp.prodMk (cr s) }
theorem spl' (s : Spl A A₁) (μ : Measure A) (μ₁ : Measure A₁) [μ.IsHaarMeasure] [μ₁.IsHaarMeasure] :
    ∃ μ₂ : Measure s.p.ker, μ₂.IsHaarMeasure ∧ IsSplitProductMeasure s μ μ₁ μ₂ := by
  have := lgk s
  let e := SplittingContinuousMulEquiv s
  let m : (A₁ × s.p.ker) ≃ᵐ A := e.toHomeomorph.toMeasurableEquiv
  let h : Measure s.p.ker := Measure.haar
  have hν : (μ.map m.symm).IsHaarMeasure := ContinuousMulEquiv.isHaarMeasure_map μ e.symm
  have hc := Measure.isMulLeftInvariant_eq_smul (μ.map m.symm) (μ₁.prod h)
  set c := Measure.haarScalarFactor (μ.map m.symm) (μ₁.prod h)
  have c0 : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne'
  refine ⟨c • h, Measure.IsHaarMeasure.nnreal_smul h c0, fun f => ?_⟩
  have e1 : μ₁.prod (c • h) = μ.map m.symm := by
    rw [hc, Measure.prod_smul_right]
  rw [e1, integral_map_equiv m.symm (fun z => f (s.j z.1 * z.2.1))]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  exact congrArg f (jr s x).symm
end spl
section bru
variable {A T : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [SimpleTraceFormula.LG A]
  [Group T] [TopologicalSpace T] [MeasurableSpace T] [SimpleTraceFormula.LG T]
theorem isCompact_preimage_tsupport_mul_inv {i : T →* A} (hi : IsClosedEmbedding i) {f : A → ℝ} (hf : HasCompactSupport f) {V : Set A}
    (hV : IsCompact V) : IsCompact (i ⁻¹' (tsupport f * V⁻¹)) :=
  hi.isCompact_preimage (hf.isCompact.mul hV.inv)
theorem apply_mul_eq_zero_of_notMem_preimage_tsupport {i : T →* A} {f : A → ℝ} {V : Set A} {x : A} (hx : x ∈ V) {t : T}
    (ht : t ∉ i ⁻¹' (tsupport f * V⁻¹)) : f (i t * x) = 0 := by
  by_contra h
  exact ht ⟨i t * x, subset_tsupport _ h, x⁻¹, Set.inv_mem_inv.2 hx, by simp⟩
theorem integrable_comp_mul_of_isClosedEmbedding {i : T →* A} (hi : IsClosedEmbedding i) {f : A → ℝ} (hc : Continuous f) (hf : HasCompactSupport f)
    (ν : Measure T) [ν.IsHaarMeasure] (x : A) : Integrable (fun t => f (i t * x)) ν := by
  refine Continuous.integrable_of_hasCompactSupport (hc.comp (hi.continuous.mul continuous_const)) ?_
  exact HasCompactSupport.intro (isCompact_preimage_tsupport_mul_inv hi hf isCompact_singleton) fun t ht => apply_mul_eq_zero_of_notMem_preimage_tsupport (Set.mem_singleton x) ht
theorem continuous_integral_comp_mul_of_isClosedEmbedding {i : T →* A} (hi : IsClosedEmbedding i) {f : A → ℝ} (hc : Continuous f) (hf : HasCompactSupport f)
    (ν : Measure T) [ν.IsHaarMeasure] : Continuous fun x => ∫ t, f (i t * x) ∂ν := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  obtain ⟨V, hV, hV1⟩ := exists_compact_mem_nhds x₀
  have h1 : Continuous fun x => ∫ t in i ⁻¹' (tsupport f * V⁻¹), f (i t * x) ∂ν :=
    continuous_parametric_integral_of_continuous (f := fun x t => f (i t * x))
      (hc.comp ((hi.continuous.comp continuous_snd).mul continuous_fst)) (isCompact_preimage_tsupport_mul_inv hi hf hV)
  refine h1.continuousAt.congr ?_
  filter_upwards [hV1] with x hx
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => apply_mul_eq_zero_of_notMem_preimage_tsupport hx ht
theorem bruhat_exists_cutoff_integral_eq_one_on_compact (i : T →* A) (hi : IsClosedEmbedding i) (ν : Measure T) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {Q : Set A} (hQ : IsCompact Q) :
    ∃ β : A → ℝ, IsNonnegCompactlySupported β ∧ 0 < β 1 ∧ ∀ t₀, ∀ x ∈ Q, ∫ t, β (i t * (i t₀ * x)) ∂ν = 1 := by
  obtain ⟨f', hf1, -, hf2, hf3⟩ := exists_continuous_one_zero_of_isCompact (hQ.union (isCompact_singleton (x := (1 : A))))
    isClosed_empty (Set.disjoint_empty _)
  set f : A → ℝ := ⇑f' with hfdef
  have hc : Continuous f := f'.continuous
  have fn : ∀ x, 0 ≤ f x := fun x => (hf3 x).1
  let b : A → ℝ := fun x => ∫ t, f (i t * x) ∂ν
  have bc : Continuous b := continuous_integral_comp_mul_of_isClosedEmbedding hi hc hf2 ν
  have bn : ∀ x, 0 ≤ b x := fun x => integral_nonneg fun t => fn _
  have binv : ∀ t x, b (i t * x) = b x := fun t x => by
    have := integral_mul_right_eq_self (μ := ν) (fun u => f (i u * x)) t
    simpa only [b, map_mul, mul_assoc] using this
  have bp : ∀ x ∈ Q, 0 < b x := fun x hx => by
    have h1 : f (i 1 * x) ≠ 0 := by
      have : f x = 1 := hf1 (Or.inl hx)
      simp [this]
    exact (hc.comp (hi.continuous.mul continuous_const)).integral_pos_of_hasCompactSupport_nonneg_nonzero
      (HasCompactSupport.intro (isCompact_preimage_tsupport_mul_inv hi hf2 isCompact_singleton) fun t ht => apply_mul_eq_zero_of_notMem_preimage_tsupport (Set.mem_singleton x) ht)
      (fun t => fn _) h1
  obtain ⟨ε, e0, he⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Q, ε ≤ b x := by
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨x, hx, hm⟩ := hQ.exists_isMinOn hne bc.continuousOn
      exact ⟨b x, bp x hx, fun y hy => hm hy⟩
  have mp : ∀ x, 0 < max (b x) ε := fun x => lt_max_of_lt_right e0
  refine ⟨fun x => f x / max (b x) ε, ⟨hc.div (bc.max continuous_const) fun x => (mp x).ne', HasCompactSupport.intro hf2.isCompact fun x hx => by
      rw [image_eq_zero_of_notMem_tsupport hx, zero_div], fun x =>
    div_nonneg (fn x) (mp x).le⟩, ?_, fun t₀ x hx => ?_⟩
  · have : f 1 = 1 := hf1 (Or.inr rfl)
    exact div_pos (by rw [this]; exact one_pos) (mp 1)
  · have e : ∀ t, f (i t * (i t₀ * x)) / max (b (i t * (i t₀ * x))) ε = f (i t * (i t₀ * x)) / b x := fun t => by
      rw [binv, binv, max_eq_left (he x hx)]
    simp only [e]
    rw [integral_div]
    have : ∫ t, f (i t * (i t₀ * x)) ∂ν = b x := binv t₀ x
    rw [this, div_self (bp x hx).ne']
end bru
end CyclicBaseChange.E.GlobalOrbitalSplitting.SplittingKernelUnfolding
end
end
section
open MeasureTheory Filter Topology
open scoped Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
namespace CharpolyIsolation
section split
variable {A A₁ : Type} [Group A] [TopologicalSpace A] [Group A₁] [TopologicalSpace A₁] (s : Spl A A₁)
theorem j_r (x : A) : s.j (s.p x) * (s.r x).1 = x := by simp [Spl.r]
theorem r_ker (y : s.p.ker) : s.r y.1 = y := by
  have h : s.p y.1 = 1 := y.2
  apply Subtype.ext
  simp [Spl.r, h]
theorem r_one : s.r 1 = 1 := by
  apply Subtype.ext
  simp [Spl.r]
theorem r_mul (x y : A) : s.r (x * y) = s.r x * s.r y := by
  apply Subtype.ext
  have c := (s.com (s.p y) (s.r x).1 (s.r x).2).inv_left
  show (s.j (s.p (x * y)))⁻¹ * (x * y) = (s.r x).1 * (s.r y).1
  have e1 : (s.r y).1 = (s.j (s.p y))⁻¹ * y := rfl
  have e2 : (s.r x).1 = (s.j (s.p x))⁻¹ * x := rfl
  calc (s.j (s.p (x * y)))⁻¹ * (x * y) = (s.j (s.p y))⁻¹ * (s.r x).1 * y := by
        rw [map_mul, map_mul, mul_inv_rev, e2]; group
    _ = (s.r x).1 * (s.r y).1 := by rw [c.eq, mul_assoc, e1]
theorem r_comm {t γ : A} (h : Commute t γ) : Commute (s.r t).1 γ := by
  have h1 : s.j (s.p t) * s.j (s.p γ) = s.j (s.p γ) * s.j (s.p t) := by
    rw [← map_mul, ← map_mul, ← map_mul, ← map_mul, h.eq]
  have cu : Commute (s.j (s.p γ)) (s.r t).1 := s.com _ _ (s.r t).2
  have cv : Commute (s.j (s.p t)) (s.r γ).1 := s.com _ _ (s.r γ).2
  have hm := h.eq
  have huv : (s.r t).1 * (s.r γ).1 = (s.r γ).1 * (s.r t).1 := by
    have := congrArg Subtype.val (show s.r (t * γ) = s.r (γ * t) by rw [h.eq])
    have e1 : t * γ = s.j (s.p t) * s.j (s.p γ) * ((s.r t).1 * (s.r γ).1) := by
      conv_lhs => rw [← j_r s t, ← j_r s γ]
      rw [mul_assoc, ← mul_assoc (s.r t).1, ← cu.eq]
      simp only [mul_assoc]
    have e2 : γ * t = s.j (s.p γ) * s.j (s.p t) * ((s.r γ).1 * (s.r t).1) := by
      conv_lhs => rw [← j_r s t, ← j_r s γ]
      rw [mul_assoc, ← mul_assoc (s.r γ).1, ← cv.eq]
      simp only [mul_assoc]
    rw [h.eq, e2, h1.symm] at e1
    rw [h1] at e1
    exact (mul_left_cancel e1).symm
  show (s.r t).1 * γ = γ * (s.r t).1
  conv_lhs => rw [← j_r s γ]
  conv_rhs => rw [← j_r s γ]
  rw [← mul_assoc, ← cu.eq, mul_assoc, mul_assoc, huv]
theorem r_cont (hp : Continuous s.p) (hj : Continuous s.j) [IsTopologicalGroup A] : Continuous s.r :=
  Continuous.subtype_mk ((hj.comp hp).inv.mul continuous_id) _
end split
theorem exists_nhds_conj_mem_of_proper {A : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A]
    (γ : A) (T : Subgroup A) (hT : ∀ x, x ∈ T ↔ Commute x γ) (hp : SimpleTraceFormula.IsTwistedConjProperMod T.subtype id γ) (U : Set A) (hU : IsOpen U)
    (h1 : (1 : A) ∈ U) : ∃ V ∈ 𝓝 γ, ∀ x, x⁻¹ * γ * x ∈ V → ∃ t ∈ T, ∃ u ∈ U, x = t * u := by
  obtain ⟨V₀, hV₀, hVn⟩ := exists_compact_mem_nhds γ
  obtain ⟨Q, hQ, hc⟩ := hp V₀ hV₀
  have hW : IsOpen ((T : Set A) * U) := hU.mul_left
  have hC : IsCompact ((fun q => q⁻¹ * γ * q) '' (Q \ ((T : Set A) * U))) :=
    (hQ.diff hW).image (by fun_prop)
  have hγ : γ ∉ (fun q => q⁻¹ * γ * q) '' (Q \ ((T : Set A) * U)) := by
    rintro ⟨q, ⟨-, hq⟩, e⟩
    apply hq
    have : q ∈ T := by
      rw [hT]
      have e' : q⁻¹ * γ * q = γ := e
      show q * γ = γ * q
      rw [mul_assoc, inv_mul_eq_iff_eq_mul] at e'
      exact e'.symm
    exact ⟨q, this, 1, h1, by simp⟩
  refine ⟨V₀ ∩ _, inter_mem hVn (hC.isClosed.isOpen_compl.mem_nhds hγ), fun x hx => ?_⟩
  obtain ⟨t, q, hq, e⟩ := hc x hx.1
  have ht : Commute t.1 γ := (hT _).1 t.2
  have hxq : x⁻¹ * γ * x = q⁻¹ * γ * q := by
    have e' : x = t.1 * q := e
    rw [e', mul_inv_rev]
    have : t.1⁻¹ * γ * t.1 = γ := by
      rw [mul_assoc, ht.symm.eq]; group
    calc q⁻¹ * t.1⁻¹ * γ * (t.1 * q) = q⁻¹ * (t.1⁻¹ * γ * t.1) * q := by group
      _ = _ := by rw [this]
  have hqW : q ∈ (T : Set A) * U := by
    by_contra hn
    exact hx.2 ⟨q, ⟨hq, hn⟩, hxq.symm⟩
  obtain ⟨t', ht', u, hu, e2⟩ := hqW
  refine ⟨t.1 * t', T.mul_mem t.2 ht', u, hu, ?_⟩
  have e' : x = t.1 * q := e
  have e2' : t' * u = q := e2
  rw [e', ← e2', mul_assoc]
section an
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
  [SecondCountableTopology X] [T2Space X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
theorem cont_int {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : X → X → E} (hF : Continuous (Function.uncurry F))
    {K : Set X} (hK : IsCompact K) (h0 : ∀ y, ∀ B ∉ K, F y B = 0) : Continuous fun y => ∫ B, F y B ∂μ := by
  have : (fun y => ∫ B, F y B ∂μ) = fun y => ∫ B in K, F y B ∂μ := by
    funext y
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero (h0 y)).symm
  rw [this]
  exact continuous_parametric_integral_of_continuous hF hK
theorem pos_core [μ.IsOpenPosMeasure] {E : X → X → ℂ} (hE : Continuous (Function.uncurry E)) {K₁ K₂ : Set X} (h₁ : IsCompact K₁)
    (h₂ : IsCompact K₂) (v₁ : ∀ y ∉ K₁, ∀ B, E y B = 0) (v₂ : ∀ y, ∀ B ∉ K₂, E y B = 0) (hn : ∀ y B, 0 ≤ (E y B).re) (x₀ : X)
    (hx : 0 < (E x₀ x₀).re) : ∫ y, ∫ B, E y B ∂μ ∂μ ≠ 0 := by
  have hEy : ∀ y, Continuous (E y) := fun y => hE.comp (Continuous.prodMk_right y)
  have hcs : ∀ y, HasCompactSupport (E y) := fun y => HasCompactSupport.intro h₂ (v₂ y)
  have hI : Continuous fun y => ∫ B, E y B ∂μ := cont_int μ hE h₂ v₂
  have hIc : HasCompactSupport fun y => ∫ B, E y B ∂μ :=
    HasCompactSupport.intro h₁ fun y hy => by simp [v₁ y hy]
  have hre : ∀ y, (∫ B, E y B ∂μ).re = ∫ B, (E y B).re ∂μ := fun y =>
    (Complex.reCLM.integral_comp_comm ((hEy y).integrable_of_hasCompactSupport (μ := μ) (hcs y))).symm
  have hR : Continuous fun y => ∫ B, (E y B).re ∂μ := by
    simp only [← hre]
    exact Complex.continuous_re.comp hI
  have hRc : HasCompactSupport fun y => ∫ B, (E y B).re ∂μ :=
    HasCompactSupport.intro h₁ fun y hy => by simp [v₁ y hy]
  have hR0 : 0 ≤ fun y => ∫ B, (E y B).re ∂μ := fun y => integral_nonneg fun B => hn y B
  have hRx : (fun y => ∫ B, (E y B).re ∂μ) x₀ ≠ 0 := by
    have hc0 : HasCompactSupport fun B => (E x₀ B).re :=
      HasCompactSupport.intro h₂ fun B hB => by simp [v₂ x₀ B hB]
    exact (Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (x := x₀)
      (Complex.continuous_re.comp (hEy x₀)) hc0 (fun B => hn x₀ B) hx.ne').ne'
  have hpos := Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) hR hRc hR0 hRx
  intro h0
  have := Complex.reCLM.integral_comp_comm (hI.integrable_of_hasCompactSupport (μ := μ) hIc)
  simp only [Complex.reCLM_apply, hre, h0, Complex.zero_re] at this
  exact hpos.ne' this
end an
end CharpolyIsolation
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
namespace CharpolyIsolation
theorem ker_nhd {A A₁ : Type} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [LocallyCompactSpace A] [T2Space A] [Group A₁]
    [TopologicalSpace A₁] (s : Spl A A₁) (γ : A) (T : Subgroup A) (hT : ∀ x, x ∈ T ↔ Commute x γ) (hp : SimpleTraceFormula.IsTwistedConjProperMod T.subtype id γ)
    (W : Set s.p.ker) (hW : W ∈ 𝓝 (1 : s.p.ker)) :
    ∃ V ∈ 𝓝 (s.r γ), ∀ y : s.p.ker, y⁻¹ * s.r γ * y ∈ V → ∃ t : s.p.ker, t.1 ∈ T ∧ ∃ w ∈ W, y = t * w := by
  have hr := r_cont s s.cp s.cj
  obtain ⟨W', hW', oW, h1⟩ := mem_nhds_iff.1 hW
  obtain ⟨V, hV, hx⟩ := exists_nhds_conj_mem_of_proper γ T hT hp (s.r ⁻¹' W') (oW.preimage hr) (by simpa [r_one] using h1)
  have hc : Continuous fun y : s.p.ker => s.j (s.p γ) * y.1 := continuous_const.mul continuous_subtype_val
  refine ⟨(fun y : s.p.ker => s.j (s.p γ) * y.1) ⁻¹' V, hc.continuousAt.preimage_mem_nhds (by rwa [j_r s γ]), fun y hy => ?_⟩
  have e : y.1⁻¹ * γ * y.1 = s.j (s.p γ) * (y⁻¹ * s.r γ * y).1 := by
    have c : Commute (s.j (s.p γ)) y.1⁻¹ := (s.com _ _ y.2).inv_right
    have e2 : (y⁻¹ * s.r γ * y).1 = y.1⁻¹ * (s.r γ).1 * y.1 := rfl
    rw [e2]
    conv_lhs => rw [← j_r s γ]
    rw [← mul_assoc, ← mul_assoc, ← mul_assoc, c.eq]
  obtain ⟨t, ht, u, hu, e3⟩ := hx y.1 (by rw [e]; exact hy)
  refine ⟨s.r t, ((hT _).2 (r_comm s ((hT _).1 ht))), s.r u, hW' hu, ?_⟩
  rw [← r_mul, ← e3, r_ker]
theorem lim : ApproximateIdentityLimit := by
  intro A A₁ _ _ _ _ _ _ _ _ s μ₂ γ T d hμ hT hP hd hinv H
  by_contra h11
  have : LocallyCompactSpace s.p.ker :=
    (((isClosed_singleton (x := (1 : A₁))).preimage s.cp : IsClosed (s.p.ker : Set A)).isClosedEmbedding_subtypeVal).locallyCompactSpace
  set z : ℂ := (d 1 1)⁻¹ with hz
  have hz0 : z ≠ 0 := inv_ne_zero h11
  have hO : IsOpen {q : s.p.ker × s.p.ker | 0 < (z * Function.uncurry d q).re} :=
    isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_const.mul hd))
  have h1O : ((1, 1) : s.p.ker × s.p.ker) ∈ {q : s.p.ker × s.p.ker | 0 < (z * Function.uncurry d q).re} := by
    show 0 < (z * d 1 1).re
    rw [hz, inv_mul_cancel₀ h11]; simp
  obtain ⟨W, hW, W₂, hW₂, hWW⟩ := mem_nhds_prod_iff.1 (hO.mem_nhds h1O)
  obtain ⟨V, hV, hx⟩ := ker_nhd s γ T hT hP W hW
  have hm : Tendsto (fun q : s.p.ker × s.p.ker => q.1 * q.2⁻¹) (𝓝 (s.r γ, 1)) (𝓝 (s.r γ)) := by
    have : Continuous fun q : s.p.ker × s.p.ker => q.1 * q.2⁻¹ := by fun_prop
    simpa using this.tendsto (s.r γ, 1)
  obtain ⟨V₁, hV₁, V₂₀, hV₂₀, hVV⟩ := mem_nhds_prod_iff.1 (hm hV)
  obtain ⟨a₁, a₂, b, c₁, c₂, cb, s₁, s₂, p₁, p₂, pb, e⟩ := H V₁ hV₁ (V₂₀ ∩ W₂) (inter_mem hV₂₀ hW₂)
  let E : s.p.ker → s.p.ker → ℂ := fun y B =>
    z * ((b y : ℂ) * (((a₁ (y⁻¹ * s.r γ * y * B) * a₂ B : ℝ) : ℂ) * d y B))
  have hEc : Continuous (Function.uncurry E) := by
    have h1 := c₁.1
    have h2 := c₂.1
    have h3 := cb.1
    have : Continuous fun q : s.p.ker × s.p.ker => a₁ (q.1⁻¹ * s.r γ * q.1 * q.2) :=
      h1.comp (by fun_prop)
    have h4 : Continuous fun q : s.p.ker × s.p.ker => b q.1 := h3.comp continuous_fst
    have h5 : Continuous fun q : s.p.ker × s.p.ker => a₂ q.2 := h2.comp continuous_snd
    refine continuous_const.mul ((Complex.continuous_ofReal.comp h4).mul
      ((Complex.continuous_ofReal.comp (this.mul h5)).mul hd))
  refine pos_core μ₂ (E := E) hEc cb.2.1 c₂.2.1 (fun y hy B => ?_) (fun y B hB => ?_) (fun y B => ?_) 1 ?_ ?_
  · simp [E, image_eq_zero_of_notMem_tsupport hy]
  · simp [E, image_eq_zero_of_notMem_tsupport hB]
  · have key : (E y B).re = b y * (a₁ (y⁻¹ * s.r γ * y * B) * a₂ B) * (z * d y B).re := by
      have : E y B = (((b y * (a₁ (y⁻¹ * s.r γ * y * B) * a₂ B) : ℝ)) : ℂ) * (z * d y B) := by
        simp only [E]; push_cast; ring
      rw [this, Complex.re_ofReal_mul]
    rw [key]
    have n1 := cb.2.2 y
    have n2 := c₁.2.2 (y⁻¹ * s.r γ * y * B)
    have n3 := c₂.2.2 B
    by_cases h0 : a₁ (y⁻¹ * s.r γ * y * B) = 0 ∨ a₂ B = 0
    · rcases h0 with h0 | h0 <;> simp [h0]
    · push Not at h0
      have m1 := s₁ h0.1
      have m2 := s₂ h0.2
      have m3 : (y⁻¹ * s.r γ * y * B) * B⁻¹ ∈ V := hVV (show (_, _) ∈ V₁ ×ˢ V₂₀ from ⟨m1, m2.1⟩)
      rw [mul_inv_cancel_right] at m3
      obtain ⟨t, ht, w, hw, ey⟩ := hx y m3
      have hdy : d y B = d w B := by rw [ey]; exact hinv t ht w B
      have hp : 0 < (z * d y B).re := by
        rw [hdy]; exact hWW (show (w, B) ∈ W ×ˢ W₂ from ⟨hw, m2.2⟩)
      positivity
  · have : E 1 1 = ((b 1 * (a₁ (s.r γ) * a₂ 1) : ℝ) : ℂ) := by
      simp only [E, inv_one, one_mul, mul_one]
      rw [hz]
      push_cast
      field_simp
    rw [this, Complex.ofReal_re]
    positivity
  · have : ∫ y, ∫ B, E y B ∂μ₂ ∂μ₂ = z * ∫ y, (b y : ℂ) * ∫ B, ((a₁ (y⁻¹ * s.r γ * y * B) * a₂ B : ℝ) : ℂ) * d y B ∂μ₂ ∂μ₂ := by
      simp only [E, integral_const_mul]
    rw [this, e, mul_zero]
end CharpolyIsolation
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)

open scoped NNReal
namespace SplittingHaarMeasure
section abs
variable {A A₁ : Type} [Group A] [TopologicalSpace A] [Group A₁] [TopologicalSpace A₁]
theorem p_B (s : Spl A A₁) (b : A₁) (z : s.p.ker) : s.p (s.j b * z.1) = b := by
  rw [map_mul, s.pj, MonoidHom.mem_ker.1 z.2, mul_one]
theorem r_B (s : Spl A A₁) (b : A₁) (z : s.p.ker) : s.r (s.j b * z.1) = z := Subtype.ext (by
  show (s.j (s.p (s.j b * z.1)))⁻¹ * (s.j b * z.1) = z.1
  rw [p_B]; group)
theorem r_aB (s : Spl A A₁) (a : A) (b : A₁) (z : s.p.ker) : s.r (a * (s.j b * z.1)) = s.r a * z := Subtype.ext (by
  show (s.j (s.p (a * (s.j b * z.1))))⁻¹ * (a * (s.j b * z.1)) = (s.j (s.p a))⁻¹ * a * z.1
  rw [map_mul, p_B, map_mul, _root_.mul_inv_rev]
  have hc : s.j b * ((s.j (s.p a))⁻¹ * a) = ((s.j (s.p a))⁻¹ * a) * s.j b :=
    (s.com b (s.r a).1 (MonoidHom.mem_ker.1 (s.r a).2)).eq
  calc (s.j b)⁻¹ * (s.j (s.p a))⁻¹ * (a * (s.j b * z.1))
      = (s.j b)⁻¹ * (((s.j (s.p a))⁻¹ * a) * s.j b) * z.1 := by group
    _ = (s.j (s.p a))⁻¹ * a * z.1 := by rw [← hc]; group)
end abs
section lg
theorem sf {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] (μ : Measure H) [μ.IsHaarMeasure] : SigmaFinite μ :=
  inferInstance
theorem ex_haar (H : Type) [Group H] [TopologicalSpace H] [MeasurableSpace H] [LG H] : ∃ ν : Measure H, ν.IsHaarMeasure :=
  ⟨Measure.haar, inferInstance⟩
theorem locallyCompactGroup_ker_of_splitting {A A₁ : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [LG A] [Group A₁] [TopologicalSpace A₁]
    [MeasurableSpace A₁] [LG A₁] (s : Spl A A₁) : LG s.p.ker := SimpleTraceFormula.LG.sub _ (isClosed_singleton.preimage s.cp)
theorem pi_int {ι : Type} [Fintype ι] {E : ι → Type} [∀ i, Group (E i)] [∀ i, TopologicalSpace (E i)] [∀ i, MeasurableSpace (E i)]
    [∀ i, LG (E i)] [LG (∀ i, E i)] (ν : ∀ i, Measure (E i)) [∀ i, (ν i).IsHaarMeasure] (μ₁ : Measure (∀ i, E i)) [μ₁.IsHaarMeasure] :
    ∃ c₀ : ℂ, c₀ ≠ 0 ∧ ∀ f : ∀ i, E i → ℂ, ∫ x, ∏ i, f i (x i) ∂μ₁ = c₀ * ∏ i, ∫ y, f i y ∂ν i := by
  have : ∀ i, SigmaFinite (ν i) := fun i => sf (ν i)
  have hc := Measure.isMulLeftInvariant_eq_smul μ₁ (Measure.pi ν)
  have hp := Measure.haarScalarFactor_pos_of_isHaarMeasure μ₁ (Measure.pi ν)
  refine ⟨((Measure.haarScalarFactor μ₁ (Measure.pi ν) : ℝ≥0) : ℝ), by exact_mod_cast hp.ne', fun f => ?_⟩
  generalize Measure.haarScalarFactor μ₁ (Measure.pi ν) = c₀ at hc hp
  rw [hc, integral_smul_nnreal_measure, integral_fintype_prod_eq_prod, NNReal.smul_def, Complex.real_smul]
theorem int_split {P Q : Type} [MeasurableSpace P] [MeasurableSpace Q] (μ₁ : Measure P) (μ₂ : Measure Q) [SFinite μ₁] [SFinite μ₂]
    (h : P × Q → ℂ) (f₁ : P → ℂ) (f₂ : Q → ℂ) (e : ∀ b z, h (b, z) = f₁ b * f₂ z) :
    ∫ z, h z ∂μ₁.prod μ₂ = (∫ b, f₁ b ∂μ₁) * ∫ z, f₂ z ∂μ₂ := by
  rw [← integral_prod_mul]
  exact integral_congr_ae (.of_forall fun z => e z.1 z.2)
end lg
theorem sqrt_prod' {ι : Type} (t : Finset ι) (f : ι → ℝ) (h : ∀ i, 0 ≤ f i) : √(∏ i ∈ t, f i) = ∏ i ∈ t, √(f i) := by
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.prod_insert ha, Finset.prod_insert ha, Real.sqrt_mul (h a), ih]
section rf
open AdelicSymplecticBasics (Pl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ} {S : Finset (Pl K)}
theorem component_mulVec (v : Pl K) (g : G K n) (y : AdelicRowVector K (Fin n)) : cv v (adelicMatrixHom₂ g *ᵥ y) = (cp v g.2).val *ᵥ cv v y := by
  funext i
  show ev v ((adelicMatrixHom₂ g *ᵥ y) i).2 = _
  simp only [mulVec, dotProduct, Prod.snd_sum, map_sum, Prod.snd_mul, map_mul]
  rfl
theorem inf_mv {g g' : G K n} (h : g.1 = g'.1) (y : AdelicRowVector K (Fin n)) : RankinSelbergTheory.inf (adelicMatrixHom₂ g *ᵥ y) = RankinSelbergTheory.inf (adelicMatrixHom₂ g' *ᵥ y) := by
  funext i
  show ((adelicMatrixHom₂ g *ᵥ y) i).1 = ((adelicMatrixHom₂ g' *ᵥ y) i).1
  have e : ∀ a b, (adelicMatrixHom₂ g a b).1 = (adelicMatrixHom₂ g' a b).1 := fun a b => by
    show ((fun w => (g.1.1 w).val a b, fun w => (g.1.2 w).val a b) : ArchimedeanCompletionProduct K) = (fun w => (g'.1.1 w).val a b, fun w => (g'.1.2 w).val a b)
    rw [h]
  simp only [mulVec, dotProduct, Prod.fst_sum, Prod.fst_mul, e]
theorem pt_eq (C : UnitaryIdeleCharacterPair K) {s : Spl (G K n) (G1 n S)} (hs : IsSplittingAt s)
    (sj : ∀ a, (∀ χ : IdeleGroup₃ K →* ℂˣ, χ (adelicDet (s.j a)) = ∏ v : S, χ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (a v)))) ∧
      ad (s.j a) = ∏ v : S, ‖(a v).val.det‖) (F : ∀ v : Pl K, YL v n → ℂ)
    (f : Y (G K n) (AdelicRowVector K (Fin n)) → ℂ) (f₂ : s.p.ker → s.p.ker → AdelicRowVector K (Fin n) → AdelicRowVector K (Fin n) → ℂ)
    (hf : ∀ a b x y, f (a, b, x, y) = (∏ v : S, F v.1 (s.p a v, s.p b v, cv v.1 x, cv v.1 y)) * f₂ (s.r a) (s.r b) x y)
    (hf₂ : ∀ a b x y y', RankinSelbergTheory.inf y = RankinSelbergTheory.inf y' → (∀ v ∉ S, cv v y = cv v y') → f₂ a b x y = f₂ a b x y')
    (a : G K n) (x y : AdelicRowVector K (Fin n)) (b : G1 n S) (z : s.p.ker) :
    f (a * (s.j b * z.1), s.j b * z.1, x, adelicMatrixHom₂ (s.j b * z.1)⁻¹ *ᵥ y) * (C.χ₂ (adelicDet (s.j b * z.1)) * √(ad (s.j b * z.1)) : ℂ)⁻¹ =
    (∏ v : S, F v.1 (s.p a v * b v, b v, cv v.1 x, ((b v)⁻¹).val *ᵥ cv v.1 y) *
      (C.χ₂ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (b v))) * √‖(b v).val.det‖ : ℂ)⁻¹) *
    (f₂ (s.r a * z) z x (adelicMatrixHom₂ z.1⁻¹ *ᵥ y) * (C.χ₂ (adelicDet z.1) * √(ad z.1) : ℂ)⁻¹) := by
  have hz : s.p z.1 = 1 := MonoidHom.mem_ker.1 z.2
  have e1 : ∀ v : S, s.p (a * (s.j b * z.1)) v = s.p a v * b v := fun v => by rw [map_mul, p_B]; rfl
  have e2 : ∀ v : S, s.p (s.j b * z.1) v = b v := fun v => by rw [p_B]
  have e3 : ∀ v : S, cv v.1 (adelicMatrixHom₂ (s.j b * z.1)⁻¹ *ᵥ y) = ((b v)⁻¹).val *ᵥ cv v.1 y := fun v => by
    rw [component_mulVec, ← hs.1, map_inv, p_B]; rfl
  have e4 : f₂ (s.r a * z) z x (adelicMatrixHom₂ (s.j b * z.1)⁻¹ *ᵥ y) = f₂ (s.r a * z) z x (adelicMatrixHom₂ z.1⁻¹ *ᵥ y) := by
    refine hf₂ _ _ _ _ _ (inf_mv ?_ y) fun w hw => ?_
    · show (s.j b * z.1)⁻¹.1 = z.1⁻¹.1
      simp [(hs.2 b).1]
    · rw [component_mulVec, component_mulVec]
      congr 2
      show cp w ((s.j b * z.1)⁻¹).2 = cp w (z.1⁻¹).2
      simp [(hs.2 b).2 w hw]
  have e5 : (C.χ₂ (adelicDet (s.j b * z.1)) : ℂ) = (∏ v : S, (C.χ₂ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det (b v))) : ℂ)) * C.χ₂ (adelicDet z.1) := by
    rw [adelicDet_mul, map_mul, Units.val_mul, (sj b).1, Units.coe_prod]
  have e6 : √(ad (s.j b * z.1)) = (∏ v : S, √‖(b v).val.det‖) * √(ad z.1) := by
    rw [RankinSelbergTheory.ad_mul, (sj b).2, Real.sqrt_mul (Finset.prod_nonneg fun _ _ => norm_nonneg _), sqrt_prod' _ _ fun _ => norm_nonneg _]
  rw [hf, r_aB, r_B, e4, e5, e6]
  simp only [e1, e2, e3]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_mul_distrib]
  push_cast
  simp only [mul_inv]
  ring
end rf
end SplittingHaarMeasure
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd)
open SimpleTraceFormula (LG)
open scoped NNReal
theorem SplittingHaarMeasure.rf0 (sec : SplittingAndTorusExistence) : ReductionFactorises := fun K _ _ n C S s F g μ μ₁ μ₂ hs hr h1 h2 hPM => by
  have sj := (sec K n).2.1 S s hs
  have lgk : LG s.p.ker := SplittingHaarMeasure.locallyCompactGroup_ker_of_splitting s
  have s2 : SigmaFinite μ₂ := SplittingHaarMeasure.sf μ₂
  have s1 : SigmaFinite μ₁ := SplittingHaarMeasure.sf μ₁
  choose ν hν using fun v : S => SplittingHaarMeasure.ex_haar (GLv (Fin n) v.1)
  have hv : ∀ v : S, ∃ c ≠ 0, ∀ (a : GLv (Fin n) v.1) x y, ∫ B, F v.1 (a * B, B, x, (B⁻¹).val *ᵥ y) *
      (C.χ₂ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det B)) * √‖B.val.det‖ : ℂ)⁻¹ ∂ν v = c * g v.1 (mk a.val x y) :=
    fun v => (hr v.1 v.2).2.2.2 (ν v) (hν v)
  choose c hc0 hc using hv
  obtain ⟨c₀, hc₀, hμ₁⟩ := @SplittingHaarMeasure.pi_int S _ (fun v => GLv (Fin n) v.1) _ _ _ _ _ ν hν μ₁ h1
  refine ⟨c₀ * ∏ v, c v, mul_ne_zero hc₀ (Finset.prod_ne_zero_iff.2 fun v _ => hc0 v),
    fun f f₂ hf hf₂ a x y => ?_⟩
  refine (hPM _).trans ?_
  refine (SplittingHaarMeasure.int_split μ₁ μ₂ _ _ _ fun b z => SplittingHaarMeasure.pt_eq C hs sj F f f₂ hf hf₂ a x y b z).trans ?_
  rw [hμ₁ fun v B => F v.1 (s.p a v * B, B, cv v.1 x, (B⁻¹).val *ᵥ cv v.1 y) *
      (C.χ₂ (localIdeleEmbedding₂ v.1 (GeneralLinearGroup.det B)) * √‖B.val.det‖ : ℂ)⁻¹]
  simp only [hc]
  rw [Finset.prod_mul_distrib]
  ring
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting.UniformlyRapidFamilies
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AdelicSymplecticBasics (Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK ideleToAdele adelicMatrixHom₂ jG)
open RankinSelbergTheory (G AdelicRowVector ArchimedeanRowVector μV rv ad Rap Bd wt wt_nonneg bd_wt)
variable {L : Type} [Field L] [NumberField L]

theorem wt_c {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι] (N : ℕ) (k : ℝ) :
    Continuous (wt N k : AdelicRowVector K ι → ℝ) := by
  have : IsClopen {x : AdelicRowVector K ι | RankinSelbergTheory.Lev N x} := ⟨by
    simp only [RankinSelbergTheory.Lev, Set.ofPred_forall]
    exact isClosed_iInter fun i => isCompact_integralFiniteAdeles₄.isClosed.preimage (by fun_prop), RankinSelbergTheory.lev_open N⟩
  exact Continuous.if (fun a ha => by simp [this.frontier_eq] at ha)
    ((continuous_const.add RankinSelbergTheory.inf_cont.norm).rpow_const fun x => .inl (show 1 + ‖RankinSelbergTheory.inf x‖ ≠ 0 by positivity)) continuous_const
def triv (L : Type) [Field L] [NumberField L] : UnitaryIdeleCharacterPair L where
  χ₁ := 1
  χ₂ := 1
  c₁ := continuous_const
  c₂ := continuous_const
  u₁ a := by simp
  u₂ a := by simp
  rat a := by simp
  unr v x h := by simp
def ag (a t : IdeleGroup₃ L) : V2 L := ![ideleToAdele (a * t), ideleToAdele t⁻¹]
def wm (m : Measure (IdeleGroup₃ L)) (N : ℕ) (k : ℝ) (a : IdeleGroup₃ L) : ℝ := √(abI a) * ∫ t, wt N k (ag a t) ∂m
theorem continuous_ideleVectorPair (a : IdeleGroup₃ L) : Continuous (ag a : IdeleGroup₃ L → V2 L) := by
  refine continuous_pi fun i => ?_
  fin_cases i
  · exact LocalHarmonicAnalysis.FlathNumberField.continuous_vI.comp (continuous_const.mul continuous_id)
  · exact LocalHarmonicAnalysis.FlathNumberField.continuous_vI.comp continuous_inv
theorem maj (hW : VoronoiSumProperties) (m : Measure (IdeleGroup₃ L)) (hm : m.IsHaarMeasure) {N : ℕ} (hN : 0 < N) : ∃ k : ℝ,
    (∀ a : IdeleGroup₃ L, Integrable (fun t => wt N k (ag a t)) m) ∧ Summable fun a : Lˣ => wm m N k (principalIdele₂ L a) := by
  obtain ⟨k, c, h⟩ := hW L (triv L) m N hm hN 2 (by norm_num)
  obtain ⟨i1, i2, -⟩ := h (fun p => (wt N k p : ℂ)) 1 (Complex.continuous_ofReal.comp (wt_c N k)) (bd_wt N k)
  have i3 : ∀ a : IdeleGroup₃ L, Integrable (fun t => wt N k (ag a t)) m := fun a => (i1 a).re
  refine ⟨k, i3, ?_⟩
  refine (i2 1).congr fun a => ?_
  have e : ∫ t, ((wt N k ![ideleToAdele (principalIdele₂ L a * 1 * t), ideleToAdele t⁻¹] : ℝ) : ℂ) ∂m = ((∫ t, wt N k (ag (principalIdele₂ L a) t) ∂m : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]; simp only [mul_one, ag]
  have n0 : 0 ≤ ∫ t, wt N k (ag (principalIdele₂ L a) t) ∂m := integral_nonneg fun t => wt_nonneg _ _ _
  simp only [VoronoiWhittakerFunction, triv, MonoidHom.one_apply, Units.val_one, div_one, mul_one, one_mul] at e ⊢
  rw [e, wm, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg n0]
theorem chi_n (C : UnitaryIdeleCharacterPair L) (t : IdeleGroup₃ L) : ‖(C.χ₁ t / C.χ₂ t : ℂ)‖ = 1 := by
  rw [norm_div, C.u₁, C.u₂, div_one]
theorem wf_le (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) {N : ℕ} {k A : ℝ} {Φ : V2 L → ℂ} (h : Bd N k A Φ) (a : IdeleGroup₃ L)
    (hi : Integrable (fun t => wt N k (ag a t)) m) : ‖VoronoiWhittakerFunction C m Φ a‖ ≤ A * wm m N k a := by
  have h0 : 0 ≤ A := h.nonneg
  have b : ‖∫ t, Φ ![ideleToAdele (a * t), ideleToAdele t⁻¹] * (C.χ₁ t / C.χ₂ t : ℂ) ∂m‖ ≤ A * ∫ t, wt N k (ag a t) ∂m := by
    rw [← integral_const_mul]
    refine norm_integral_le_of_norm_le (hi.const_mul A) (.of_forall fun t => ?_)
    rw [norm_mul, chi_n, mul_one]
    exact h.le _
  rw [VoronoiWhittakerFunction, norm_mul, norm_mul, C.u₁, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), wm]
  calc _ ≤ √(abI a) * (A * ∫ t, wt N k (ag a t) ∂m) := mul_le_mul_of_nonneg_left b (Real.sqrt_nonneg _)
    _ = _ := by ring

section fam
variable {Ω : Type} [TopologicalSpace Ω] {Φ : Ω → V2 L → ℂ}
theorem chi_c (C : UnitaryIdeleCharacterPair L) : Continuous fun t : IdeleGroup₃ L => (C.χ₁ t / C.χ₂ t : ℂ) :=
  (Units.continuous_val.comp C.c₁).div (Units.continuous_val.comp C.c₂) fun t => (C.χ₂ t).ne_zero
theorem int_c (C : UnitaryIdeleCharacterPair L) (hΦ : Continuous (Function.uncurry Φ)) (a : IdeleGroup₃ L) :
    Continuous fun z : Ω × IdeleGroup₃ L => Φ z.1 (ag a z.2) * (C.χ₁ z.2 / C.χ₂ z.2 : ℂ) :=
  (hΦ.comp (continuous_fst.prodMk ((continuous_ideleVectorPair a).comp continuous_snd))).mul ((chi_c C).comp continuous_snd)
theorem wf_con [FirstCountableTopology Ω] (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (hΦ : Continuous (Function.uncurry Φ)) {Q : Set Ω} {N : ℕ} {k A : ℝ}
    (hQ : ∀ ω ∈ Q, Bd N k A (Φ ω)) (a : IdeleGroup₃ L) (hi : Integrable (fun t => wt N k (ag a t)) m) {ω₀ : Ω} (h0 : Q ∈ 𝓝 ω₀) :
    ContinuousAt (fun ω => VoronoiWhittakerFunction C m (Φ ω) a) ω₀ := by
  refine continuousAt_const.mul ?_
  refine continuousAt_of_dominated (F := fun ω t => Φ ω (ag a t) * (C.χ₁ t / C.χ₂ t : ℂ)) (bound := fun t => A * wt N k (ag a t))
    (.of_forall fun ω => ((int_c C hΦ a).comp (Continuous.prodMk_right ω)).aestronglyMeasurable) ?_ (hi.const_mul A)
    (.of_forall fun t => ((int_c C hΦ a).comp (Continuous.prodMk_left t)).continuousAt)
  filter_upwards [h0] with ω hω
  refine .of_forall fun t => ?_
  rw [norm_mul, chi_n, mul_one]
  exact (hQ ω hω).le _
def RationalVoronoiSum (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (Φ : V2 L → ℂ) : ℂ := ∑' a : Lˣ, VoronoiWhittakerFunction C m Φ (principalIdele₂ L a)
theorem hh_cont [LocallyCompactSpace Ω] [FirstCountableTopology Ω] (hW : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (hm : m.IsHaarMeasure) (hΦ : IsUniformlyRapidFamily Φ) :
    Continuous fun ω => RationalVoronoiSum C m (Φ ω) := by
  refine continuous_iff_continuousAt.2 fun ω₀ => ?_
  obtain ⟨Q, hQ, h0⟩ := exists_compact_mem_nhds ω₀
  obtain ⟨N, hN, hb⟩ := hΦ.2 Q hQ
  obtain ⟨k, i1, i2⟩ := maj hW m hm hN
  obtain ⟨A, hA⟩ := hb k
  have a0 : 0 ≤ A := (hA ω₀ (mem_of_mem_nhds h0)).nonneg
  have hc : ContinuousOn (fun ω => RationalVoronoiSum C m (Φ ω)) (interior Q) :=
    continuousOn_tsum (u := fun a : Lˣ => A * wm m N k (principalIdele₂ L a))
      (fun a ω hω => (wf_con C m hΦ.1 hA _ (i1 _) (mem_of_superset (isOpen_interior.mem_nhds hω) interior_subset)).continuousWithinAt)
      (i2.mul_left A) fun a ω hω => wf_le C m (hA ω (interior_subset hω)) _ (i1 _)
  exact hc.continuousAt (isOpen_interior.mem_nhds (mem_interior_iff_mem_nhds.2 h0))
theorem wf_cont [LocallyCompactSpace Ω] [FirstCountableTopology Ω] (hW : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (hm : m.IsHaarMeasure) (hΦ : IsUniformlyRapidFamily Φ) (a : IdeleGroup₃ L) :
    Continuous fun ω => VoronoiWhittakerFunction C m (Φ ω) a := by
  refine continuous_iff_continuousAt.2 fun ω₀ => ?_
  obtain ⟨Q, hQ, h0⟩ := exists_compact_mem_nhds ω₀
  obtain ⟨N, hN, hb⟩ := hΦ.2 Q hQ
  obtain ⟨k, i1, i2⟩ := maj hW m hm hN
  obtain ⟨A, hA⟩ := hb k
  exact wf_con C m hΦ.1 hA a (i1 a) h0
variable [MeasurableSpace Ω] [BorelSpace Ω] [LocallyCompactSpace Ω] [SecondCountableTopology Ω] [T2Space Ω]
theorem wf_int (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (hm : m.IsHaarMeasure) (hΦ : Continuous (Function.uncurry Φ)) (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] {ρ : Ω → ℂ}
    (hρ : Continuous ρ) (hs : HasCompactSupport ρ) {N : ℕ} {k A : ℝ} (hQ : ∀ ω ∈ tsupport ρ, Bd N k A (Φ ω)) (a : IdeleGroup₃ L)
    (hi : Integrable (fun t => wt N k (ag a t)) m) :
    VoronoiWhittakerFunction C m (fun p => ∫ ω, ρ ω * Φ ω p ∂μ) a = ∫ ω, ρ ω * VoronoiWhittakerFunction C m (Φ ω) a ∂μ := by
  have ir : Integrable ρ μ := hρ.integrable_of_hasCompactSupport hs
  have cf : Continuous fun z : IdeleGroup₃ L × Ω => ρ z.2 * Φ z.2 (ag a z.1) * (C.χ₁ z.1 / C.χ₂ z.1 : ℂ) := by
    have := (int_c C hΦ a).comp (continuous_snd.prodMk continuous_fst : Continuous fun z : IdeleGroup₃ L × Ω => (z.2, z.1))
    refine ((hρ.comp continuous_snd).mul this).congr fun z => ?_
    simp only [Function.comp_def, Pi.mul_apply, mul_assoc]
  have hf : Integrable (fun z : IdeleGroup₃ L × Ω => ρ z.2 * Φ z.2 (ag a z.1) * (C.χ₁ z.1 / C.χ₂ z.1 : ℂ)) (m.prod μ) := by
    refine Integrable.mono' ((hi.const_mul A).mul_prod ir.norm) cf.aestronglyMeasurable (.of_forall fun z => ?_)
    by_cases e : ρ z.2 = 0
    · simp only [e, zero_mul, norm_zero, mul_zero, le_refl]
    · rw [norm_mul, chi_n, mul_one, norm_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ((hQ _ (subset_tsupport _ e)).le _) (norm_nonneg _)
  have sw := integral_integral_swap (f := fun t ω => ρ ω * Φ ω (ag a t) * (C.χ₁ t / C.χ₂ t : ℂ)) hf
  calc _ = (C.χ₁ a * √(abI a) : ℂ) * ∫ t, ∫ ω, ρ ω * Φ ω (ag a t) * (C.χ₁ t / C.χ₂ t : ℂ) ∂μ ∂m := by
        simp only [VoronoiWhittakerFunction, ag, integral_mul_const]
    _ = (C.χ₁ a * √(abI a) : ℂ) * ∫ ω, ∫ t, ρ ω * Φ ω (ag a t) * (C.χ₁ t / C.χ₂ t : ℂ) ∂m ∂μ := by rw [sw]
    _ = _ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun ω => ?_)
        simp only [VoronoiWhittakerFunction, ag, mul_assoc, integral_const_mul]
        ring
theorem cnt_U : Countable Lˣ := by
  have : Countable L := (Module.finBasis ℚ L).equivFun.toEquiv.injective.countable
  exact Units.val_injective.countable
theorem doubleIntegral_integral_comm (hW : VoronoiSumProperties) (C : UnitaryIdeleCharacterPair L) (m : Measure (IdeleGroup₃ L)) (hm : m.IsHaarMeasure) (hΦ : IsUniformlyRapidFamily Φ) (μ : Measure Ω) [IsFiniteMeasureOnCompacts μ] {ρ : Ω → ℂ}
    (hρ : Continuous ρ) (hs : HasCompactSupport ρ) :
    RationalVoronoiSum C m (fun p => ∫ ω, ρ ω * Φ ω p ∂μ) = ∫ ω, ρ ω * RationalVoronoiSum C m (Φ ω) ∂μ := by
  have := cnt_U (L := L)
  have ir : Integrable ρ μ := hρ.integrable_of_hasCompactSupport hs
  obtain ⟨N, hN, hb⟩ := hΦ.2 _ hs.isCompact
  obtain ⟨k, i1, i2⟩ := maj hW m hm hN
  obtain ⟨A, hA⟩ := hb k
  have ii : ∀ a : Lˣ, Integrable (fun ω => ρ ω * VoronoiWhittakerFunction C m (Φ ω) (principalIdele₂ L a)) μ := fun a =>
    (hρ.mul (wf_cont hW C m hm hΦ _)).integrable_of_hasCompactSupport hs.mul_right
  have e := integral_tsum_of_summable_integral_norm (μ := μ) ii (by
    refine Summable.of_nonneg_of_le (fun a => integral_nonneg fun ω => norm_nonneg _) (fun a => ?_) (i2.mul_left (A * ∫ ω, ‖ρ ω‖ ∂μ))
    have : ∫ ω, ‖ρ ω * VoronoiWhittakerFunction C m (Φ ω) (principalIdele₂ L a)‖ ∂μ ≤ ∫ ω, ‖ρ ω‖ * (A * wm m N k (principalIdele₂ L a)) ∂μ := by
      refine integral_mono_of_nonneg (.of_forall fun ω => norm_nonneg _) (ir.norm.mul_const _) (.of_forall fun ω => ?_)
      by_cases z : ρ ω = 0
      · simp [z]
      · simp only [norm_mul]
        exact mul_le_mul_of_nonneg_left (wf_le C m (hA ω (subset_tsupport _ z)) _ (i1 _)) (norm_nonneg _)
    rw [integral_mul_const] at this
    linarith)
  simp only [RationalVoronoiSum, ← tsum_mul_left]
  rw [← e]
  exact tsum_congr fun a => wf_int C m hm hΦ.1 μ hρ hs hA _ (i1 _)
end fam
end CyclicBaseChange.E.GlobalOrbitalSplitting.UniformlyRapidFamilies
end
end
section
open MeasureTheory Filter Topology
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting.SplittingKernelUnfolding
section
variable {A A₁ : Type} [Group A] [TopologicalSpace A] [MeasurableSpace A] [SimpleTraceFormula.LG A]
  [Group A₁] [TopologicalSpace A₁] [MeasurableSpace A₁] [SimpleTraceFormula.LG A₁]
theorem mem_adelicCentraliser_iff_commute₂ {G : Type} [Group G] {a g : G} : a ∈ SimpleTraceFormula.ElementCentralizer g ↔ Commute a g := by
  rw [Subgroup.mem_centralizer_iff]
  constructor
  · intro h; exact (commute_iff_eq _ _).2 (h g rfl).symm
  · intro h b hb
    rw [Set.mem_singleton_iff] at hb
    subst hb
    exact h.eq.symm
variable (s : Spl A A₁) {γ : A} {T : Subgroup A}
theorem j_mem (hT : ∀ x, x ∈ T ↔ Commute x γ) (a : SimpleTraceFormula.ElementCentralizer (s.p γ)) : s.j a.1 ∈ T := by
  rw [hT]
  have h2 : Commute (s.j a.1) (s.j (s.p γ)) := (mem_adelicCentraliser_iff_commute₂.1 a.2).map s.j
  have h3 : Commute (s.j a.1) (s.r γ).1 := s.com a.1 (s.r γ).1 (MonoidHom.mem_ker.1 (s.r γ).2)
  have := h2.mul_right h3
  rwa [jr] at this
theorem p_mem (hT : ∀ x, x ∈ T ↔ Commute x γ) (t : T) : s.p t.1 ∈ SimpleTraceFormula.ElementCentralizer (s.p γ) :=
  mem_adelicCentraliser_iff_commute₂.2 (((hT t.1).1 t.2).map s.p)
def sT (hT : ∀ x, x ∈ T ↔ Commute x γ) : Spl T (SimpleTraceFormula.ElementCentralizer (s.p γ)) where
  p := (s.p.comp T.subtype).codRestrict _ (p_mem s hT)
  j := (s.j.comp (SimpleTraceFormula.ElementCentralizer (s.p γ)).subtype).codRestrict _ (j_mem s hT)
  cp := Continuous.subtype_mk (s.cp.comp continuous_subtype_val) _
  cj := Continuous.subtype_mk (s.cj.comp continuous_subtype_val) _
  pj a := Subtype.ext (s.pj a.1)
  com a y hy := by
    have h : s.p y.1 = 1 := congrArg Subtype.val hy
    exact (commute_iff_eq _ _).2 (Subtype.ext (s.com a.1 y.1 h).eq)
def i2 (hT : ∀ x, x ∈ T ↔ Commute x γ) : (sT s hT).p.ker →* s.p.ker where
  toFun w := ⟨w.1.1, MonoidHom.mem_ker.2 (congrArg Subtype.val (MonoidHom.mem_ker.1 w.2))⟩
  map_one' := rfl
  map_mul' _ _ := rfl
theorem i2_emb (hT : ∀ x, x ∈ T ↔ Commute x γ) (hc : IsClosed (T : Set A)) [SimpleTraceFormula.LG T] [SimpleTraceFormula.LG (SimpleTraceFormula.ElementCentralizer (s.p γ))] :
    IsClosedEmbedding (i2 s hT) := by
  have h : IsClosedEmbedding ((Subtype.val : T → A) ∘ (Subtype.val : (sT s hT).p.ker → T)) :=
    hc.isClosedEmbedding_subtypeVal.comp (ker_closed (sT s hT)).isClosedEmbedding_subtypeVal
  have hg : IsClosedEmbedding (Subtype.val : s.p.ker → A) := (ker_closed s).isClosedEmbedding_subtypeVal
  refine ⟨hg.isEmbedding.of_comp_iff.1 h.isEmbedding, ?_⟩
  have e : Set.range (i2 s hT) = Subtype.val ⁻¹' Set.range ((Subtype.val : T → A) ∘ (Subtype.val : (sT s hT).p.ker → T)) := by
    ext y
    constructor
    · rintro ⟨w, rfl⟩; exact ⟨w, rfl⟩
    · rintro ⟨w, hw⟩; exact ⟨w, Subtype.ext hw⟩
  rw [e]
  exact h.isClosed_range.preimage continuous_subtype_val
theorem integral_splitting_mul_eq_one (hT : ∀ x, x ∈ T ↔ Commute x γ) [SimpleTraceFormula.LG T] [SimpleTraceFormula.LG (SimpleTraceFormula.ElementCentralizer (s.p γ))] (ν : Measure T)
    (ν₁ : Measure (SimpleTraceFormula.ElementCentralizer (s.p γ))) (ν₂ : Measure (sT s hT).p.ker) [SFinite ν₁] [SFinite ν₂]
    (hP : IsSplitProductMeasure (sT s hT) ν ν₁ ν₂) (β₁ : A₁ → ℝ) (β₂ : s.p.ker → ℝ) (x : A)
    (h1 : ∫ t, β₁ (t.1 * s.p x) ∂ν₁ = 1) (h2 : ∫ w, β₂ (i2 s hT w * s.r x) ∂ν₂ = 1) :
    ∫ t : T, ((β₁ (s.p (t.1 * x)) * β₂ (s.r (t.1 * x)) : ℝ) : ℂ) ∂ν = 1 := by
  rw [hP (fun t : T => ((β₁ (s.p (t.1 * x)) * β₂ (s.r (t.1 * x)) : ℝ) : ℂ))]
  have e : ∀ z : SimpleTraceFormula.ElementCentralizer (s.p γ) × (sT s hT).p.ker,
      (((β₁ (s.p (((sT s hT).j z.1 * z.2.1).1 * x)) * β₂ (s.r (((sT s hT).j z.1 * z.2.1).1 * x)) : ℝ) : ℂ))
        = (β₁ (z.1.1 * s.p x) : ℂ) * (β₂ (i2 s hT z.2 * s.r x) : ℂ) := fun z => by
    have hw : s.p (i2 s hT z.2).1 = 1 := MonoidHom.mem_ker.1 (i2 s hT z.2).2
    have e1 : ((sT s hT).j z.1 * z.2.1).1 * x = s.j z.1.1 * ((i2 s hT z.2).1 * x) := mul_assoc _ _ _
    rw [e1, r_j_mul, r_ker_mul, map_mul, map_mul, s.pj, hw, one_mul]
    push_cast
    rfl
  simp only [e]
  rw [integral_prod_mul (fun u : SimpleTraceFormula.ElementCentralizer (s.p γ) => (β₁ (u.1 * s.p x) : ℂ)) (fun w => (β₂ (i2 s hT w * s.r x) : ℂ)),
    integral_complex_ofReal, integral_complex_ofReal, h1, h2]
  simp
theorem abs' (μ : Measure A) [SimpleTraceFormula.IsTwoSidedHaarMeasure μ] (μ₁ : Measure A₁) (μ₂ : Measure s.p.ker) (γ : A) (T : Subgroup A)
    (ν : Measure T) (ν₁ : Measure (SimpleTraceFormula.ElementCentralizer (s.p γ))) (β₁ : A₁ → ℝ) (φ : A → ℂ) (h₁ : μ₁.IsHaarMeasure)
    (h₂ : μ₂.IsHaarMeasure) (hPM : IsSplitProductMeasure s μ μ₁ μ₂) (hT : ∀ x, x ∈ T ↔ Commute x γ)
    (hcm : ∀ a ∈ T, ∀ b ∈ T, a * b = b * a) (hν : ν.IsHaarMeasure) (hν₁ : ν₁.IsHaarMeasure) (hβ : IsNonnegCompactlySupported β₁)
    (hφ : Continuous φ) (hinv : ∀ t ∈ T, ∀ x, φ (t * x) = φ x) (hcpt : SimpleTraceFormula.CptMod T.subtype {x | φ x ≠ 0})
    (hone : ∀ a (y : s.p.ker), φ (s.j a * y.1) ≠ 0 → ∫ t, β₁ (t.1 * a) ∂ν₁ = 1)
    (hz : ∫ x, φ x ∂SimpleTraceFormula.qm T.subtype ν μ = 0) :
    ∃ β₂ : s.p.ker → ℝ, IsNonnegCompactlySupported β₂ ∧ 0 < β₂ 1 ∧ ∫ y, β₂ y * ∫ a, β₁ a * φ (s.j a * y.1) ∂μ₁ ∂μ₂ = 0 := by
  have hTc : IsClosed (T : Set A) := by
    have : (T : Set A) = {x | x * γ = γ * x} := by
      ext x; exact (hT x).trans (commute_iff_eq _ _)
    rw [this]; exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have hZc : IsClosed (SimpleTraceFormula.ElementCentralizer (s.p γ) : Set A₁) := by
    have : (SimpleTraceFormula.ElementCentralizer (s.p γ) : Set A₁) = {x | x * s.p γ = s.p γ * x} := by
      ext x; exact mem_adelicCentraliser_iff_commute₂.trans (commute_iff_eq _ _)
    rw [this]; exact isClosed_eq (continuous_id.mul continuous_const) (continuous_const.mul continuous_id)
  have lT : SimpleTraceFormula.LG T := SimpleTraceFormula.LG.sub T hTc
  have lZ : SimpleTraceFormula.LG (SimpleTraceFormula.ElementCentralizer (s.p γ)) := SimpleTraceFormula.LG.sub _ hZc
  have lK : SimpleTraceFormula.LG s.p.ker := lgk s
  have uν : SimpleTraceFormula.IsTwoSidedHaarMeasure ν := SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' ν fun x y => Subtype.ext (hcm _ x.2 _ y.2)
  obtain ⟨ν₂, hν₂, hP⟩ := spl' (sT s hT) ν ν₁
  have lK2 : SimpleTraceFormula.LG (sT s hT).p.ker := lgk _
  have uν₂ : SimpleTraceFormula.IsTwoSidedHaarMeasure ν₂ := SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' ν₂ fun x y => Subtype.ext (Subtype.ext (hcm _ x.1.2 _ y.1.2))
  obtain ⟨Q, hQ, hs⟩ := hcpt
  obtain ⟨β₂, hc2, hp2, hb2⟩ := bruhat_exists_cutoff_integral_eq_one_on_compact (i2 s hT) (i2_emb s hT hTc) ν₂ (hQ.image (cr s))
  refine ⟨β₂, hc2, hp2, ?_⟩
  have key : ∀ x, φ x ≠ 0 → ∫ t : T, ((β₁ (s.p (t.1 * x)) * β₂ (s.r (t.1 * x)) : ℝ) : ℂ) ∂ν = 1 := fun x hx => by
    obtain ⟨t, q, hq, rfl⟩ := hs x hx
    refine integral_splitting_mul_eq_one s hT ν ν₁ ν₂ hP β₁ β₂ (T.subtype t * q) (hone _ (s.r (T.subtype t * q)) ?_) ?_
    · rw [jr]; exact hx
    · rw [r_mul]
      have e : s.r (T.subtype t) = i2 s hT ((sT s hT).r t) := Subtype.ext rfl
      rw [e]
      exact hb2 _ _ ⟨q, hq, rfl⟩
  let F : A → ℂ := fun x => ((β₁ (s.p x) * β₂ (s.r x) : ℝ) : ℂ) * φ x
  have hFc : Continuous F :=
    (Complex.continuous_ofReal.comp ((hβ.1.comp s.cp).mul (hc2.1.comp (cr s)))).mul hφ
  have hFs : HasCompactSupport F := by
    refine HasCompactSupport.intro ((hβ.2.1.isCompact.prod hc2.2.1.isCompact).image (SplittingContinuousMulEquiv s).continuous) fun x hx => ?_
    have h : ¬ (s.p x ∈ tsupport β₁ ∧ s.r x ∈ tsupport β₂) := fun h => hx ⟨(s.p x, s.r x), h, jr s x⟩
    by_cases h1 : s.p x ∈ tsupport β₁
    · have h2 : β₂ (s.r x) = 0 := image_eq_zero_of_notMem_tsupport fun h2 => h ⟨h1, h2⟩
      simp [F, h2]
    · have h2 : β₁ (s.p x) = 0 := image_eq_zero_of_notMem_tsupport h1
      simp [F, h2]
  have hFi : Integrable F μ := hFc.integrable_of_hasCompactSupport hFs
  have hemb : IsClosedEmbedding T.subtype := hTc.isClosedEmbedding_subtypeVal
  have q5 := ((SimpleTraceFormula.qm' T A ν μ T.subtype hemb).2.2.2.2.1 F hFc.measurable hFi).2
  have inner : ∀ x, ∫ t, F (T.subtype t * x) ∂ν = φ x := fun x => by
    have e : ∀ t : T, F (T.subtype t * x) = ((β₁ (s.p (t.1 * x)) * β₂ (s.r (t.1 * x)) : ℝ) : ℂ) * φ x := fun t => by
      show _ * φ (t.1 * x) = _
      rw [hinv t.1 t.2 x]
      rfl
    simp only [e]
    rw [integral_mul_const]
    by_cases h : φ x = 0
    · simp [h]
    · rw [key x h, one_mul]
  simp only [inner] at q5
  rw [hz, hPM F] at q5
  have Gc : Continuous fun z : A₁ × s.p.ker => F (s.j z.1 * z.2.1) := hFc.comp (SplittingContinuousMulEquiv s).continuous
  have Gs : HasCompactSupport fun z : A₁ × s.p.ker => F (s.j z.1 * z.2.1) :=
    hFs.comp_isClosedEmbedding (SplittingContinuousMulEquiv s).toHomeomorph.isClosedEmbedding
  rw [integral_prod_symm _ (Gc.integrable_of_hasCompactSupport Gs)] at q5
  have e : ∀ y : s.p.ker, ∫ a, F (s.j a * y.1) ∂μ₁ = β₂ y * ∫ a, β₁ a * φ (s.j a * y.1) ∂μ₁ := fun y => by
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [F, splitting_proj_section_mul_ker, splitting_retraction_section_mul_ker]
    push_cast
    ring
  simp only [e] at q5
  exact q5.symm
end
end CyclicBaseChange.E.GlobalOrbitalSplitting.SplittingKernelUnfolding
end
end
section
open MeasureTheory
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
theorem spl : HaarMeasureSplitting₂ := by
  intro A A₁ _ _ _ _ _ _ _ _ s μ μ₁ h h₁
  exact SplittingKernelUnfolding.spl' s μ μ₁
theorem bruhatFunctionExists_holds : BruhatFunctionExists := by
  intro A _ _ _ _ T ν Q hT hc hν hQ
  have := SimpleTraceFormula.LG.sub T hT
  have uh : SimpleTraceFormula.IsTwoSidedHaarMeasure ν := SimpleTraceFormula.IsTwoSidedHaarMeasure.of_comm' ν fun x y => Subtype.ext (hc _ x.2 _ y.2)
  obtain ⟨β, h1, h2, h3⟩ := SplittingKernelUnfolding.bruhat_exists_cutoff_integral_eq_one_on_compact T.subtype hT.isClosedEmbedding_subtypeVal ν hQ
  exact ⟨β, h1, h2, fun t₀ ht x hx => h3 ⟨t₀, ht⟩ x hx⟩
theorem abs : SplittingUnfolding := by
  intro A A₁ _ _ _ _ _ _ _ _ s μ _ μ₁ μ₂ γ T ν ν₁ β₁ φ
  exact SplittingKernelUnfolding.abs' s μ μ₁ μ₂ γ T ν ν₁ β₁ φ
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
open NumberField Matrix MeasureTheory Filter Topology Polynomial
open scoped Pointwise
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
namespace CharpolyIsolation
open AutomorphicRepresentationsGL (GA RP CP rationalToAdelicGL₄ reE coE)
open RankinSelbergTheory (G)
open AdelicSymplecticBasics (Pl)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
theorem cont_ev {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F] (t : F) :
    Continuous fun g : GL (Fin n) F => g.val.charpoly.eval t := by
  simp only [Matrix.eval_charpoly]
  exact Continuous.matrix_det (continuous_const.sub Units.continuous_val)
theorem charpoly_inv_mul_mul {F : Type} [Field F] (u v : GL (Fin n) F) : (u⁻¹ * v * u).val.charpoly = v.val.charpoly := by
  rw [Units.val_mul, Units.val_mul]
  have := Matrix.charpoly_units_conj u⁻¹ v.val
  rwa [← Matrix.coe_units_inv, inv_inv] at this
theorem charpoly_eq_of_conj_mem_nhds {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F] [T2Space F] (ι : K →+* F)
    (c : G K n →* GL (Fin n) F) (hc : Continuous c) (hr : ∀ δ : GL (Fin n) K, (c (rationalToAdelicGL₄ K _ δ)).val = δ.val.map ι)
    (S : Finset (Pl K)) (s : Spl (G K n) (G1 n S)) (γ : SquareMatrix₅ K n) (h : γ.det ≠ 0) (Q : Set (G1 n S))
    (hs : ∀ a, c (s.j a) = 1) (hn : 0 < n) (hQ : IsCompact Q) :
    ∃ V ∈ 𝓝 (s.r (γG γ h)), ∀ (δ : GL (Fin n) K) (x : G K n), ∀ a ∈ Q, ∀ y ∈ V, x⁻¹ * rationalToAdelicGL₄ K _ δ * x = s.j a * y.1 →
      δ.val.charpoly = γ.charpoly := by
  have : LocallyCompactSpace (G K n) := (SimpleTraceFormula.Soft.locallyCompactGroup_adelicGL (K := K) (n := n)).toLocallyCompactSpace
  have : IsTopologicalGroup (G K n) := (SimpleTraceFormula.Soft.locallyCompactGroup_adelicGL (K := K) (n := n)).toIsTopologicalGroup
  have hev : ∀ (δ : GL (Fin n) K) (t : K), (c (rationalToAdelicGL₄ K _ δ)).val.charpoly.eval (ι t) = ι (δ.val.charpoly.eval t) := by
    intro δ t
    rw [hr, Matrix.charpoly_map, Polynomial.eval_map, Polynomial.eval₂_hom]
  have hconj : ∀ x g : G K n, (c (x⁻¹ * g * x)).val.charpoly = (c g).val.charpoly := by
    intro x g
    rw [map_mul, map_mul, map_inv]
    exact charpoly_inv_mul_mul _ _
  have hcr : c (s.r (γG γ h)).1 = c (γG γ h) := by
    show c ((s.j (s.p (γG γ h)))⁻¹ * γG γ h) = _
    rw [map_mul, map_inv, hs, inv_one, one_mul]
  obtain ⟨V₀, hV₀, hVn⟩ := exists_compact_mem_nhds (s.r (γG γ h)).1
  have hQ' : IsCompact ((s.j '' Q) * V₀) := (hQ.image s.cj).mul hV₀
  have hfin := SimpleTraceFormula.AdelicGroupAwayFromS.ap3 (K := K) hn 1 one_pos _ hQ'
  obtain ⟨I, hI₀, hmI⟩ : ∃ I : Set K[X], I.Finite ∧ ∀ (δ : GL (Fin n) K) (x : G K n),
      x⁻¹ * rationalToAdelicGL₄ K _ δ * x ∈ (s.j '' Q) * V₀ → δ.val.charpoly ∈ I :=
    ⟨_, hfin.image Prod.fst, fun δ x hx => ⟨(δ.val.charpoly, (0 : ℤ)), ⟨δ, rfl, x, by simpa using hx⟩, rfl⟩⟩
  have hI : (I \ {γ.charpoly}).Finite := hI₀.subset Set.sdiff_subset
  have ex : ∀ P : K[X], ∃ t, P ≠ γ.charpoly → P.eval t ≠ γ.charpoly.eval t := by
    intro P
    by_contra hc'
    push Not at hc'
    obtain ⟨hP, -⟩ := (hc' 0)
    exact hP (Polynomial.funext fun t => (hc' t).2)
  choose t ht using ex
  refine ⟨{y | y.1 ∈ V₀ ∧ ∀ P ∈ I \ {γ.charpoly}, (c y.1).val.charpoly.eval (ι (t P)) ≠ ι (P.eval (t P))}, ?_, ?_⟩
  · have h1 : ∀ᶠ y in 𝓝 (s.r (γG γ h)), y.1 ∈ V₀ := continuous_subtype_val.continuousAt hVn
    have h2 := (eventually_all_finite hI (l := 𝓝 (s.r (γG γ h)))
      (p := fun P y => (c y.1).val.charpoly.eval (ι (t P)) ≠ ι (P.eval (t P)))).2 ?_
    · exact h1.and h2
    · intro P hP
      have ho : IsOpen {y : s.p.ker | (c y.1).val.charpoly.eval (ι (t P)) ≠ ι (P.eval (t P))} :=
        isOpen_ne_fun ((cont_ev (ι (t P))).comp (hc.comp continuous_subtype_val)) continuous_const
      refine ho.mem_nhds ?_
      show (c (s.r (γG γ h)).1).val.charpoly.eval (ι (t P)) ≠ _
      rw [hcr]
      have := hev (GeneralLinearGroup.mkOfDetNeZero γ h) (t P)
      have e2 : (GeneralLinearGroup.mkOfDetNeZero γ h).val = γ := rfl
      rw [e2] at this
      show (c (rationalToAdelicGL₄ K _ (GeneralLinearGroup.mkOfDetNeZero γ h))).val.charpoly.eval (ι (t P)) ≠ _
      rw [this]
      exact fun e => ht P hP.2 (ι.injective e).symm
  · rintro δ x a ha y ⟨hy0, hy⟩ e
    by_contra hne
    have hmem : δ.val.charpoly ∈ I := hmI δ x (by
      rw [e]
      exact Set.mul_mem_mul ⟨a, ha, rfl⟩ hy0)
    refine hy _ ⟨hmem, hne⟩ ?_
    have e3 : c y.1 = c (x⁻¹ * rationalToAdelicGL₄ K _ δ * x) := by rw [e, map_mul, hs, one_mul]
    rw [e3, hconj, hev]
theorem dis : IsolationOfCharpoly := by
  intro K _ _ n S s γ h Q hs hn hQ
  obtain ⟨w⟩ : Nonempty (InfinitePlace K) := inferInstance
  rcases w.isReal_or_isComplex with hw | hw
  · refine charpoly_eq_of_conj_mem_nhds (reE ⟨w, hw⟩)
      (((Pi.evalMonoidHom _ (⟨w, hw⟩ : RP K)).comp (MonoidHom.fst _ _)).comp (MonoidHom.fst _ _))
      ((continuous_apply _).comp (continuous_fst.comp continuous_fst)) (fun δ => rfl) S s γ h Q (fun a => ?_) hn hQ
    show (s.j a).1.1 _ = 1
    rw [((hs.2 a).1)]; rfl
  · refine charpoly_eq_of_conj_mem_nhds (coE ⟨w, hw⟩)
      (((Pi.evalMonoidHom _ (⟨w, hw⟩ : CP K)).comp (MonoidHom.snd _ _)).comp (MonoidHom.fst _ _))
      ((continuous_apply _).comp (continuous_snd.comp continuous_fst)) (fun δ => rfl) S s γ h Q (fun a => ?_) hn hQ
    show (s.j a).1.2 _ = 1
    rw [((hs.2 a).1)]; rfl
end CharpolyIsolation
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
section
noncomputable section
namespace CyclicBaseChange.E.GlobalOrbitalSplitting
theorem lim : ApproximateIdentityLimit := CharpolyIsolation.lim
theorem dis : IsolationOfCharpoly := CharpolyIsolation.dis
end CyclicBaseChange.E.GlobalOrbitalSplitting
end
end
