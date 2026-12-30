import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Statement
open NumberField IsDedekindDomain MeasureTheory Matrix Complex Filter Topology
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace IsobaricSumTheory
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk
open AutomorphicRepresentation (HasLeviBlocks rho prods)
open AutomorphicRepComparison (Fa HasAdelicLeviComponent)
open RamanujanSelberg (Pl)
open SymplecticTransfer (rt)
open RankinSelbergTheory (G ArchimedeanGL₃ GF)
open LocalHarmonicAnalysis.FlathNumberField (AdeleRingProduct jG tG aT)
open AutomorphicRepComparison (Fin' Pre IsCapelliFinite Mod IsAdelicLieCompactSubmodule IsIrreducibleAdelicSubquotient IsRep IsAdelicSubquotientIso HasSubquotientSatakeParameter InIndI AtI hk)
open LocalHarmonicAnalysis.NumberFieldFlath (ArchimedeanMaximalCompactGL)
section defs
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def HasKTypesIn (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) (f : Fa K n) : Prop := ∀ a, (fun κ : StandardMaximalCompactAdelic K n => f (a * κ.1)) ∈ T
structure GoodT (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) : Prop where
  fd : FiniteDimensional ℂ T
  cont : ∀ F ∈ T, Continuous F
  left : ∀ F ∈ T, ∀ k, (fun κ => F (k * κ)) ∈ T
  right : ∀ F ∈ T, ∀ k, (fun κ => F (κ * k)) ∈ T
def IsSphericalAtPlace (v : Pl K) (f : Fa K n) : Prop := ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) f = f
def IsSphericalKTypeSpace (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) (v : Pl K) : Prop :=
  ∀ F ∈ T, ∀ κ κ' : StandardMaximalCompactAdelic K n, ∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), κ'.1 = κ.1 * finitePlaceEmbeddingGL v k → F κ' = F κ
def PreservesKTypes (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) (o : Oper (G K n)) : Prop := ∀ φ, Continuous φ → HasKTypesIn T φ → HasKTypesIn T (o.act φ)
variable (K n) in
def muG : Measure (G K n) := Measure.haar
def cvK (η φ : Fa K n) (g : G K n) : ℂ := ∫ y, η (y⁻¹ * g) * φ y ∂muG K n
structure Kern (η : Fa K n) : Prop where
  sm : RankinSelbergTheory.Sm η
  lev : ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U η
  cs : HasCompactSupport η
def IsConvolutionOperator (η : Fa K n) (o : Oper (G K n)) : Prop := ∀ φ, IsBorelLocallyBounded φ → o.act φ = cvK η φ
def IsConjInvariant₂ (η : Fa K n) : Prop := ∀ k ∈ StandardMaximalCompactAdelic K n, ∀ g, η (k * g * k⁻¹) = η g
def IsBumpOfMassOne (V : Set (G K n)) (η : Fa K n) : Prop :=
  (∀ g, 0 ≤ (η g).re ∧ (η g).im = 0) ∧ ∫ y, η y⁻¹ ∂muG K n = 1 ∧ ∀ g, η g⁻¹ ≠ 0 → g ∈ V
variable (K n) in
def Acts : Set (Fa K n → Fa K n) := {D | (∃ k ∈ ArchimedeanMaximalCompactGL K n, D = rt ((k, 1) : G K n)) ∨ (∃ h, D = rt ((1, h) : G K n)) ∨
  (∃ w X, D = lieDerivativeAlong (jR w) X) ∨ (∃ w X, D = lieDerivativeAlong (jC w) X) ∨ ∃ w X, D = lieDerivativeAlong ((jC w).comp (RamanujanSelberg.cj n)) X}
variable (K n) in
def SmoothKFiniteSpan : Submodule ℂ (Fa K n) := Submodule.span ℂ {φ | Fin' φ}
variable (K n) in
def SmoothKFiniteActionAlgebra : Subalgebra ℂ (Module.End ℂ (SmoothKFiniteSpan K n)) := Algebra.adjoin ℂ {d | ∃ D ∈ Acts K n, ∀ φ, (d φ).1 = D φ.1}
def IsKTypeProjector (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) (e : Oper (G K n)) : Prop := (∀ φ, IsBorelLocallyBounded φ → HasKTypesIn T (e.act φ)) ∧
  (∀ φ, Continuous φ → HasKTypesIn T φ → e.act φ = φ) ∧ ∀ (k : ℕ) (φ : Fin k → Fa K n),
    (∀ i, Continuous (φ i) ∧ IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) (φ i)) →
    ∃ c : StandardMaximalCompactAdelic K n →₀ ℂ, ∀ i, e.act (φ i) = c.sum fun x z => z • rt x.1 (φ i)
def HasSplitExponentRealPart (π : Cusp K (Fin n)) (x : ℝ) : Prop := (∀ φ ∈ π.fin, ∃ C, ∀ g, ‖φ g‖ ≤ C * Real.exp (x * LogAbsDet g)) ∧
  ∃ s : ℂ, s.re = x ∧ ∀ φ ∈ π.1, HasSplitCentralExponent s φ
variable {r : ℕ} {m : Fin r → ℕ}
def IsContinuousInducedSection (π : ∀ i, Cusp K (Fin (m i))) (t : ℂ) (f : Fa K (∑ i, m i)) : Prop := Continuous f ∧
  (∀ u, HasAdelicLeviComponent u (1 : ∀ i, G K (m i)) → ∀ g, f (u * g) = f g) ∧ ∀ i g,
    (fun h : G K (m i) => exp (-((1 + t) * rho m i * LogAbsDet h)) * f (adelicBlockDiagonal (Pi.mulSingle i h) * g)) ∈ (π i).1
def twH (Hf : G K (∑ i, m i) → Fin r → ℝ) (t : ℂ) (f : Fa K (∑ i, m i)) (g : G K (∑ i, m i)) : ℂ :=
  exp (t * ∑ i, (rho m i * Hf g i : ℝ)) * f g
def BdW (x : Fin r → ℝ) (f : Fa K (∑ i, m i)) : Prop := ∃ C, ∀ p y, ∀ k ∈ StandardMaximalCompactAdelic K _, HasAdelicLeviComponent p y →
  ‖f (p * k)‖ ≤ C * Real.exp (∑ i, x i * LogAbsDet (y i))
def IsSec (π : ∀ i, Cusp K (Fin (m i))) (T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ)) (Hf : G K (∑ i, m i) → Fin r → ℝ) {d : ℕ}
    (sec : ℂ → Vec d →ₗ[ℂ] Fa K (∑ i, m i)) : Prop := (∀ t w, sec t w = twH Hf t (sec 0 w)) ∧
  Function.Injective (sec 0) ∧ ∀ f, (∃ w, sec 0 w = f) ↔ IsContinuousInducedSection π 0 f ∧ HasKTypesIn T f
end defs
section alg
variable {S : Type} [AddCommGroup S] [Module ℂ S]
def Invt (B : Subalgebra ℂ (Module.End ℂ S)) (V : Submodule ℂ S) : Prop := ∀ b ∈ B, ∀ x ∈ V, b x ∈ V
def IsIrreducibleSubquotient₂ (B : Subalgebra ℂ (Module.End ℂ S)) (V₀ V₁ : Submodule ℂ S) : Prop :=
  Invt B V₀ ∧ Invt B V₁ ∧ V₀ < V₁ ∧ ∀ U, Invt B U → V₀ ≤ U → U ≤ V₁ → U = V₀ ∨ U = V₁
def hull (B : Subalgebra ℂ (Module.End ℂ S)) (M : Submodule ℂ S) : Submodule ℂ S :=
  Submodule.span ℂ {y | ∃ b ∈ B, ∃ x ∈ M, y = b x}
structure GoursatData (B : Subalgebra ℂ (Module.End ℂ S)) (E : Module.End ℂ S) (M M' : Submodule ℂ S) : Prop where
  idem : E * E = E
  loc : ∀ (k : ℕ) (x : Fin k → S), ∃ b ∈ B, ∀ i, b (x i) = E (x i)
  fd : FiniteDimensional ℂ M
  fd' : FiniteDimensional ℂ M'
  fix : ∀ x ∈ M, E x = x
  fix' : ∀ x ∈ M', E x = x
  det : ∀ b ∈ B, ∃ (h : ∀ x ∈ M, (E * b) x ∈ M) (h' : ∀ x ∈ M', (E * b) x ∈ M'),
    LinearMap.det ((E * b).restrict h) = LinearMap.det ((E * b).restrict h')
end alg
def GoursatLemma : Prop := ∀ (S : Type) [AddCommGroup S] [Module ℂ S] (B : Subalgebra ℂ (Module.End ℂ S)) (E : Module.End ℂ S)
  (M M' V₀ V₁ : Submodule ℂ S), GoursatData B E M M' → IsIrreducibleSubquotient₂ B V₀ V₁ → (∀ x ∈ V₁, E x ∈ M) → (∃ f ∈ V₁, f ∉ V₀ ∧ E f = f) →
  ∃ (A₀ A₁ : Submodule ℂ S) (T : S →ₗ[ℂ] S), IsIrreducibleSubquotient₂ B A₀ A₁ ∧ A₁ ≤ hull B M' ∧ V₁.map T ⊔ A₀ = A₁ ∧
    ∀ f ∈ V₁, (T f ∈ A₀ ↔ f ∈ V₀) ∧ ∀ b ∈ B, T (b f) - b (T f) ∈ A₀
def ConditionalGoursat : Prop := BrauerNesbitt₂ → GoursatLemma
def Prods : Prop := ∀ (r : ℕ) (H : Fin r → Type) (W : ∀ i, Submodule ℂ (H i → ℂ)), (∀ i, FiniteDimensional ℂ (W i)) →
  FiniteDimensional ℂ (prods fun i => (W i : Set (H i → ℂ))) ∧ ∀ Φ : (∀ i, H i) → ℂ,
    (∀ i y, (fun h => Φ (Function.update y i h)) ∈ W i) → Φ ∈ prods fun i => (W i : Set (H i → ℂ))
def ForallCuspidalData (P : ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, Cusp K (Fin (m i))), Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ) (π : ∀ i, Cusp K (Fin (m i))), (∀ i, 0 < m i) → P K r m π
def Big : Prop := Bas → ForallNumberFieldRank fun K _ _ n => 0 < n → ∀ π : Cusp K (Fin n), (∃ x, HasSplitExponentRealPart π x) ∧
  (∀ φ ∈ π.1, Continuous φ ∧ IsLeftRationalInvariant φ ∧ ∀ g, rt g φ ∈ π.1) ∧
  ∀ T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ), FiniteDimensional ℂ T → ∃ W : Submodule ℂ (Fa K n), FiniteDimensional ℂ W ∧
    (W : Set (Fa K n)) ⊆ π.fin ∧ ∀ φ ∈ π.1, HasKTypesIn T φ → φ ∈ W
def CuspidalIntegralClosure : Prop := Bas → ForallNumberFieldRank fun K _ _ n => 0 < n → ∀ (π : Cusp K (Fin n)) (x : ℝ), HasSplitExponentRealPart π x →
  ∀ (Z : Type) [MeasurableSpace Z] (ν : Measure Z) [SFinite ν] (a : Z → ℂ) (Φ : Z → Fa K n) (C : ℝ), Measurable a →
    Integrable a ν → Measurable (Function.uncurry Φ) →
    (∀ z, a z ≠ 0 → Φ z ∈ π.1 ∧ ∀ g, ‖Φ z g‖ ≤ C * Real.exp (x * LogAbsDet g)) →
    Continuous (fun g => ∫ z, a z * Φ z g ∂ν) → (fun g => ∫ z, a z * Φ z g ∂ν) ∈ π.1
def SmS : Prop := ForallNumberFieldRank fun K _ _ n => (∀ φ : Fa K n, φ ∈ SmoothKFiniteSpan K n ↔ Fin' φ) ∧
  (∀ φ : Fa K n, RankinSelbergTheory.Sm φ → (∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U φ) → Continuous φ ∧
    (Fin' φ ↔ IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) φ)) ∧
  (∀ D ∈ Acts K n, ∃ d : Module.End ℂ (SmoothKFiniteSpan K n), ∀ φ, (d φ).1 = D φ.1) ∧
  (∀ U : Submodule ℂ (Fa K n), IsAdelicLieCompactSubmodule U ↔ ∀ D ∈ Acts K n, ∀ φ ∈ U, D φ ∈ U) ∧
  (∀ U : Submodule ℂ (SmoothKFiniteSpan K n), Invt (SmoothKFiniteActionAlgebra K n) U ↔ IsAdelicLieCompactSubmodule (U.map (SmoothKFiniteSpan K n).subtype)) ∧
  ∀ k ∈ StandardMaximalCompactAdelic K n, ∃ d ∈ SmoothKFiniteActionAlgebra K n, ∀ φ, (d φ).1 = rt k φ.1
def CvK : Prop := OpAlg → SmS → ForallNumberFieldRank fun K _ _ n => (∀ η η' : Fa K n, ∀ c : ℂ, Kern η → Kern η' → Kern (η + η') ∧ Kern (c • η) ∧
    ∀ φ, IsBorelLocallyBounded φ → cvK (η + η') φ = cvK η φ + cvK η' φ ∧ cvK (c • η) φ = c • cvK η φ) ∧
  ∀ η : Fa K n, Kern η → (∀ D ∈ Acts K n, Kern (D η) ∧ ∀ φ, IsBorelLocallyBounded φ → D (cvK η φ) = cvK (D η) φ) ∧
    ∀ φ, IsBorelLocallyBounded φ → RankinSelbergTheory.Sm (cvK η φ) ∧ ∃ U : Subgroup (GF K n), IsOpen (U : Set (GF K n)) ∧ RankinSelbergTheory.Fix U (cvK η φ)
def Words : Prop := ForallNumberFieldRank fun K _ _ n => ∀ b ∈ SmoothKFiniteActionAlgebra K n, ∀ η : Fa K n, Kern η → ∃ η', Kern η' ∧
  ∀ φ (f : SmoothKFiniteSpan K n), IsBorelLocallyBounded φ → f.1 = cvK η φ → (b f).1 = cvK η' φ
def Words' : Prop := OpAlg → SmS → CvK → Words
def Bump : Prop := SmS → ForallNumberFieldRank fun K _ _ n => ∀ V ∈ 𝓝 (1 : G K n), ∃ η : Fa K n, Kern η ∧ IsConjInvariant₂ η ∧ IsBumpOfMassOne V η
def Kop : Prop := Bas → OpAlg → SmS → ForallNumberFieldRank fun K _ _ n => ∀ η : Fa K n, Kern η → ∃ o, IsConvolutionOperator η o ∧ o.IsSmoothingOrderZero ∧
  (IsConjInvariant₂ η → ∀ T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ), FiniteDimensional ℂ T → PreservesKTypes T o) ∧
  ∀ φ, IsBorelLocallyBounded φ → (IsLeftRationalInvariant φ → IsLeftRationalInvariant (cvK η φ)) ∧ ∀ (C : ℝ) (N : ℕ), (∀ g, ‖φ g‖ ≤ C * Hgt g ^ N) →
    ∃ C' : ℝ, ∀ g, ‖cvK η φ g‖ ≤ C' * Hgt g ^ N
def Appr : Prop := OpAlg → SmS → ForallNumberFieldRank fun K _ _ n => ∀ (d : ℕ) (s : Vec d →ₗ[ℂ] Fa K n), Function.Injective s →
  (∀ w, Continuous (s w)) → ∃ V ∈ 𝓝 (1 : G K n), ∀ η (A : Vec d →L[ℂ] Vec d), Kern η → IsBumpOfMassOne V η →
    (∀ w, cvK η (s w) = s (A w)) → Function.Bijective A
def Proj : Prop := Bas → OpAlg → ForallNumberFieldRank fun K _ _ n => ∀ T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ), GoodT T → ∃ e, IsKTypeProjector T e
def ExistsKTypeSpace : Prop := Bas → ForallNumberFieldRank fun K _ _ n => (∀ f : Fa K n, Continuous f → IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) f →
    ∃ T, GoodT T ∧ HasKTypesIn T f ∧ ∀ v, IsSphericalAtPlace v f → IsSphericalKTypeSpace T v) ∧
  (∀ (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) f, FiniteDimensional ℂ T → HasKTypesIn T f → IsRightTranslationFinite (StandardMaximalCompactAdelic K n : Set (G K n)) f ∧
    ∀ v, IsSphericalKTypeSpace T v → IsSphericalAtPlace v f) ∧
  ∀ (f : Fa K n) (U : Subgroup (GF K n)), IsOpen (U : Set (GF K n)) → RankinSelbergTheory.Fix U f → ∃ v, IsSphericalAtPlace v f
def HeckeOperatorOnKTypes : Prop := ForallNumberFieldRank fun K _ _ n => ∀ (T : Submodule ℂ (StandardMaximalCompactAdelic K n → ℂ)) (v : Pl K), GoodT T → IsSphericalKTypeSpace T v →
  ∀ f, SymplecticTransfer.IsHecke v f → ∃ o : Oper (G K n), PreservesKTypes T o ∧
    ∀ φ g, o.act φ g = ∫ y, f y * φ (g * finitePlaceEmbeddingGL v y) ∂SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (AdelicSymplecticBasics.Fv K v)))
def CapelliInActionAlgebra : Prop := SmS → ForallNumberFieldRank fun K _ _ n => AtI (K := K) (n := n) fun _ _ j => ∀ u, ∃ z ∈ SmoothKFiniteActionAlgebra K n,
  (∀ φ, (z φ).1 = RamanujanSelberg.capelli j u φ.1) ∧ ∀ b ∈ SmoothKFiniteActionAlgebra K n, z * b = b * z
def Ext : Prop := Bas → Lev → ForallNumberFieldBlockSizes fun K _ _ r m => ∀ B : (∀ i, G K (m i)) → StandardMaximalCompactAdelic K (∑ i, m i) → ℂ,
  Continuous (Function.uncurry B) → (∀ (κ : StandardMaximalCompactAdelic K _) l y k, HasAdelicLeviComponent κ.1 l → B (y * l) k = B y (κ * k)) →
  ∃ f : Fa K (∑ i, m i), Continuous f ∧ ∀ p y (k : StandardMaximalCompactAdelic K _), HasAdelicLeviComponent p y → f (p * k.1) = B y k
def KTypeSectionsFinite : Prop := ForallCuspidalData fun K _ _ r m π => ∀ T : Submodule ℂ (StandardMaximalCompactAdelic K (∑ i, m i) → ℂ), FiniteDimensional ℂ T →
  (∃ U : Submodule ℂ (Fa K (∑ i, m i)), FiniteDimensional ℂ U ∧ ∀ f, IsContinuousInducedSection π 0 f → HasKTypesIn T f → f ∈ U) ∧
  ∀ f, IsContinuousInducedSection π 0 f → HasKTypesIn T f → (∀ k ∈ StandardMaximalCompactAdelic K _, ∃ Φ ∈ prods fun i => (π i).fin, ∀ p y, HasAdelicLeviComponent p y →
      f (p * k) = (∏ i, abI (adelicDet (y i)) ^ rho m i : ℝ) * Φ y) ∧
    ((∀ F ∈ T, Continuous F) → ∀ x : Fin r → ℝ, (∀ i, HasSplitExponentRealPart (π i) (x i)) → BdW (fun i => x i + rho m i) f)
def KTypeSectionsFiniteOfInputs : Prop := Bas → Lev → Big → Prods → KTypeSectionsFinite
def WInd : Prop := ForallCuspidalData fun K _ _ r m π => ∀ f, InIndI π f → IsContinuousInducedSection π 0 f
def InducedSectionsContinuousOfInputs : Prop := Bas → Lev → Big → SmS → WInd
def InducedSectionStability : Prop := ForallCuspidalData fun K _ _ r m π => ∀ Hf, IsIwasawaLogHeight m Hf → ∀ t f, IsContinuousInducedSection π t f →
  (∀ t', IsContinuousInducedSection π (t + t') (twH Hf t' f)) ∧ ∀ x : Fin r → ℝ, (∀ i, HasSplitExponentRealPart (π i) (x i)) → BdW (fun i => x i + (1 + t.re) * rho m i) f →
    ∀ o : Oper (G K _), IsContinuousInducedSection π t (o.act f)
def InducedSectionStabilityOfInputs : Prop := Bas → OpAlg → Lev → CuspidalIntegralClosure → InducedSectionStability
def FlatSectionsExistence : Prop := ForallCuspidalData fun K _ _ r m π => ∀ T Hf, GoodT T → IsIwasawaLogHeight m Hf → (∃ (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] _), IsSec π T Hf sec) ∧
  ∀ (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] _), IsSec π T Hf sec → ∃ c x, SecD m sec c x
def FlatSectionsExistenceOfInputs : Prop := Bas → Lev → Big → KTypeSectionsFinite → InducedSectionStability → FlatSectionsExistence
def FlatSectionsContinuity : Prop := ForallCuspidalData fun K _ _ r m π => ∀ T Hf (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] _), GoodT T → IsIwasawaLogHeight m Hf → IsSec π T Hf sec →
  (∀ t w, Continuous (sec t w) ∧ HasKTypesIn T (sec t w)) ∧ (∀ t, Function.Injective (sec t)) ∧ ∀ o, PreservesKTypes T o → ∃ A, Pres sec o A
def FlatSectionsContinuityOfInputs : Prop := Bas → OpAlg → Lev → Big → KTypeSectionsFinite → InducedSectionStability → FlatSectionsContinuity
def FlatSectionsOperators : Prop := ForallCuspidalData fun K _ _ r m π => ∀ T Hf (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] _), GoodT T → IsIwasawaLogHeight m Hf → IsSec π T Hf sec →
  (∀ t₀, ∃ η o A, Kern η ∧ IsConvolutionOperator η o ∧ o.IsSmoothingOrderZero ∧ Pres sec o A ∧ Function.Bijective (A t₀)) ∧ ∀ v, IsSphericalKTypeSpace T v → HeckePreservesFamily sec v
def FlatSectionsOperatorsOfInputs : Prop := Bas → OpAlg → SmS → FlatSectionsContinuity → Bump → Kop → Appr → HeckeOperatorOnKTypes → ExistsKTypeSpace → FlatSectionsOperators
def Pack : Prop := ForallCuspidalData fun K _ _ r m π => 0 < ∑ i, m i → ∀ T v, GoodT T → IsSphericalKTypeSpace T v →
  ∃ (E : Module.End ℂ (SmoothKFiniteSpan K (∑ i, m i))) (M M' : Submodule ℂ (SmoothKFiniteSpan K (∑ i, m i))), GoursatData (SmoothKFiniteActionAlgebra K _) E M M' ∧
    (∀ f, HasKTypesIn T (E f).1 ∧ (HasKTypesIn T f.1 → E f = f) ∧ (IsContinuousInducedSection π 0 f.1 → HasKTypesIn T f.1 → f ∈ M)) ∧
    ∀ φ ∈ hull (SmoothKFiniteActionAlgebra K _) M', IsLeftRationalInvariant φ.1 ∧ Mod φ.1
def Pack' : Prop := Bas → OpAlg → Lev → Hex → Core → SmS → CvK → Words → Kop → Proj → ExistsKTypeSpace → FlatSectionsExistence → FlatSectionsContinuity → FlatSectionsOperators → Pack
def InducedConstituentsAutomorphic : Prop := ForallCuspidalData fun K _ _ r m π => ∀ V₀ V₁, IsIrreducibleAdelicSubquotient V₀ V₁ → (∀ f ∈ V₁, InIndI π f) → ∃ W V, IsRep W V ∧ IsAdelicSubquotientIso V₀ V₁ W V
def InducedConstituentsOfInputs : Prop := Bas → SmS → ExistsKTypeSpace → CapelliInActionAlgebra → GoursatLemma → WInd → Pack → InducedConstituentsAutomorphic
def IndS : Prop := ForallCuspidalData fun K _ _ r m π => (∃ I : Submodule ℂ (Fa K (∑ i, m i)), (∀ f, f ∈ I ↔ InIndI π f) ∧ IsAdelicLieCompactSubmodule I) ∧
  ∀ T f, GoodT T → IsContinuousInducedSection π 0 f → HasKTypesIn T f → InIndI π f
def InducedModuleOfInputs : Prop := Bas → OpAlg → Lev → Hex → Big → SmS → CvK → Kop → ExistsKTypeSpace → KTypeSectionsFinite → WInd → InducedSectionStability → FlatSectionsExistence → FlatSectionsOperators → IndS
def Sect : Prop := ForallCuspidalData fun K _ _ r m π => ∃ f T, f ≠ 0 ∧ GoodT T ∧ IsContinuousInducedSection π 0 f ∧ HasKTypesIn T f ∧
  ∀ v, (∀ i, ((π i).loc v).Sph) → IsSphericalAtPlace v f
def Sect' : Prop := Bas → Lev → Big → Ext → ExistsKTypeSpace → Sect
def LocalHeckeAction₂ : Prop := ForallNumberFieldBlockSizes fun K _ _ r m => ∀ (v : Pl K) ϖ (a : Fin r → Multiset ℂ)
  (Φ : GL (Fin (∑ i, m i)) (AdelicSymplecticBasics.Fv K v) → ℂ) (φ : (∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)) → ℂ), RamanujanSelberg.Unif v ϖ →
  (∀ i, (a i).card = m i) → (∀ g, ∀ k ∈ RamanujanSelberg.KO v _, Φ (g * k) = Φ g) →
  (∀ p l, HasLeviBlocks p l → Φ p = (∏ i, ‖(l i).val.det‖ ^ rho m i : ℝ) * φ l) →
  (∀ j l, ∀ i ≤ m j, ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v (m j)) ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin (m j)) _) : _ ⧸ RamanujanSelberg.KO v (m j)),
    φ (l * Pi.mulSingle j h.out) = (√(RamanujanSelberg.q v) : ℂ) ^ (i * (m j - i)) * (a j).esymm i * φ l) →
  ∀ i ≤ ∑ i, m i, ∀ g, ∑ᶠ h ∈ MulAction.orbit (RamanujanSelberg.KO v (∑ i, m i)) ((RamanujanSelberg.blockScalarDiagonal i ϖ : GL (Fin (∑ i, m i)) _) : _ ⧸ RamanujanSelberg.KO v (∑ i, m i)),
    Φ (g * h.out) = (√(RamanujanSelberg.q v) : ℂ) ^ (i * (∑ i, m i - i)) * (∑ j, a j).esymm i * Φ g
def InducedHeckeEigenvalues : Prop := ForallCuspidalData fun K _ _ r m π => ∀ v, (∀ i, ((π i).loc v).Sph) → (∑ i, RamanujanSelberg.satR (π i) v).card = ∑ i, m i ∧
  ∀ f, InIndI π f → IsSphericalAtPlace v f → ∀ ϖ, RamanujanSelberg.Unif v ϖ → ∀ i ≤ ∑ i, m i,
    hk v (RamanujanSelberg.blockScalarDiagonal i ϖ) f = ((√(RamanujanSelberg.q v) : ℂ) ^ (i * (∑ i, m i - i)) * (∑ j, RamanujanSelberg.satR (π j) v).esymm i) • f
def InducedHeckeEigenvaluesOfBasics : Prop := Bas → Lev → Big → LocalHeckeAction₂ → InducedHeckeEigenvalues
def Fin2 : Prop := InducedConstituentsAutomorphic → IndS → Sect → InducedHeckeEigenvalues → KTypeSectionsFinite → WInd → AutomorphicRepComparison.A2I ∧ AutomorphicRepComparison.InducedModuleAdmissible
def InducedInfinitesimalCharacter : Prop := ForallCuspidalData fun K _ _ r m π => ∀ f, InIndI π f → ∀ τ, RamanujanSelberg.HasInfCharProductModel τ f (∑ i, (π i).inf τ)
def InducedInfCharacterOfBasics : Prop := Bas → Lev → Big → SmS → IndS → InducedInfinitesimalCharacter
end IsobaricSumTheory
end
