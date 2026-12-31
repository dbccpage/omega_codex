import Gln.Functoriality.Statements.AutomorphicForms.EisensteinSeries.Defs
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
def ForallNumberFieldRank (P : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), P K n
def ForallNumberFieldBlockSizes (P : ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ), Prop) : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (r : ℕ) (m : Fin r → ℕ), (∀ i, 0 < m i) → P K r m
def OpAlg : Prop := ForallNumberFieldRank fun K _ _ n => (∀ φ : Fa K n, Continuous φ → IsBorelLocallyBounded φ) ∧
  (∀ (φ ψ : Fa K n) (c : ℂ) (x : G K n), IsBorelLocallyBounded φ → IsBorelLocallyBounded ψ → IsBorelLocallyBounded (φ + ψ) ∧ IsBorelLocallyBounded (c • φ) ∧ IsBorelLocallyBounded (rt x φ) ∧ IsBorelLocallyBounded fun g => φ (x * g)) ∧
  (∀ (o : Oper (G K n)) φ, (IsBorelLocallyBounded φ → IsBorelLocallyBounded (o.act φ)) ∧ (Continuous φ → Continuous (o.act φ)) ∧ (∀ c : ℂ, o.act (c • φ) = c • o.act φ) ∧
    (∀ ψ, IsBorelLocallyBounded φ → IsBorelLocallyBounded ψ → o.act (φ + ψ) = o.act φ + o.act ψ) ∧
    ∀ g, IsBorelLocallyBounded φ → (letI := o.ms; Integrable (fun z => o.a z * φ (g * o.j z)) o.ν)) ∧
  (∀ o : Oper (G K n), ∃ b : ℝ, 0 ≤ b ∧ ∀ φ g s, (∀ x ∈ o.C, ‖φ (g * x)‖ ≤ s) → 0 ≤ s → ‖o.act φ g‖ ≤ b * s) ∧
  (∀ x : G K n, ∃ o : Oper (G K n), ∀ φ, o.act φ = rt x φ) ∧
  ∀ (o o' : Oper (G K n)) (c : ℂ), (∃ p : Oper (G K n), ∀ φ, IsBorelLocallyBounded φ → p.act φ = o.act (o'.act φ)) ∧
    (∃ p : Oper (G K n), ∀ φ, IsBorelLocallyBounded φ → p.act φ = o.act φ + o'.act φ) ∧ ∃ p : Oper (G K n), ∀ φ, p.act φ = c • o.act φ
def Bas : Prop := ForallNumberFieldRank fun K _ _ n => Continuous (LogAbsDet : G K n → ℝ) ∧ (∀ a b : G K n, LogAbsDet (a * b) = LogAbsDet a + LogAbsDet b) ∧
  (∀ γ, LogAbsDet (rationalToAdelicGL₄ K (Fin n) γ) = 0) ∧ (∀ k ∈ StandardMaximalCompactAdelic K n, LogAbsDet k = 0) ∧ (∀ τ, LogAbsDet (splitTorusElement τ : G K n) = dK K * ∑ a, τ a) ∧
  (∀ τ, (aSc τ : G K n) = splitTorusElement fun _ => τ) ∧ (∀ τ τ', (splitTorusElement (τ + τ') : G K n) = splitTorusElement τ * splitTorusElement τ') ∧ Continuous (splitTorusElement : _ → G K n) ∧
  (∀ τ (g : G K n), aSc τ * g = g * aSc τ) ∧ (∀ j (x : RamanujanSelberg.Blk n j → AdeleRingProduct K), LogAbsDet (adelicUnipotent x) = 0) ∧
  (∀ j (x y : RamanujanSelberg.Blk n j → AdeleRingProduct K), adelicUnipotent (x + y) = adelicUnipotent x * adelicUnipotent y) ∧ (∀ j, Continuous (adelicUnipotent : (RamanujanSelberg.Blk n j → AdeleRingProduct K) → G K n)) ∧
  IsCompact (StandardMaximalCompactAdelic K n : Set (G K n)) ∧ (∀ g : G K n, g ∈ StandardMaximalCompactAdelic K n ↔ jG g ∈ LocalHarmonicAnalysis.FlathNumberField.AdelicMaximalCompact₂ K (Fin n)) ∧
  Continuous (Hgt : G K n → ℝ) ∧ (∀ g : G K n, 1 ≤ Hgt g ∧ Hgt g⁻¹ = Hgt g) ∧ (∀ a b : G K n, Hgt (a * b) ≤ Hgt a * Hgt b) ∧
  (∃ C e : ℝ, 0 ≤ e ∧ ∀ g : G K n, |LogAbsDet g| ≤ C + e * Real.log (Hgt g)) ∧
  ∀ g : G K n, ∃ (C : ℝ) (N : ℕ), ∀ h : ArchimedeanGL₃ K n, Hgt (g * (h, 1)) ≤ C * ArchimedeanWhittakerTheory.ht h ^ N
def Wt1 : Prop := Bas → ForallNumberFieldRank fun K _ _ n => Measurable (omg : G K n → ℝ) ∧ (∀ g : G K n, 1 ≤ omg g ∧
    ∀ τ (γ : GL (Fin n) K), omg g ≤ Hgt (aSc τ * rationalToAdelicGL₄ K (Fin n) γ * g : G K n) ∧ omg (aSc τ * rationalToAdelicGL₄ K (Fin n) γ * g : G K n) = omg g) ∧
  (∀ g y : G K n, omg (g * y) ≤ omg g * Hgt y) ∧ ∀ c r, Measurable (heightWeight₂ c r : G K n → ℝ) ∧ (∀ g : G K n, 0 < heightWeight₂ c r g) ∧
    (∀ γ (g : G K n), heightWeight₂ c r (rationalToAdelicGL₄ K _ γ * g) = heightWeight₂ c r g) ∧
    (∀ τ (g : G K n), heightWeight₂ c r (aSc τ * g) = Real.exp (c * (dK K * n * τ)) * heightWeight₂ c r g) ∧
    (∀ Q : Set (G K n), IsCompact Q → ∃ C, ∀ g, ∀ y ∈ Q, heightWeight₂ c r (g * y) ≤ C * heightWeight₂ c r g) ∧
    (∀ Q : Set (G K n), IsCompact Q → ∃ C, ∀ g ∈ Q, heightWeight₂ c r g ≤ C) ∧
    (∃ (C : ℝ) (N : ℕ), ∀ g : G K n, heightWeight₂ c r g ≤ C * Hgt g ^ N) ∧ (∀ r' ≥ r, ∀ g : G K n, heightWeight₂ c r g ≤ heightWeight₂ c r' g)
def ModerateGrowthMemWeightedSpace : Prop := Bas → Wt1 → ForallNumberFieldRank fun K _ _ n => ∀ (c : ℂ) (N : ℕ), ∃ r : ℕ, ∀ φ : Fa K n, Measurable φ → IsLeftRationalInvariant φ → HasSplitCentralExponent c φ →
  (∃ C : ℝ, ∀ g, ‖φ g‖ ≤ C * Hgt g ^ N) → MemWeightedSpace (heightWeight₂ c.re r) φ
def Sieg : Prop := Bas → ForallNumberFieldRank fun K _ _ n => 0 < n → (∃ Ω Ck c, IsSiegelDatum Ω Ck ∧ ∀ g : G K n, ∃ γ τ, Sie Ω Ck c (rationalToAdelicGL₄ K _ γ * g) τ) ∧
  ∀ (Ω Ck : Set (G K n)) c, IsSiegelDatum Ω Ck → ∀ T, (∀ j, MeasurableSet (Deep Ω Ck c j T)) ∧
    ∃ C, IsCompact C ∧ ∀ y τ, Sie Ω Ck c y τ → (∀ j, 0 < j → j < n → ¬ Gap j τ T) → normOneProjection y ∈ C
def WeightBoundOnSiegelSet : Prop := Bas → Wt1 → ForallNumberFieldRank fun K _ _ n => ∀ (Ω Ck Q : Set (G K n)) c j, IsSiegelDatum Ω Ck → IsCompact Q → 0 < j → j < n →
  ∃ C : ℝ, 1 ≤ C ∧ ∀ σ ≥ (0 : ℝ), ∀ y ∈ Deep Ω Ck c j σ, ∀ q ∈ Q, omg (q * aSh j σ * y) ≤ C * Real.exp (-σ) * omg y
def CTe : Prop := Bas → ForallNumberFieldRank fun K _ _ n => ∀ j, Nonempty (ConstantTermMeasure K n j)
def Dec : Prop := Bas → ForallNumberFieldRank fun K _ _ n => ∀ (Ω Ck Q : Set (G K n)) c j, IsSiegelDatum Ω Ck → IsCompact Q → ∀ V ∈ 𝓝 (1 : G K n),
  ∃ (T : ℝ) (q : G K n → GL (Fin n) K), Measurable (fun g => rationalToAdelicGL₄ K _ (q g)) ∧ ∀ x : RamanujanSelberg.Blk n j → AdeleRingProduct K, adelicUnipotent x ∈ Q →
    ∀ y ∈ Deep Ω Ck c j T, y⁻¹ * (rationalToAdelicGL₄ K _ (q (adelicUnipotent x)) * adelicUnipotent x) * y ∈ V
def SplitTorusIdeleDecomposition : Prop := Bas → ForallNumberFieldRank fun K _ _ n => ∀ (v : Pl K) j, ∃ (Q : Set (G K n)) (κ B : ℝ), IsCompact Q ∧ 0 < κ ∧ ∀ l : ℕ,
  ∃ (q : Kˣ) (σ : ℝ), ∃ y ∈ Q, (diagonalUniformizerElement j v ^ l)⁻¹ = rationalToAdelicGL₄ K _ (diagOnesScalar j q) * y * aSh j σ ∧ |σ - l * κ| ≤ B
def HeckeRecursionConstantTerm : Prop := Bas → OpAlg → ForallNumberFieldRank fun K _ _ n => ∀ (v : Pl K) j, 0 < j → j < n → ∀ M : ConstantTermMeasure K n j,
  ∃ (D : ℕ) (f : Fin D → GL (Fin n) (AdelicSymplecticBasics.Fv K v) → ℂ) (κ : Fin D → ℂ), (∀ k, SymplecticTransfer.IsHecke v (f k)) ∧
    ∀ φ : Fa K n, IsBorelLocallyBounded φ → IsLeftRationalInvariant φ → (∀ k ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin n), rt (finitePlaceEmbeddingGL v k) φ = φ) → ∀ y : G K n,
      M.ct φ ((diagonalUniformizerElement j v : G K n) ^ D * y) = ∑ k, κ k * M.ct (fun g => ∫ h, f k h * φ (g * finitePlaceEmbeddingGL v h)
        ∂SymplecticTransfer.normalizedHaar _ (SymplecticTransfer.IntegralGLSubgroup v (Fin n) : Set (GL (Fin n) (AdelicSymplecticBasics.Fv K v)))) ((diagonalUniformizerElement j v : G K n) ^ (k : ℕ) * y)
def Rec : Prop := ForallNumberFieldRank fun K _ _ n => ∀ (v : Pl K) j, 0 < j → j < n → ∀ (M : ConstantTermMeasure K n j) (d : ℕ)
  (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) (c : ℂ) (R : ℝ), HeckePreservesFamily sec v → ∃ (D : ℕ) (B : ℝ) (a : ℕ → Fin D → ℂ → Vec d →L[ℂ] Vec d),
    1 ≤ B ∧ (∀ l k, Differentiable ℂ (a l k) ∧ ∀ t, ‖t‖ ≤ R → ‖a l k t‖ ≤ B ^ l) ∧
    ∀ l t ψ, Sol sec c t ψ → ∀ w y, M.ct (ψ w) y = ∑ k, M.ct (ψ (a l k t w)) (diagonalUniformizerElement j v ^ (k : ℕ) * (diagonalUniformizerElement j v ^ l)⁻¹ * y)
def RecursionOfHeckeRecursion : Prop := OpAlg → HeckeRecursionConstantTerm → Bas → Rec
def ParametrixRecursionTerm : Prop := ForallNumberFieldRank fun K _ _ n => ∀ (v : Pl K) j, 0 < j → j < n → ∀ (M : ConstantTermMeasure K n j) (Ω Ck : Set (G K n)) c₀ (c B : ℝ),
  IsSiegelDatum Ω Ck → 1 ≤ B → ∃ r₁ : ℕ, ∀ r ≥ r₁, ∀ (D : ℕ), ∀ δ > (0 : ℝ), ∃ (l : ℕ) (T : ℝ), ∀ k < D,
    ∃ (L : Fa K n → Fa K n) (ε : ℝ), IsWeightedOperator (heightWeight₂ c r) (Deep Ω Ck c₀ j T) L ε ∧ ε * B ^ l ≤ δ ∧
      ∀ φ, IsBorelLocallyBounded φ → IsLeftRationalInvariant φ → ∀ y, L φ y = M.ct φ (diagonalUniformizerElement j v ^ k * (diagonalUniformizerElement j v ^ l)⁻¹ * y)
def ParametrixRecursionTermOfInputs : Prop := Bas → Wt1 → WeightBoundOnSiegelSet → SplitTorusIdeleDecomposition → ParametrixRecursionTerm
def ParametrixCuspidalPart : Prop := ForallNumberFieldRank fun K _ _ n => ∀ j (M : ConstantTermMeasure K n j) (Ω Ck : Set (G K n)) c₀ (c : ℝ) (r : ℕ) (o : Oper (G K n)),
  IsSiegelDatum Ω Ck → o.IsSmoothingOrderZero → ∀ ε > (0 : ℝ), ∃ (T : ℝ) (L : Fa K n → Fa K n), IsWeightedOperator (heightWeight₂ c r) (Deep Ω Ck c₀ j T) L ε ∧
    ∀ φ, IsBorelLocallyBounded φ → IsLeftRationalInvariant φ → ∀ y, L φ y = o.act φ y - M.ct (o.act φ) y
def ParametrixCuspidalPartOfInputs : Prop := Bas → OpAlg → Wt1 → Dec → ParametrixCuspidalPart
def SiegelParametrix : Prop := ForallNumberFieldRank fun K _ _ n => ∀ (v : Pl K) j, 0 < j → j < n → ∀ (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) (c : ℂ)
  (Ω Ck : Set (G K n)) c₀ (R : ℝ), IsSiegelDatum Ω Ck → HeckePreservesFamily sec v → HasSmoothingBijectiveOperator sec → ∃ r₁ : ℕ, ∀ r ≥ r₁, ∀ t₀, ‖t₀‖ < R → ∀ δ > (0 : ℝ),
    ∃ T, HasLocalParametrix (Sol sec c) (heightWeight₂ c.re r) t₀ (Deep Ω Ck c₀ j T) δ
def SiegelParametrixOfInputs : Prop := OpAlg → CTe → Bas → Rec → ParametrixRecursionTerm → ParametrixCuspidalPart → SiegelParametrix
def CompactPartParametrix : Prop := Bas → OpAlg → Wt1 → ForallNumberFieldRank fun K _ _ n => 0 < n → ∀ (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) (c : ℂ) (r : ℕ)
  (C : Set (G K n)), IsCompact C → HasSmoothingBijectiveOperator sec → ∀ t₀, ∀ δ > (0 : ℝ), HasLocalParametrix (Sol sec c) (heightWeight₂ c.re r) t₀ {y | normOneProjection y ∈ C} δ
def Glue : Prop := ForallNumberFieldRank fun K _ _ n => ∀ (d : ℕ) (S : ℂ → (Vec d →ₗ[ℂ] Fa K n) → Prop) (wt : G K n → ℝ) (t₀ : ℂ) (k : ℕ)
  (P : Fin k → Set (G K n)) (δ : Fin k → ℝ), (∀ t ψ, S t ψ → ∀ w, IsLeftRationalInvariant (ψ w)) → (∀ g, 0 < wt g) →
  (∀ γ g, wt (rationalToAdelicGL₄ K _ γ * g) = wt g) → (∀ i, MeasurableSet (P i)) → (∀ g, ∃ γ i, rationalToAdelicGL₄ K _ γ * g ∈ P i) →
  (∀ i, HasLocalParametrix S wt t₀ (P i) (δ i)) → HasLocalParametrix S wt t₀ Set.univ (∑ i, δ i)
def NormOneProjectionMeasurable : Prop := ForallNumberFieldRank fun K _ _ n => 0 < n → ∀ (v : Pl K) (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) (c : ℂ) (R : ℝ),
  HeckePreservesFamily sec v → HasSmoothingBijectiveOperator sec → ∃ r₁ : ℕ, ∀ r ≥ r₁, ∀ t₀, ‖t₀‖ < R → HasLocalParametrix (Sol sec c) (heightWeight₂ c.re r) t₀ Set.univ (1 / 2)
def CosetSumConvergenceOfInputs : Prop := Bas → Wt1 → Sieg → SiegelParametrix → CompactPartParametrix → OpAlg → Glue → NormOneProjectionMeasurable
def SolutionFamilyAtZero : Prop := ForallNumberFieldRank fun K _ _ n => ∀ (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) (c : ℂ) (wt : G K n → ℝ) (R : ℝ) (V : Set ℂ),
  Measurable wt → (∀ g, 0 < wt g) → (∀ Q, IsCompact Q → ∃ C, ∀ g ∈ Q, wt g ≤ C) → 0 < R →
  (∀ t₀, ‖t₀‖ < R → HasLocalParametrix (Sol sec c) wt t₀ Set.univ (1 / 2)) → IsOpen V → V.Nonempty → V ⊆ Metric.ball 0 R →
  (∀ t ∈ V, ∃ ψ : Vec d →ₗ[ℂ] Fa K n, Function.Injective ψ ∧ Sol sec c t ψ ∧ ∀ w, MemWeightedSpace wt (ψ w)) →
  ∃ (ψ : ℂ → Vec d →ₗ[ℂ] Fa K n) (B : ℂ → Vec d →ₗ[ℂ] Vec d), Function.Injective (ψ 0) ∧ (∀ t w, MemWeightedSpace wt (ψ t w)) ∧
    (∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℂ), ∀ w, InE wt (ψ t w - ψ 0 w) (ε * ‖w‖)) ∧
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), Function.Bijective (B t) ∧ Sol sec c t (ψ t ∘ₗ B t)
def WeightedBoundedFunctions : Prop := Q' → OpAlg → SolutionFamilyAtZero
def LimitOfSolutions : Prop := OpAlg → ForallNumberFieldRank fun K _ _ n => ∀ (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] Fa K n) (c : ℂ) (wt : G K n → ℝ)
  (ψ : ℂ → Vec d →ₗ[ℂ] Fa K n) (B : ℂ → Vec d →ₗ[ℂ] Vec d), (∀ g, 0 < wt g) → (∀ Q, IsCompact Q → ∃ C, ∀ g ∈ Q, wt g ≤ C) →
  (∃ (C : ℝ) (N : ℕ), ∀ g, wt g ≤ C * Hgt g ^ N) → Function.Injective (ψ 0) → (∀ t w, MemWeightedSpace wt (ψ t w)) →
  (∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝 (0 : ℂ), ∀ w, InE wt (ψ t w - ψ 0 w) (ε * ‖w‖)) →
  (∀ᶠ t in 𝓝[≠] (0 : ℂ), Function.Bijective (B t) ∧ Sol sec c t (ψ t ∘ₗ B t)) → Lim sec
def Lev : Prop := Bas → ForallNumberFieldBlockSizes fun K _ _ r m => (∀ y : ∀ i, G K (m i), HasAdelicLeviComponent (adelicBlockDiagonal y) y) ∧
  (∀ y y' : ∀ i, G K (m i), adelicBlockDiagonal (y * y') = adelicBlockDiagonal y * adelicBlockDiagonal y') ∧ adelicBlockDiagonal (1 : ∀ i, G K (m i)) = 1 ∧
  Continuous (adelicBlockDiagonal : (∀ i, G K (m i)) → _) ∧
  (∀ (p p' : G K (∑ i, m i)) y y', HasAdelicLeviComponent p y → HasAdelicLeviComponent p' y' → HasAdelicLeviComponent (p * p') (y * y')) ∧
  (∀ (p : G K (∑ i, m i)) y, HasAdelicLeviComponent p y → HasAdelicLeviComponent p⁻¹ y⁻¹ ∧ LogAbsDet p = ∑ i, LogAbsDet (y i) ∧ (p ∈ StandardMaximalCompactAdelic K _ → ∀ i, y i ∈ StandardMaximalCompactAdelic K _) ∧
    HasLeviBlocks (jG p) fun i => jG (y i)) ∧
  (∀ (p : G K (∑ i, m i)) (y : ∀ i, G K (m i)), (HasLeviBlocks (jG p) fun i => jG (y i)) → HasAdelicLeviComponent p y) ∧
  (∀ y : ∀ i, G K (m i), (∀ i, y i ∈ StandardMaximalCompactAdelic K _) → adelicBlockDiagonal y ∈ StandardMaximalCompactAdelic K _) ∧
  (∀ g : G K (∑ i, m i), ∃ p y, ∃ k ∈ StandardMaximalCompactAdelic K _, HasAdelicLeviComponent p y ∧ g = p * k) ∧
  (∀ γ : GL (Fin (∑ i, m i)) K, (γ ∈ RationalParabolic₂ K m ↔ ∃ y, HasLeviBlocks γ y) ∧
    (γ ∈ RationalParabolic₂ K m ↔ γ.val.BlockTriangular fun a => (finSigmaFinEquiv.symm a).1) ∧
    ∀ y, HasLeviBlocks γ y → HasAdelicLeviComponent (rationalToAdelicGL₄ K _ γ) fun i => rationalToAdelicGL₄ K _ (y i)) ∧
  (∀ τ, (blockSplitTorusElement m τ : G K _) = adelicBlockDiagonal fun i => aSc (τ i)) ∧ (∀ (v : Pl K) (l : ∀ i, GL (Fin (m i)) (AdelicSymplecticBasics.Fv K v)),
    finitePlaceEmbeddingGL v (blockDiagonalGL₄ l) = adelicBlockDiagonal fun i => finitePlaceEmbeddingGL v (l i)) ∧ ∑ i, rho m i * m i = 0 ∧ ∀ i j, i < j → rho m j + 1 ≤ rho m i
def Hex : Prop := Bas → Lev → ForallNumberFieldBlockSizes fun K _ _ r m => ∃ Hf : G K (∑ i, m i) → Fin r → ℝ, IsIwasawaLogHeight m Hf
def IwasawaTailSums : Prop := Bas → Lev → ForallNumberFieldBlockSizes fun K _ _ r m => ∀ Hf : G K (∑ i, m i) → Fin r → ℝ, IsIwasawaLogHeight m Hf → ∃ C e : ℝ, 0 ≤ e ∧
  (∀ g y i, tail (Hf g) i - C - e * Real.log (Hgt y) ≤ tail (Hf (g * y)) i) ∧ ∀ γ i, -C ≤ tail (Hf (rationalToAdelicGL₄ K _ γ)) i
def EisensteinSumBound : Prop := Bas → Lev → ForallNumberFieldBlockSizes fun K _ _ r m => ∀ Hf : G K (∑ i, m i) → Fin r → ℝ, IsIwasawaLogHeight m Hf → ∃ σ₀ : ℝ, 0 ≤ σ₀ ∧
  ∀ σ : Fin r → ℝ, (∀ i, σ₀ ≤ σ i) → Summable fun x : Cos K m => Real.exp (-∑ i, σ i * tail (Hf (rationalToAdelicGL₄ K _ x.out)) i)
def BottomBlockCauchyBinet : Prop := Bas → Lev → ForallNumberFieldBlockSizes fun K _ _ r m => ∀ Hf : G K (∑ i, m i) → Fin r → ℝ, IsIwasawaLogHeight m Hf → ∀ g, ∃ C : ℝ,
  ∀ γ i, ∀ τ ≥ (0 : ℝ), tail (Hf (rationalToAdelicGL₄ K _ γ)) i - C + tail (fun j => dK K * m j * (τ * rho m j)) i ≤
    tail (Hf (rationalToAdelicGL₄ K _ γ * blockSplitTorusElement m (fun j => τ * rho m j) * g)) i
def RhoSumGap : Prop := Bas → Lev → ForallNumberFieldBlockSizes fun K _ _ r m => ∀ Hf : G K (∑ i, m i) → Fin r → ℝ, IsIwasawaLogHeight m Hf → ∀ g, ∀ γ ∉ RationalParabolic₂ K m, ∃ i,
  Tendsto (fun τ : ℝ => tail (Hf (rationalToAdelicGL₄ K _ γ * blockSplitTorusElement m (fun j => τ * rho m j) * g)) i -
    tail (fun j => dK K * m j * (τ * rho m j)) i) atTop atTop
def AbelSummationBound : Prop := ∀ (r : ℕ) (ρ x : Fin r → ℝ) (σ₀ : ℝ), (∀ i j, i < j → ρ j + 1 ≤ ρ i) → ∃ t₁ : ℝ, 0 ≤ t₁ ∧ ∀ R : ℝ, ∃ B : ℝ,
  ∀ t, t₁ < t → t < R → ∃ (a : ℝ) (σ : Fin r → ℝ), |a| ≤ B ∧ (∀ i, σ₀ ≤ σ i ∧ σ i ≤ B) ∧
    ∀ h : Fin r → ℝ, ∑ i, (x i + t * ρ i) * h i = a * ∑ i, h i - ∑ i, σ i * tail h i
def EisensteinDomination : Prop := ForallNumberFieldBlockSizes fun K _ _ r m => ∀ (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] Fa K (∑ i, m i)) c x, SecD m sec c x →
  ∃ t₁ : ℝ, ∀ R : ℝ, ∃ N : ℕ, ∀ t : ℂ, t₁ < t.re → ‖t‖ < R → ∃ ψ : Vec d →ₗ[ℂ] Fa K (∑ i, m i),
    (∀ w, ψ w = eis m (sec t w)) ∧ Sol sec c t ψ ∧ ∀ w, ∃ C : ℝ, ∀ g, ‖ψ w g‖ ≤ C * Hgt g ^ N
def EisensteinDominationOfInputs : Prop := Bas → OpAlg → Lev → Hex → IwasawaTailSums → EisensteinSumBound → AbelSummationBound → EisensteinDomination
def EisensteinLargeParameter : Prop := ForallNumberFieldBlockSizes fun K _ _ r m => ∀ (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] Fa K (∑ i, m i)) c x, SecD m sec c x →
  ∃ t₁ : ℝ, ∀ t : ℂ, t₁ < t.re → ∀ w, eis m (sec t w) = 0 → w = 0
def EisensteinLargeParameterOfInputs : Prop := Bas → Lev → Hex → IwasawaTailSums → EisensteinSumBound → BottomBlockCauchyBinet → RhoSumGap → AbelSummationBound → EisensteinLargeParameter
def Core : Prop := ForallNumberFieldBlockSizes fun K _ _ r m => 0 < ∑ i, m i → ∀ (d : ℕ) (sec : ℂ → Vec d →ₗ[ℂ] Fa K (∑ i, m i)) c x (v : Pl K),
  SecD m sec c x → HeckePreservesFamily sec v → HasSmoothingBijectiveOperator sec → Lim sec
def Core' : Prop := Bas → OpAlg → Wt1 → ModerateGrowthMemWeightedSpace → NormOneProjectionMeasurable → SolutionFamilyAtZero → LimitOfSolutions → EisensteinDomination → EisensteinLargeParameter → Core
end IsobaricSumTheory
end
