import Gln.Functoriality.SmallRank.LFunctions.RankinSelberg.Defs
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical Matrix.Norms.Operator ComplexConjugate ComplexOrder ENNReal
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK IsNondegenerateAdeleCharacter IsArchimedeanUnitriangular genericUnipotentCharacter)
def KirillovTrick : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (hnm : n < m) (b : Bool), ∀ Ω ∈ 𝓝 (1 : ArchimedeanGL₃ K n),
  ∃ (f : ArchimedeanGL₃ K n → ℂ) (T : ℝ → Op K m), Continuous f ∧ f 1 = 1 ∧ (∀ u, IsArchimedeanUnitriangular u → ∀ h, f (u * h) = cb b u * f h) ∧
    (∀ h, f h ≠ 0 → ∃ u, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ Ω, h = u * ρ ∧ 0 ≤ f ρ) ∧ (∀ t, GoodOp (T t)) ∧
    (∀ t φ, IsSmoothBoundedCuspidal φ → ∀ h a, PartialWhittakerCoefficient (χb K b) 1 (lift (T t) φ) (archimedeanEmbedding hnm.le h, a) =
      f h * (adI h : ℂ) ^ (-(t * Complex.I)) * PartialWhittakerCoefficient (χb K b) 1 φ (1, a)) ∧
    ∀ k, ∃ (k' N : ℕ) (C : ℝ), ∀ t φ B, IsSmoothBoundedCuspidal φ → RightDerivativesBounded₂ k' B φ → RightDerivativesBounded₂ k (C * (1 + |t|) ^ N * B) (lift (T t) φ)
def Decay : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (U : Subgroup (GF K m)) (N : ℕ), 0 < m →
  IsOpen (U : Set (GF K m)) → ∃ (k : ℕ) (C : ℝ), ∀ φ B, IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → ∀ g,
    ‖φ g‖ ≤ C * B * (min 1 (min (dd g) (dd' g))) ^ N
def small {K : Type} [Field K] [NumberField K] {n : ℕ} (h : G K n) : ℝ :=
  min (min 1 (min (dd h) (dd' h))) (min (ad h) (ad h)⁻¹)
def small2 {K : Type} [Field K] [NumberField K] {n : ℕ} (h : G K n) : ℝ :=
  min (min 1 (ad h)⁻¹) (min (dd h) (dd' h) * (max 1 (ad h)⁻¹) ^ n)
def FourierCoefficientMajorant : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (hnm : n < m) (b : Bool) (U : Subgroup (GF K m)), 0 < n →
  IsOpen (U : Set (GF K m)) → ∃ L : ℕ, 0 < L ∧ ∀ N : ℕ, ∃ (k : ℕ) (C : ℝ), ∀ φ B, IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → ∀ h,
    ‖PartialWhittakerCoefficient (χb K b) (n + 1) φ (em hnm.le h)‖ ≤ C * B * small h ^ N ∧
    ‖PartialWhittakerCoefficient (χb K b) n φ (em hnm.le h)‖ ≤ C * B * small2 h ^ N * (1 + ‖inf (lr h)‖) ^ (-(N : ℝ)) ∧
    (PartialWhittakerCoefficient (χb K b) n φ (em hnm.le h) ≠ 0 → Lev L (lr h))
def GlobalIntegralEntire : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (hnm : n < m) (b : Bool) (U : Subgroup (GF K m))
  (μ : Measure (G K n)) D (r : ℕ) (x y : ℝ), 0 < n → IsOpen (U : Set (GF K m)) → μ.IsHaarMeasure → IsRationalFundamentalDomain n μ D →
  ∃ (k : ℕ) (C : ℝ), ∀ φ B φ' B', IsSmoothBoundedCuspidal φ → Fix U φ → RightDerivativesBounded₂ k B φ → Au φ' → HasModerateGrowth₃ r B' φ' →
    Differentiable ℂ (GlobalRankinSelbergIntegral₂ hnm.le (χb K b) μ D φ φ') ∧ ∀ s : ℂ, x ≤ s.re → s.re ≤ y →
      ‖GlobalRankinSelbergIntegral₂ hnm.le (χb K b) μ D φ φ' s‖ ≤ C * B * B' ∧ IntegrableOn (fun h => PartialWhittakerCoefficient (χb K b) (n + 1) φ (em hnm.le h) * φ' h *
        (ad h : ℂ) ^ (s - ((m : ℂ) - n) / 2)) D μ
def ExistsFundamentalDomainAndInvariance : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)), μ.IsHaarMeasure →
  (∀ k, ∃ D, IsRationalFundamentalDomain k μ D) ∧ μ.IsMulRightInvariant ∧ μ.map iT = μ ∧ ∀ D, IsRationalFundamentalDomain n μ D → ∀ F : G K n → ℂ,
    (∀ γ g, F (rationalToAdelicGL₄ K _ γ * g) = F g) → ∫ g in D, F (iT g) ∂μ = ∫ g in D, F g ∂μ
def IsMirabolicRationalInvariant {K : Type} [Field K] [NumberField K] {n : ℕ} {X : Type} (A : G K n → X) : Prop :=
  ∀ γ ∈ ΓR K n (n - 1), ∀ g, A (γ * g) = A g
def IsAdelicUnipotentInvariant {K : Type} [Field K] [NumberField K] {n : ℕ} {X : Type} (A : G K n → X) : Prop :=
  ∀ u : G K n, SymplecticTransfer.UniT (jG u) → ∀ g, A (u * g) = A g
def IsMirabolicCuspidal {K : Type} [Field K] [NumberField K] {n : ℕ} (χ : AddChar (AdeleRingProduct K) ℂ) (B : G K n → ℂ) : Prop :=
  ∀ b c : Fin n, (c : ℕ) = b + 1 → ∀ g,
    ∫ u in LocalHarmonicAnalysis.StrongMultiplicityOne₂.ColumnRadicalFundamentalDomain n K c, B (u.1.1 * g) * conj (LocalHarmonicAnalysis.StrongMultiplicityOne₂.ψ' χ b c 0 u.1) ∂LocalHarmonicAnalysis.StrongMultiplicityOne₂.νV n K c = 0
def Chain : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (χ : AddChar (AdeleRingProduct K) ℂ) (μ : Measure (G K n)) DP DN
  (A B : G K n → ℂ) (w₁ w₂ : G K n → ℝ≥0∞) (ρ : G K n → ℂ), 0 < n → IsNondegenerateAdeleCharacter χ → μ.IsHaarMeasure → IsRationalFundamentalDomain (n - 1) μ DP → IsRationalFundamentalDomain 0 μ DN →
  Continuous A → Continuous B → IsMirabolicRationalInvariant A → IsMirabolicRationalInvariant B → (IsMirabolicCuspidal χ A ∨ IsMirabolicCuspidal χ⁻¹ B) → Measurable w₁ → Measurable w₂ → Measurable ρ →
  IsMirabolicRationalInvariant w₁ → IsMirabolicRationalInvariant w₂ → IsMirabolicRationalInvariant ρ → IsAdelicUnipotentInvariant w₁ → IsAdelicUnipotentInvariant w₂ → IsAdelicUnipotentInvariant ρ → (∀ g, ‖ρ g‖ₑ ^ 2 ≤ w₁ g * w₂ g) →
  ∫⁻ g in DP, ‖A g‖ₑ ^ 2 * w₁ g ∂μ ≠ ∞ → ∫⁻ g in DP, ‖B g‖ₑ ^ 2 * w₂ g ∂μ ≠ ∞ →
  ∫⁻ g in DN, ‖PartialWhittakerCoefficient χ 1 A g‖ₑ ^ 2 * w₁ g ∂μ ≤ ∫⁻ g in DP, ‖A g‖ₑ ^ 2 * w₁ g ∂μ ∧
  IntegrableOn (fun g => PartialWhittakerCoefficient χ 1 A g * PartialWhittakerCoefficient χ⁻¹ 1 B g * ρ g) DN μ ∧
  ∫ g in DP, A g * B g * ρ g ∂μ = ∫ g in DN, PartialWhittakerCoefficient χ 1 A g * PartialWhittakerCoefficient χ⁻¹ 1 B g * ρ g ∂μ
def UnfoldingFirstStep : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (hnm : n < m) (b : Bool) (μ : Measure (G K n)) D DP (r : ℕ),
  0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain (n - 1) μ DP → ∃ x₀ : ℝ, ∀ (φ : G K m → ℂ) (φ' : G K n → ℂ) B', IsSmoothBoundedCuspidal φ → Au φ' → HasModerateGrowth₃ r B' φ' →
  (∀ h, PartialWhittakerCoefficient (χb K b) 1 (fun x => PartialWhittakerCoefficient (χb K b) n φ (em hnm.le x)) h = PartialWhittakerCoefficient (χb K b) 1 φ (em hnm.le h)) ∧
  IsMirabolicCuspidal (χb K b) (fun x => PartialWhittakerCoefficient (χb K b) n φ (em hnm.le x)) ∧ ∀ s : ℂ, x₀ < s.re →
    IntegrableOn (fun h => PartialWhittakerCoefficient (χb K b) n φ (em hnm.le h) * φ' h * (ad h : ℂ) ^ (s - ((m : ℂ) - n) / 2)) DP μ ∧
    GlobalRankinSelbergIntegral₂ hnm.le (χb K b) μ D φ φ' s =
      ∫ h in DP, PartialWhittakerCoefficient (χb K b) n φ (em hnm.le h) * φ' h * (ad h : ℂ) ^ (s - ((m : ℂ) - n) / 2) ∂μ
def CuspidalUnfolding : Prop := ∀ (K : Type) [Field K] [NumberField K] (n m : ℕ) (hnm : n < m) (b : Bool) (μ : Measure (G K n)) D DN,
  0 < n → μ.IsHaarMeasure → IsRationalFundamentalDomain n μ D → IsRationalFundamentalDomain 0 μ DN → ∃ x₀ : ℝ, ∀ φ φ', IsSmoothBoundedCuspidal φ → IsSmoothBoundedCuspidal φ' → ∀ s : ℂ, x₀ < s.re →
    IntegrableOn (fun h => PartialWhittakerCoefficient (χb K b) 1 φ (em hnm.le h) * PartialWhittakerCoefficient (χb K !b) 1 φ' h * (ad h : ℂ) ^ (s - ((m : ℂ) - n) / 2)) DN μ ∧
    GlobalRankinSelbergIntegral₂ hnm.le (χb K b) μ D φ φ' s =
      ∫ h in DN, PartialWhittakerCoefficient (χb K b) 1 φ (em hnm.le h) * PartialWhittakerCoefficient (χb K !b) 1 φ' h * (ad h : ℂ) ^ (s - ((m : ℂ) - n) / 2) ∂μ
def RootExchange₃ : Prop := ∀ (K : Type) [Field K] [NumberField K] (n j : ℕ) (b : Bool) (l : Measure (Fin j → AdelicRowVector K (Fin n))), 0 < n →
  l.IsAddHaarMeasure → ∃ c : ℝ, 0 < c ∧ ∀ φ : G K (n + 1 + j) → ℂ, IsSmoothBoundedCuspidal φ → (∃ Ω, IsCompact Ω ∧ ∀ h : G K n, ∀ x ∉ Ω,
      PartialWhittakerCoefficient (χb K !b) 1 (du n φ) (adelicBlockElement (j := j) _ h x) = 0) → ∃ φ₁ : G K (n + 1 + j) → ℂ, IsSmoothBoundedCuspidal φ₁ ∧
    (∀ h, PartialWhittakerCoefficient (χb K !b) 1 φ₁ (em (by omega) h) = ∫ x, PartialWhittakerCoefficient (χb K !b) 1 (du n φ) (adelicBlockElement _ h x) ∂l) ∧
    ∀ h : G K n, PartialWhittakerCoefficient (χb K b) (n + 1) φ (em (by omega) (iT h)) =
      c * (ad h : ℂ) ^ (-(j : ℂ)) * PartialWhittakerCoefficient (χb K !b) (n + 1) φ₁ (em (by omega) h)
def Inv : Prop := ∀ (K : Type) [Field K] [NumberField K] (m : ℕ) (φ : G K m → ℂ), IsSmoothBoundedCuspidal φ → IsSmoothBoundedCuspidal (ti φ) ∧ IsSmoothBoundedCuspidal (star φ) ∧
  (∀ g, IsSmoothBoundedCuspidal (SymplecticTransfer.rt g φ)) ∧ ∀ b g, PartialWhittakerCoefficient (χb K !b) 1 (ti φ) g = PartialWhittakerCoefficient (χb K b) 1 φ (rationalToAdelicGL₄ K _ (SymplecticTransfer.Jn m K) * iT g) ∧
    PartialWhittakerCoefficient (χb K !b) 1 (star φ) g = conj (PartialWhittakerCoefficient (χb K b) 1 φ g)
def Sec : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ), (∃ ν : Measure (ArchimedeanGL₃ K n), IsSec ν) ∧
  ∀ ν : Measure (ArchimedeanGL₃ K n), IsSec ν → (∀ C, IsCompact C → ν {g | ∃ u : ArchimedeanGL₃ K n, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ C, g = u * ρ} < ∞) ∧
    (∀ O, IsOpen O → O.Nonempty → 0 < ν {g | ∃ u : ArchimedeanGL₃ K n, IsArchimedeanUnitriangular u ∧ ∃ ρ ∈ O, g = u * ρ}) ∧
    ∀ F : ArchimedeanGL₃ K n → ℂ, (∀ u, IsArchimedeanUnitriangular u → ∀ g, F (u * g) = F g) → Continuous F → ∀ x,
      (Integrable F ν → Integrable (fun g => F (g * x)) ν) ∧ ∫ g, F (g * x) ∂ν = ∫ g, F g ∂ν
def Euler : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (μ : Measure (G K n)) DN (ν : Measure (ArchimedeanGL₃ K n)),
  μ.IsHaarMeasure → IsRationalFundamentalDomain 0 μ DN → IsSec ν → ∃ c : ℝ, 0 < c ∧ ∀ (f : ArchimedeanGL₃ K n → ℂ) (F : ∀ v : Pl K, GLv (Fin n) v → ℂ),
    Continuous f → (∀ u, IsArchimedeanUnitriangular u → ∀ g, f (u * g) = f g) → (∀ v, Continuous (F v)) →
    (∀ v u, SymplecticTransfer.UniT u → ∀ g, F v (u * g) = F v g) → AeS F →
    (IntegrableOn (pW f F) DN μ → f ≠ 0 → (∀ v, F v ≠ 0) → Integrable f ν ∧ (∀ v, Integrable (F v) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v)) ∧
      ∃ a, HasProd (fun v => intN (F v)) a ∧ ∫ g in DN, pW f F g ∂μ = c * (∫ x, f x ∂ν) * a) ∧
    (Integrable f ν → (∀ v, Integrable (F v) (LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v)) →
      (Summable fun v => (∫ g, ‖F v g‖ ∂LocalHarmonicAnalysis.MirabolicRankinSelberg.mN n v) - 1) → IntegrableOn (pW f F) DN μ)
def EulerA : Prop := ∀ (K : Type) [Field K] [NumberField K] (n j : ℕ) (l : Measure (Fin j → AdelicRowVector K (Fin n)))
  (lI : Measure (Fin j → Fin n → ArchimedeanCompletionProduct K)), l.IsAddHaarMeasure → lI.IsAddHaarMeasure → ∃ c : ℝ, 0 < c ∧
  ∀ (f : (Fin j → Fin n → ArchimedeanCompletionProduct K) → ℂ) (F : ∀ v : Pl K, (Fin j → Fin n → AdelicSymplecticBasics.Fv K v) → ℂ), Continuous f → HasCompactSupport f →
    (∀ v, Continuous (F v) ∧ HasCompactSupport (F v)) →
    (∀ᶠ v in cofinite, ∀ x, F v x = if ∀ a b, ‖x a b‖ ≤ 1 then 1 else 0) →
    ∫ x, f (fun a b => (x a b).1) * ∏ᶠ v, F v (fun a b => ev v (x a b).2) ∂l =
      c * (∫ x, f x ∂lI) * ∏ᶠ v, ∫ x, F v x ∂SymplecticTransfer.normalizedAddHaar _ {x | ∀ a b, ‖x a b‖ ≤ 1}
def FacEx : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (π : Cusp K (Fin n)) (b : Bool), 0 < n → π.Unitary →
  (∀ v, (π.loc v).Good ∧ SymplecticTransfer.Admis (π.loc v).π ∧ Generic (π.loc v) (ψb b v)) ∧ SameInf π π ∧
  ∃ w : ArchimedeanGL₃ K n → ℂ, Continuous w ∧ w 1 = 1 ∧ (∀ u, IsArchimedeanUnitriangular u → ∀ g, w (u * g) = cb b u * w g) ∧
    ∀ π₁ : Cusp K (Fin n), π₁.Unitary → SameInf π π₁ → Fac b π₁ w
end RankinSelbergTheory
