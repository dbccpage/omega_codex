import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.TraceOneStatements
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenWeights


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise

def IsDecompletedCocycleAtEveryPrime (p : ℕ) [Fact p.Prime] {G E : Type} [Group G] [Ring E] [Algebra ℚ_[p] E] [TopologicalSpace E] [IsTopologicalRing E] (a : G → E → E) (κ : G → ℤ_[p]) (χ : G →* ℤ_[p]ˣ) (e : ℤ_[p])
    (u : G → E) (d : Eˣ) (θ Θ : E) : Prop := (∀ s, a s θ = θ ∧ a s Θ = Θ) ∧ (e ≠ 0 → Θ * θ = θ * Θ + θ) ∧
  (∀ b, (∀ s, u s * a s (d.1 * b * d⁻¹.1) = d.1 * b * d⁻¹.1 * u s) → (∀ s, a s b = b) ∧ Commute b θ ∧ Commute b Θ) ∧
  ∀ s (l : ℤ_[p]), ‖l‖ < (p : ℝ)⁻¹ → exp (l : ℚ_[p]) = (χ s : ℤ_[p]) → u s * a s d = d * exp ((κ s : ℚ_[p]) • θ) * exp ((l : ℚ_[p]) • Θ)

theorem inv_prime_pow_two_pos {p : ℕ} [h : Fact p.Prime] : (0 : ℝ) < (p : ℝ)⁻¹ ^ 2 := pow_pos (inv_pos.2 (Nat.cast_pos.2 h.out.pos)) 2

theorem real_inv_prime_lt_one {p : ℕ} [h : Fact p.Prime] : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (Nat.one_lt_cast.2 h.out.one_lt)

theorem inv_prime_pow_two_lt_inv_prime {p : ℕ} [h : Fact p.Prime] : (p : ℝ)⁻¹ ^ 2 < (p : ℝ)⁻¹ := pow_lt_self_of_lt_one₀ (inv_pos.2 (Nat.cast_pos.2 h.out.pos)) real_inv_prime_lt_one one_lt_two

theorem inv_prime_pow_two_lt_one {p : ℕ} [Fact p.Prime] : (p : ℝ)⁻¹ ^ 2 < 1 := inv_prime_pow_two_lt_inv_prime.trans real_inv_prime_lt_one

theorem inv_prime_pow_le_inv_prime_pow_two {p : ℕ} [h : Fact p.Prime] {n : ℕ} (l : 2 ≤ n) : ((p : ℝ) ^ n)⁻¹ ≤ (p : ℝ)⁻¹ ^ 2 := inv_pow (p : ℝ) n ▸ pow_le_pow_of_le_one (by positivity) real_inv_prime_lt_one.le l

theorem norm_coe_le_inv_prime_pow_two_of_norm_lt {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (h : ‖x‖ < (p : ℝ)⁻¹) : ‖(x : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  have := (PadicInt.norm_le_pow_iff_norm_lt_pow_add_one x (-2)).2 (by simpa using h)
  rwa [zpow_neg, zpow_ofNat, ← inv_pow] at this

theorem prime_sq_dvd_iff_norm_le_inv_prime_pow_two {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} : (p : ℤ_[p]) ^ 2 ∣ x ↔ ‖x‖ ≤ (p : ℝ)⁻¹ ^ 2 := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow, zpow_neg, zpow_natCast, inv_pow]

def PadicExponentialAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [NormedRing E] [NormedAlgebra ℚ_[p] E] [IsUltrametricDist E] [CompleteSpace E], 2 ≤ p → ‖(1 : E)‖ ≤ 1 →
  (∀ x y : E, ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2) → ‖y‖ ≤ ((p : ℝ)⁻¹ ^ 2) → HasSum (fun n : ℕ => (n.factorial : ℚ_[p])⁻¹ • x ^ n) (exp x) ∧ ‖exp x - exp y‖ = ‖x - y‖ ∧ (Commute x y → exp (x + y) = exp x * exp y)) ∧
  ∀ u : E, ‖u - 1‖ ≤ ((p : ℝ)⁻¹ ^ 2) → ∃ x, ‖x‖ ≤ ((p : ℝ)⁻¹ ^ 2) ∧ exp x = u

def TMAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime], 2 ≤ p → ForAllCompleteActionRings fun G E _ _ _ => ∀ [NormedAlgebra ℚ_[p] E] κ χ k e H 𝒩 (δ : ℝ) (u : G → E), TateSenConditions p (⊤ : Subring E) κ χ k e H 𝒩 → δ * p ^ 12 ≤ 1 →
  (∀ s t, u (s * t) = u s * s • u t) → IsContinuousAtOne 𝒩 u → (∀ s, ‖u s - 1‖ ≤ δ) → ∃ d θ Θ, IsDecompletedCocycleAtEveryPrime p (fun s x => s • x) κ χ e u d θ Θ ∧
    ‖d.1 - 1‖ ≤ p ^ 6 * δ ∧ ‖θ‖ ≤ p ^ (k + 6) * δ ∧ ‖Θ‖ ≤ p ^ (k + 6) * δ

def TateSenMatricesAtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime] (G A : Type) [Group G] [NormedCommRing A] [MulSemiringAction G A] [IsUltrametricDist A] [CompleteSpace A] [NormedAlgebra ℚ_[p] A]
  κ χ k e H 𝒩 (δ : ℝ) (n : ℕ) (u : G → Matrix (Fin n) (Fin n) A), 2 ≤ p → TateSenConditions p (⊤ : Subring A) κ χ k e H 𝒩 → 0 ≤ δ → δ * p ^ 12 ≤ 1 →
  (∀ s t, u (s * t) = u s * (u t).map (s • ·)) → (∀ i j, IsContinuousAtOne 𝒩 fun s => u s i j) → (∀ s i j, ‖(u s - 1) i j‖ ≤ δ) → ∃ d θ Θ, IsDecompletedCocycleAtEveryPrime p (fun s x => x.map (s • ·)) κ χ e u d θ Θ ∧
    ∀ i j, ‖(d.1 - 1) i j‖ ≤ p ^ 6 * δ ∧ ‖θ i j‖ ≤ p ^ (k + 6) * δ ∧ ‖Θ i j‖ ≤ p ^ (k + 6) * δ

section
variable {p : ℕ} [Fact p.Prime] (X : ClosedCurveField p)

def ClosedCurveField.IsSenOperatorAtValuationAtEveryPrime {d : ℕ} (ρ : X.Au → Matrix (Fin d) (Fin d) ℤ_[p]) (V : X.ValuationRings) (Θ : Matrix (Fin d) (Fin d) ℂ_[p]) : Prop :=
  X.HasLocalBasisRelation ρ V fun c P P' => ∀ l : ℤ_[p], ‖l‖ < (p : ℝ)⁻¹ → exp (zC p l) = c → P' = exp (zC p l • Θ) * P

end

def ForAllClosedCurveFieldsAtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime], ClosedCurveField p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), 2 ≤ p → T p X

def ForAllCharts₂AtEveryPrime (T : ∀ (p : ℕ) [Fact p.Prime] (X : ClosedCurveField p), AnnulusChart X → Prop) : Prop := ForAllClosedCurveFieldsAtEveryPrime fun p _ X => ∀ c, T p X c

def PlaceValuesAndConjugacyAtEveryPrime : Prop := ForAllClosedCurveFieldsAtEveryPrime fun p _ X => (∀ V, IsPlaceTrivialOnConstants ℚ_[p] V → (∃ e : V →+* Qb p, ∀ f : V, e f = X.ev V f ∧ V.valuation (f - X.c (e f)) < 1) ∧ (∀ a, X.ev V (X.c a) = a) ∧
    (∀ s : X.Au, IsPlaceTrivialOnConstants ℚ_[p] (s • V) ∧ ∀ f ∈ V, X.ev (s • V) (s f) = X.res s (X.ev V f)) ∧
    ∀ S : Set X.Ω, S.Finite → ∃ U : OpenSubgroup (padicAbsGaloisGroup p), ∀ σ ∈ U, ∃ s ∈ X.PointwiseFixingSubgroup S, s • V = V ∧ X.res s = σ) ∧
  ∀ t, Transcendental (Qb p) t → Algebra.IsAlgebraic ℚ_[p]⟮t⟯ X.Ω ∧ (∀ z, (X.PP t {z}).Nonempty ∧ ∀ V ∈ X.PP t {z}, ∀ W ∈ X.PP t {z}, ∃ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • V = W) ∧
    ∀ f, f ≠ 0 → ∀ᶠ z in cofinite, ∀ V ∈ X.PP t {z}, V.valuation f = 1

def KummerTowerGroupAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun p _ X c => (∀ s ∈ c.G, X.Km c.τ s (c.κ s) ∧ (s ∈ c.H ↔ c.κ s = 0 ∧ X.χ s = 1) ∧ (∀ V ∈ c.Y, s • V ∈ c.Y) ∧ ∀ t ∈ c.G, c.κ (s * t) = c.κ s + X.χ s * c.κ t) ∧
  (∀ S : Set X.Ω, S.Finite → (∃ T ⊇ S, c.IsFiniteStableSet T ∧ (S ⊆ c.UnramifiedElements → T ⊆ c.UnramifiedElements)) ∧ ∃ m : ℕ, ∀ a b : ℤ_[p], ∃ s ∈ c.G ⊓ X.PointwiseFixingSubgroup S, c.κ s = p ^ m * a ∧ (X.χ s : ℤ_[p]) = 1 + p ^ m * b ∧ (b = 0 → s ∈ X.PointwiseFixingSubgroup X.ConstantField₃)) ∧
  (∀ a, ∃ s ∈ c.G ⊓ X.PointwiseFixingSubgroup X.ConstantField₃, c.κ s = a) ∧ ∀ j, ∃ c' : AnnulusChart X, (∀ m, c'.τ m = c.τ (m + j)) ∧ c'.a = c.a + j ∧ c'.Y = c.Y ∧ c'.Y0 = c.Y0 ∧ c'.UnramifiedElements = c.UnramifiedElements ∧ c'.LiesOverEnd = c.LiesOverEnd

def MaximumPrinciple₂AtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun _ _ X c => (∀ f (M : NNReal), (c.Bd f M ↔ (∀ V ∈ c.Y, f ∈ V) ∧ ∀ w, c.LiesOverEnd w → w f ≤ M) ∧
    ((∀ᶠ z in cofinite, z ∈ c.Z → ∀ V ∈ X.PP (c.τ 0) {z}, ‖X.ev V f‖ ≤ M) → c.Bd f M) ∧ (c.Bd f M → ∃ V ∈ c.Y0, c.Bd f ‖X.ev V f‖)) ∧ (∀ f, c.Bd f 0 → f = 0) ∧
  ∀ w w', c.LiesOverEnd w → c.LiesOverEnd w' → w (c.τ 0) = w' (c.τ 0) → ∃ s ∈ c.GeometricTowerGroup, ∀ f, w' f = w (s f)

def LaurentPolynomialChartBoundAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun p _ X c => (∀ (a : ℤ →₀ Qb p) M, 0 ≤ M → (c.Bd (a.sum fun i x => X.c x * c.τ 0 ^ i) M ↔ ∀ i, c.Bd (X.c (a i) * c.τ 0 ^ i) M)) ∧
  ∀ (k : IntermediateField ℚ_[p] (Qb p)) f M, f ∈ adjoin ℚ_[p] (insert (c.τ 0) (X.c '' k)) → c.Bd f M → ∃ a b : ℤ →₀ Qb p, (∀ i, a i ∈ k ∧ b i ∈ k) ∧
    ∀ q, q = (b.sum fun i x => X.c x * c.τ 0 ^ i) → f * q = (a.sum fun i x => X.c x * c.τ 0 ^ i) ∧ q ≠ 0 ∧ c.Bd q 1 ∧ c.Bd q⁻¹ 1

def CyclotomicTowerNormsAtEveryPrime : Prop := ForAllClosedCurveFieldsAtEveryPrime fun p _ X => ∀ k, 1 ≤ k → ‖X.ζ k - 1‖ ^ (p ^ (k - 1) * (p - 1)) = (p : ℝ)⁻¹ ∧ (∀ x ∈ ℚ_[p]⟮X.ζ k⟯, (x ≠ 0 → ∃ n : ℤ, ‖x‖ = ‖X.ζ k - 1‖ ^ n) ∧ (‖x‖ ≤ 1 → ∃ q : ℤ_[p][X], x = q.eval₂
    ((algebraMap ℚ_[p] _).comp PadicInt.Coe.ringHom) (X.ζ k))) ∧ (2 ≤ k → ∀ g : padicAbsGaloisGroup p, (padicCyclotomicChar g : ℤ_[p]) = 1 + p ^ k → KernelImageSplittingBound nb g (FixedElements₂ (padicCyclotomicChar (p := p)).ker (Set.univ : Set (Qb p))) (p * √p))

def ChartRingPropertiesAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun p _ X c => ∃ R : Subring X.Ω, (∀ f, f ∈ R ↔ f ∈ ℚ_[p]⟮X.c (X.ζ c.a), c.τ 0⟯ ∧ c.Bd f 1) ∧ IsNoetherianRing R ∧ (∀ y, IsIntegral R y ↔ c.Bd y 1) ∧
  (∀ m : Ideal R, m.IsMaximal → ∃ w ∈ m, Prime w ∧ IsPrincipalIdealRing (R ⧸ Ideal.span {w})) ∧
  ∀ W : X.ValuationRings, (W = ⊤ ∨ W ∈ c.Y ∨ ∃ w, c.LiesOverEnd w ∧ W = w.valuationSubring) → ∀ y, (∀ s ∈ X.PointwiseFixingSubgroup {X.c (X.ζ c.a), c.τ 0}, s y ∈ W) → ∃ r ∈ R, W.valuation r = 1 ∧ c.Bd (r * y) 1

def GeometricTowerGroupStatementAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun _ _ _ c => TracesAlmostSurjectiveAtEnd c c.GeometricTowerGroup

def TowerGroupStatementAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun _ _ _ c => TracesAlmostSurjectiveAtEnd c c.H

def ChartAlmostPurityAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun _ _ X c => ∀ S M, c.IsFiniteStableSet S → c.IsUnramifiedOverTower S → 1 < M → ∃ (n : ℕ) (a b : Fin n → X.Ω) (x : X.Ω), T1 c.H (X.PointwiseFixingSubgroup S) x ∧ c.Bd x M ∧
  (∀ i, c.Bd (a i) M ∧ c.Bd (b i) 1 ∧ ∀ s ∈ c.H ⊓ X.PointwiseFixingSubgroup S, s (a i) = a i ∧ s (b i) = b i) ∧ ∀ s ∈ c.H, (s ∈ X.PointwiseFixingSubgroup S → ∑ i, b i * s (a i) = 1) ∧ (s ∉ X.PointwiseFixingSubgroup S → ∑ i, b i * s (a i) = 0)

def AbhyankarTameRootsAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun p _ X c => ∀ S ⊆ c.UnramifiedElements, c.IsFiniteStableSet S → ∃ (e : ℕ) (c' : AnnulusChart X), ¬ p ∣ e ∧ (∀ m, c'.τ m ^ e = c.τ m) ∧ c'.Y = c.Y ∧ c'.Y0 = c.Y0 ∧ c'.UnramifiedElements = c.UnramifiedElements ∧ c'.IsUnramifiedOverTower S ∧
  c'.H.relIndex c.H = e ∧ ∀ m, c'.τ m ∈ c.UnramifiedElements

def TraceOneElementsExistAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun _ _ X c => ∀ S ⊆ c.UnramifiedElements, c.IsFiniteStableSet S → ∀ J ≤ c.H, ∀ M, 1 < M → ∃ x ∈ c.UnramifiedElements, T1 J (X.PointwiseFixingSubgroup S) x ∧ c.Bd x M ∧ ∀ s ∈ c.H ⊓ X.PointwiseFixingSubgroup S, s x = x

def NormalisedTracesOnTowerAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun p _ X c => ∀ k : ℕ, (∀ t ∈ c.G, c.κ t = p ^ k → (X.χ t = 1 → KernelImageSplittingBound c.Bd t (FixedElements₂ c.H Set.univ) (p * √p)) ∧ (t ∈ X.PointwiseFixingSubgroup X.ConstantField₃ → KernelImageSplittingBound c.Bd t (FixedElements₂ c.GeometricTowerGroup Set.univ) (p * √p))) ∧
  ∀ g ∈ c.G, 2 ≤ k → c.κ g = 0 → (X.χ g : ℤ_[p]) = 1 + p ^ k → KernelImageSplittingBound c.Bd g (FixedElements₂ (X.PointwiseFixingSubgroup {c.τ k} ⊓ X.χ.ker) Set.univ) (p * √p)

def CompletedChartRingExistsAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun _ _ _ c => Nonempty (CompletedChartRing c)

def ChartRingLevelsAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun p _ X c => ∀ M : CompletedChartRing c, M.IsAdmissibleChartRing X.ConstantField₃ 0 0 ∧ ∀ S ⊆ c.UnramifiedElements, c.IsFiniteStableSet S → c.IsUnramifiedOverTower S → ∀ᶠ k in atTop, ∃ T ⊇ S, T.Finite ∧ T ⊆ c.UnramifiedElements ∧ c.H ⊓ X.PointwiseFixingSubgroup T = c.H ⊓ X.PointwiseFixingSubgroup S ∧
  M.IsAdmissibleChartRing T k (p ^ k) ∧ M.IsAdmissibleChartRing (T ∪ X.ConstantField₃) k 0

def UnramifiedContinuityAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun p _ X c => ∀ d S (ρ : _ → Matrix (Fin d) (Fin d) ℤ_[p]), X.IsFixingGroupRep S ρ → X.IsUnramifiedAtPlaces S ρ (c.τ 0) c.Y0 → ∀ ε > 0, ∃ T ⊇ S, T ⊆ c.UnramifiedElements ∧ c.IsFiniteStableSet T ∧ ∀ s ∈ c.G ⊓ X.PointwiseFixingSubgroup T, ∀ i j, ‖(ρ s - 1) i j‖ ≤ ε

def KummerCocyclesCoboundaryAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun p _ X c => ∀ V ∈ c.Y0, ∃ β : ℂ_[p], ∀ s ∈ c.G, s • V = V → zC p (c.κ s) + zC p (X.χ s) * X.res s • β = β

def TateBound₃AtEveryPrime : Prop := ∀ (p : ℕ) [Fact p.Prime], 2 ≤ p → ∀ U : OpenSubgroup (padicAbsGaloisGroup p), ∃ M : ℝ, ∀ ε > 0, ∃ g ∈ U.1 ⊓ padicInertiaSubgroup p, padicCyclotomicChar g ≠ 1 ∧ ‖(padicCyclotomicChar g : ℤ_[p]) - 1‖ < ε ∧
  KernelImageSplittingBound nb g (FixedElements₂ (U.1 ⊓ padicInertiaSubgroup p ⊓ padicCyclotomicChar.ker) (Set.univ : Set ℂ_[p])) M

def SenOperatorUniqueAtEveryPrime : Prop := ForAllClosedCurveFieldsAtEveryPrime fun p _ X => ∀ d S (ρ : _ → Matrix (Fin d) (Fin d) ℤ_[p]) V, X.IsFixingGroupRep S ρ → IsPlaceTrivialOnConstants ℚ_[p] V → (∀ Θ Ξ, X.IsSenOperatorAtValuationAtEveryPrime ρ V Θ → X.IsSenOperatorAtValuationAtEveryPrime ρ V Ξ → Θ = Ξ) ∧
  ∀ w, X.IsHodgeTateAtValuation ρ V w ↔ ∃ Θ, X.IsSenOperatorAtValuationAtEveryPrime ρ V Θ ∧ ∃ P : GL (Fin d) ℂ_[p], Θ * P = P * Matrix.diagonal fun i => (w i : ℂ_[p])

def SenOperatorsOnChartAtEveryPrime : Prop := ForAllCharts₂AtEveryPrime fun p _ X c => ∀ d S (ρ : _ → Matrix (Fin d) (Fin d) ℤ_[p]), X.IsFixingGroupRep S ρ → X.IsUnramifiedAtPlaces S ρ (c.τ 0) c.Y0 → ∃ Θ θ : X.ValuationRings → Matrix (Fin d) (Fin d) ℂ_[p],
  (∀ i j, ∀ η > 0, ∃ f, c.IsApproximatedBy₂ (Θ · i j) η f) ∧ ∀ V ∈ c.Y0, Θ V * θ V = θ V * Θ V + θ V ∧ (∃ β : ℂ_[p], X.IsSenOperatorAtValuationAtEveryPrime ρ V (Θ V + β • θ V)) ∧
    ∀ C : Matrix (Fin d) (Fin d) ℚ_[p], (∀ s ∈ X.PointwiseFixingSubgroup S, Commute C ((ρ s).map (↑))) → Commute (C.map (algebraMap _ _)) (Θ V) ∧ Commute (C.map (algebraMap _ _)) (θ V)

def ChartCoverExistsAtEveryPrime : Prop := ForAllClosedCurveFieldsAtEveryPrime fun p _ X => ∀ t (B : Set (Qb p)), Transcendental (Qb p) t → B.Finite → ∃ (n : ℕ) (c : Fin n → AnnulusChart X), ChartsCoverLine t B c

def ChartCoverGluingAtEveryPrime : Prop := ForAllClosedCurveFieldsAtEveryPrime fun p _ X => ∀ t B n (c : Fin n → AnnulusChart X) (f : Fin n → X.Ω) (m : ℕ) (δ M : ℝ), ChartsCoverLine t B c → (∀ i, f i ∈ (Qb p)⟮t⟯ ∧ ∀ V ∈ (c i).Y0, f i ∈ V ∧ ‖X.ev V (f i)‖ ≤ M * max 1 ‖X.ev V t‖ ^ m) →
  0 ≤ δ → (∀ i j, ∀ V ∈ (c i).Y0 ∩ (c j).Y0, ‖X.ev V (f i) - X.ev V (f j)‖ ≤ δ) → ∃ q : (Qb p)[X], q.natDegree ≤ m ∧ ∀ i, ∀ V ∈ (c i).Y0, ‖q.eval (X.ev V t) - X.ev V (f i)‖ ≤ δ

def S2AtEveryPrime : Prop := ForAllClosedCurveFieldsAtEveryPrime fun p _ X => ∀ t B n (c : Fin n → AnnulusChart X) (φ : X.ValuationRings → ℂ_[p]) (S : Set X.Ω), ChartsCoverLine t B c → S.Finite → (∀ V, φ V = 0 ∨ φ V = 1) →
  (∀ i, ∀ η > 0, ∃ f ∈ adjoin (Qb p) S, (c i).IsApproximatedBy₂ φ η f) → ∀ V ∈ X.PP t Bᶜ, ∀ W ∈ X.PP t Bᶜ, φ V = φ W

def S1AtEveryPrime : Prop := ForAllClosedCurveFieldsAtEveryPrime fun p _ X => ∀ t B n (c : Fin n → AnnulusChart X) (φ : X.ValuationRings → ℂ_[p]) (η : ℝ), ChartsCoverLine t B c → (∀ i, ∃ f, (c i).IsApproximatedBy₂ φ η f) → ∀ V ∈ X.PP t Bᶜ, ∀ W ∈ X.PP t Bᶜ, ‖φ V - φ W‖ ≤ η

def ShiftInvarianceOverLineAtEveryPrime : Prop := ForAllClosedCurveFieldsAtEveryPrime fun p _ X => ∀ d S (ρ : _ → Matrix (Fin d) (Fin d) ℤ_[p]) t (B : Set (Qb p)), X.IsFixingGroupRep S ρ → Transcendental (Qb p) t → B.Finite → X.IsUnramifiedAtPlaces S ρ t (X.PP t Bᶜ) → ∀ V ∈ X.PP t Bᶜ,
  (∃! Θ, X.IsSenOperatorAtValuationAtEveryPrime ρ V Θ) ∧ ∀ W ∈ X.PP t Bᶜ, (∀ Θ Ξ, X.IsSenOperatorAtValuationAtEveryPrime ρ V Θ → X.IsSenOperatorAtValuationAtEveryPrime ρ W Ξ → Θ.charpoly = Ξ.charpoly ∧ ∀ 𝒞 Φ, (∀ C ∈ 𝒞, ∀ s ∈ X.PointwiseFixingSubgroup S, Commute C ((ρ s).map (↑))) →
    IsShiftInvariant 𝒞 Θ.charpoly Φ → Φ.eval (fun i => Θ i.1 i.2) = Φ.eval fun i => Ξ i.1 i.2) ∧ ∀ w, X.IsHodgeTateAtValuation ρ V w → X.IsHodgeTateAtValuation ρ W w

def UnramifiedCoordinateExistsAtEveryPrime : Prop := ForAllClosedCurveFieldsAtEveryPrime fun p _ X => ∀ (L : IntermediateField (Qb p) X.Ω) (D : Set (ValuationSubring L)) V, L.FG → L ≠ ⊥ → D.Finite → IsPlaceTrivialOnConstants ℚ_[p] V → V.comap (algebraMap L _) ∉ D →
  ∃ t ∈ L, ∃ B : Set (Qb p), Transcendental (Qb p) t ∧ B.Finite ∧ V ∈ X.PP t Bᶜ ∧ ∀ W ∈ X.PP t Bᶜ, W.comap (algebraMap L _) ∉ D ∧ ∀ s ∈ X.PointwiseFixingSubgroup (insert t X.ConstantField₃), s • W = W → s ∈ X.PointwiseFixingSubgroup L

def ShiftInvariantConstantAtEveryPrime : Prop := ForAllCurveRepresentationsUnramifiedOutsideAtEveryPrime fun p _ _ _ _ _ _ _ _ ρ O => ∀ V ∈ O, ∀ W ∈ O, ∀ Θ Ξ 𝒞 Φ, SenAtEveryPrime p ρ V Θ → SenAtEveryPrime p ρ W Ξ → (∀ C ∈ 𝒞, ∀ s, Commute C ((ρ s).1.map (↑))) → IsShiftInvariant 𝒞 Θ.charpoly Φ →
  Φ.eval (fun i => Θ i.1 i.2) = Φ.eval fun i => Ξ i.1 i.2

end ProPGrothendieck.SenTheoryCharts
