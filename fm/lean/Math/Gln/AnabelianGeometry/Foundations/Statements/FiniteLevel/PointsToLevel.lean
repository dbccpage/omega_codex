import Gln.AnabelianGeometry.Foundations.Families.FrobeniusCounts.PrimeDivisibility
import Gln.AnabelianGeometry.Foundations.Families.FrobeniusCounts.Constructible
import Gln.AnabelianGeometry.Foundations.Statements.PurityGLn.PlacesAndPoints
noncomputable section
open Classical
namespace PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements
open Function PadicSections.G.FunctionFieldLanglands.LocalSystemEquidistribution PadicSections.G.FrobeniusCount
def ForAllAffineCharts (P : ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A], A → ℕ → (PadicAlgCl l →+* ℂ) → Prop) : Prop :=
  ∀ (ka kb : Type) [Field ka] [Field kb] [Algebra ka kb] (l : ℕ) [Fact l.Prime] (A : Type) [CommRing A] [IsDomain A] [Algebra ka A] (a : A) (d : ℕ) io,
    Base ka kb l → Nice ka A a → Algebra.trdeg ka A = d → P ka kb l A a d io
def IsUnitPowerSumUpToSaving (Q : ℝ) (u : ℕ → ℂ) : Prop := ∃ (C δ : ℝ) (a : ℂ →₀ ℤ), 0 < δ ∧ (∀ x ∈ a.support, ‖x‖ = 1) ∧ ∀ n, 1 ≤ n → ‖u n - a.sum fun x b => (b : ℂ) * x ^ n‖ ≤ C * (Q ^ n) ^ (-δ)
def X0 : Prop := ∀ Q : ℝ, 1 < Q → IsUnitPowerSumUpToSaving Q 0 ∧ ∀ (u v w : ℕ → ℂ) (c : ℤ) (γ : ℂ) (C : ℝ), IsUnitPowerSumUpToSaving Q u → IsUnitPowerSumUpToSaving Q v → ‖γ‖ ≤ 1 → (∀ n, 1 ≤ n → ‖w n - (c * γ ^ n * u n + v n)‖ ≤ C / Q ^ n) → IsUnitPowerSumUpToSaving Q w
def PureSystemPowerSumStatement : Prop := ForAllAffineCharts fun ka kb _ _ _ l _ A _ _ _ a d io => ∀ P : FunctionFieldLanglands.LocalSystemEquidistribution.LadicGaloisSystem l A, P.Unr kb ka a → P.Pure kb ka a io 0 →
  IsUnitPowerSumUpToSaving (Nat.card ka) fun n => (∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, io (P.tr n z)) / ((Nat.card ka : ℂ) ^ n) ^ d
def HomSystemPurityStatement : Prop := ForAllAffineCharts fun ka kb _ _ _ l _ A _ _ _ a _ io => ∀ P R R' : FunctionFieldLanglands.LocalSystemEquidistribution.LadicGaloisSystem l A, P.Hom R R' → R.IsNormalizedPureSystem ka kb a → R'.IsNormalizedPureSystem ka kb a → P.Unr kb ka a ∧ P.Pure kb ka a io 0 ∧
  ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, ‖io (R.tr n z)‖ ≤ R.d ∧ io (P.tr n z) = io (R.tr n z) * star (io (R'.tr n z))
def SingleStratumStatement : Prop := ForAllAffineCharts fun ka kb _ _ _ l _ A _ _ _ a d io => ∀ Λ (h : ℕ → (A →ₐ[ka] kb) → PadicAlgCl l) (C₀ : ℝ), IsCombinationOfNormalizedSystems Λ a h → (∀ n, 1 ≤ n → ∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, ‖io (h n z)‖ ^ 2 ≤ C₀) →
  (∃ C : ℝ, ∀ n, 1 ≤ n → ∀ z ∈ RationalPointsOfBasicOpen ka kb a n, ‖io (h n z)‖ ^ 2 ≤ C / ((Nat.card ka : ℝ) ^ n) ^ d) ∧ (Λ = ⊥ → IsUnitPowerSumUpToSaving (Nat.card ka) fun n => ((∑ᶠ z ∈ RationalPointsOfBasicOpen ka kb a n, ‖io (h n z)‖ ^ 2 : ℝ) : ℂ))
abbrev IsRationalPointOfDegree (ka : Type) {kb σ : Type} [Field kb] (n : ℕ) (z : σ → kb) : Prop := ∀ i, z i ^ Nat.card ka ^ n = z i
def StratificationStatement : Prop := ForallConstantFieldPairs fun ka kb _ _ _ l _ σ _ => ∀ Λ (h : ℕ → (σ → kb) → PadicAlgCl l) (io : PadicAlgCl l →+* ℂ) (C₀ : ℝ), IsGenericallySystemCombination ka Λ h → (∀ n, 1 ≤ n → ∑ᶠ (z : σ → kb) (_ : IsRationalPointOfDegree ka n z), ‖io (h n z)‖ ^ 2 ≤ C₀) →
  ∃ (N : ℕ) (π : (σ → kb) → Fin N) (d : Fin N → ℕ) (C : ℝ), (∀ i, d i = 0 → {z | π z = i}.Finite) ∧ (∀ n, 1 ≤ n → {z : σ → kb | IsRationalPointOfDegree ka n z}.Finite ∧
    (∀ i, ({z | π z = i ∧ IsRationalPointOfDegree ka n z}.ncard : ℝ) ≤ C * ((Nat.card ka : ℝ) ^ n) ^ d i) ∧ ∀ z, IsRationalPointOfDegree ka n z → ‖io (h n z)‖ ^ 2 ≤ C / ((Nat.card ka : ℝ) ^ n) ^ d (π z)) ∧
    (Λ = ⊥ → ∀ i, IsUnitPowerSumUpToSaving (Nat.card ka) fun n => ((∑ᶠ (z) (_ : π z = i ∧ IsRationalPointOfDegree ka n z), ‖io (h n z)‖ ^ 2 : ℝ) : ℂ))
def AffineChartPointsStatement : Prop := ForAllAffineCharts fun ka kb _ _ _ l _ A _ _ _ a d _ => (d = 0 → Finite (A →ₐ[ka] kb)) ∧ ∀ Λ (h : ℕ → (A →ₐ[ka] kb) → PadicAlgCl l) b, IsCombinationOfNormalizedSystems Λ a h → a ∣ b → b ≠ 0 → IsCombinationOfNormalizedSystems Λ b h
def CharacterRootsLinearRealisation : Prop := ∀ (W : Type) (L : ColouredFiniteLevelData W) (n : ℕ) (θ : AddChar L.B ℂ → Fin n → ℂ), L.ListsNormalizedRoots θ → (∃ τ : ((W → Fin n → ℂ) → ℂ) →ₗ[ℂ] L.B → ℂ, ∀ h, τ h = L.t θ h) ∧
  ∀ h (H : ℝ), (∀ g : W → Fin n → ℂ, (∀ w a, ‖g w a‖ = 1) → ‖h g‖ ≤ H) → ∑ᶠ x, ‖L.t θ h x‖ ^ 2 ≤ H ^ 2
def PermutationPolynomialExistence : Prop := ∀ (W : Type) (n : ℕ), (∀ (r : ℕ) (c : Fin r → W) (s : Equiv.Perm (Fin r)), c ∘ s = c → ∃ P : MvPolynomial (W × Fin n) ℤ, FrobeniusCount.IsHomogeneousColourSymmetric r P ∧ ev P = ps c s) ∧
  ∀ P : MvPolynomial (W × Fin n) ℤ, ∃ H : ℝ, ∀ g : W → Fin n → ℂ, (∀ w a, ‖g w a‖ = 1) → ‖ev P g‖ ≤ H
def FrobeniusClosureFieldStatement : Prop := ∀ (p n : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k], 0 < n → (∀ c : k, ∃ m, 0 < m ∧ c ^ p ^ m = c) →
  ∃ (ka : Subfield k) (l : ℕ) (_ : Fact l.Prime), Nat.card ka = p ^ n ∧ Base ka k l ∧ Nonempty (PadicAlgCl l ≃+* ℂ)
def ForAllLevelTraceFunctions (H : ∀ (O : FrobeniusCount.FrobeniusPointsOverGroup) (_ _ : ℕ), (∀ m, O.FrobeniusFixedSubgroup m → ℂ) → Prop) : Prop := ForallConstantFieldPairs fun ka kb _ _ _ l _ σ τ => ∀ (_ : PadicAlgCl l ≃+* ℂ) (O : FrobeniusCount.FrobeniusPointsOverGroup) (q e n₀ : ℕ) (φ : O.B → σ → kb) (ω : O.Y → τ → kb) κ (W : Type)
  (col : ∀ m, W → _) (θ : ∀ m, AddChar (O.FrobeniusFixedSubgroup m) ℂ → Fin n₀ → ℂ) (r : ℕ) P, O.IsCoordinateModel ka e φ ω → O.HasSquareRootPointCountError (Nat.card ka) e → Nat.card ka = q ^ e → O.Col col → (∀ m, 0 < m → (O.lv q κ col m).ListsNormalizedRoots (θ m)) →
    FrobeniusCount.IsHomogeneousColourSymmetric r P → H O q e fun m => (O.lv q κ col m).t (θ m) (ev P)
def MomentPowerSumStatement : Prop := ForAllLevelTraceFunctions fun O q e t => ∀ j : ℕ, ∃ (C δ : ℝ) (a : ℂ →₀ ℤ), 0 < δ ∧ (∀ z ∈ a.support, ‖z‖ = 1) ∧ ∀ m, 0 < m → ∃ Z : Finset (O.FrobeniusFixedSubgroup (e * m)), (Z.card : ℝ) ≤ C * ((q : ℝ) ^ (e * m)) ^ j ∧
  (∀ x ∉ Z, ‖t _ x‖ ^ 2 ≤ C / ((q : ℝ) ^ (e * m)) ^ (j + 1)) ∧ ‖((∑ x ∈ Z, ‖t _ x‖ ^ 2 : ℝ) : ℂ) - a.sum fun z b => (b : ℂ) * z ^ m‖ ≤ C * ((q : ℝ) ^ (e * m)) ^ (-δ)
def TraceBoundOffFiniteSet : Prop := ForAllLevelTraceFunctions fun O q e t => ∃ (C : ℝ) (Z : Set O.B), Z.Finite ∧ ∀ m, 0 < m → e ∣ m → ∀ x : O.FrobeniusFixedSubgroup m, x.1 ∉ Z → ‖t m x‖ ≤ C * ((q : ℝ) ^ m) ^ (-(1 / 2) : ℝ)
def TraceRealisationWithMeanSquare : Prop := ForAllLevelTraceFunctions fun O q e t => ∀ N : ℕ, ∃ (ka kb σ : Type) (_ : Field ka) (_ : Field kb) (_ : Algebra ka kb) (_ : Finite σ) (l : ℕ) (_ : Fact l.Prime) (io : PadicAlgCl l →+* ℂ) (φ : O.B → σ → kb)
  (f : ℕ → (σ → kb) → PadicAlgCl l) (C : ℝ), Base ka kb l ∧ Nat.card ka = q ^ e ∧ IsGenericallySystemCombination ka ⊥ f ∧ Injective φ ∧ ∀ n, 1 ≤ n → Finite (O.FrobeniusFixedSubgroup (e * n)) ∧ (∀ x, x ∈ O.FrobeniusFixedSubgroup (e * n) ↔ IsRationalPointOfDegree ka n (φ x)) ∧
    (∀ z, z ∉ Set.range φ → f n z = 0) ∧ ∑ᶠ (z : σ → kb) (_ : IsRationalPointOfDegree ka n z), ‖io (f n z)‖ ^ 2 ≤ C ∧ ∑ᶠ x : O.FrobeniusFixedSubgroup (e * n), ‖io (f n (φ x.1)) - t _ x‖ ≤ C / ((Nat.card ka : ℝ) ^ n) ^ N
def ModuliDescentStatement : Prop := ∀ (O : FrobeniusCount.FrobeniusPointsOverGroup) (m e n : ℕ) (ψ : AddChar (O.FrobeniusFixedSubgroup m) ℂ) (β : Fin n → ℂ), (∀ y, O.a (O.F y) = O.S (O.a y)) → (∀ i, 0 < i → ∑ a, β a ^ i = -∑ᶠ y : O.Pt (m * i), ψ (O.N m i (O.a y.1))) → 0 < e →
  ∃ ψ' : AddChar (O.FrobeniusFixedSubgroup (m * e)) ℂ, ∀ i, 0 < i → ∑ a, (β a ^ e) ^ i = -∑ᶠ y : O.Pt (m * e * i), ψ' (O.N (m * e) i (O.a y.1))
def FiniteSetToOneLevel : Prop := ∀ (O : FrobeniusCount.FrobeniusPointsOverGroup) (q : ℝ) (e₀ : ℕ) (t : ∀ m, O.FrobeniusFixedSubgroup m → ℂ) (Z : Set O.B) (C δ : ℝ), 1 ≤ q → 0 < e₀ → 0 < δ → Z.Finite → (∀ m, 0 < m → e₀ ∣ m → ∀ x : O.FrobeniusFixedSubgroup m, x.1 ∉ Z → ‖t m x‖ ≤ C * (q ^ m) ^ (-δ)) →
  (∀ e, 0 < e → e₀ ∣ e → ∀ x₀ : O.FrobeniusFixedSubgroup e, ∃ C δ : ℝ, 0 < δ ∧ ∀ n, 1 ≤ n → ∀ x : O.FrobeniusFixedSubgroup (e * n), x.1 = x₀.1 → ‖t _ x‖ ≤ C * ((q ^ e) ^ n) ^ (-δ)) →
  ∃ (e : ℕ) (C δ : ℝ), 0 < e ∧ 0 < δ ∧ ∀ m, 0 < m → e ∣ m → ∀ x, ‖t m x‖ ≤ C * (q ^ m) ^ (-δ)
def OfH : Prop := (Pts → Mean → PureSystemPowerSumStatement) ∧ (Pts → HomSystemPurityStatement) ∧ (Pts → Lin → PurityGeneralLinear.F4 → X0 → PureSystemPowerSumStatement → HomSystemPurityStatement → SingleStratumStatement) ∧ (Pts → Str → AffineChartPointsStatement → SingleStratumStatement → StratificationStatement) ∧ (X0 → StratificationStatement → HStr) ∧ (ModelFreeTraceStatement → CharacterRootsLinearRealisation → PermutationPolynomialExistence → TraceRealisationWithMeanSquare) ∧ (HStr → TraceRealisationWithMeanSquare → MomentPowerSumStatement)
end PadicSections.G.FiniteLevelTraceSums.PointsToLevelStatements
