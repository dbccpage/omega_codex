import Mathlib
noncomputable section
open Classical Matrix Filter MvPolynomial
namespace PadicSections.G.HodgeTateEtaleChartDefinitions
section D
variable {K 𝓔 : Type} [NontriviallyNormedField K] [NormedField 𝓔] [NormedAlgebra K 𝓔] {d r : ℕ} {I : Type}
def IsDiscreteWithFrobeniusLift (A : Type) [NormedField A] (Q : ℕ) (p : ℝ) (V : A → A) : Prop := 0 < p ∧ p < 1 ∧ (∃ l f : ℕ, l.Prime ∧ 0 < f ∧ Q = l ^ f ∧ ‖(l : A)‖ < 1) ∧
  ∀ x : A, (‖x‖ < 1 → ‖x‖ ≤ p) ∧ ‖V x‖ = ‖x‖ ∧ (‖x‖ ≤ 1 → ‖V x - x ^ Q‖ < 1)
def IsFrobeniusDerivationField (Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔) : Prop :=
  CompleteSpace 𝓔 ∧ IsUltrametricDist 𝓔 ∧ IsDiscreteWithFrobeniusLift 𝓔 Q ‖ϖ‖ V ∧ ∀ x, ‖U x‖ ≤ ‖x‖ ∧ (∀ m, U (V x * m) = x * U m) ∧ ∀ i, ‖δ i x‖ ≤ ‖x‖
def HasBoundedCoefficients₂ (f : MvPowerSeries (Fin d) K) : Prop := ∃ t : ℝ, ∀ n, ‖f n‖ ≤ t
def IsBoundedSeriesEmbedding (Q : ℕ) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔) (s : MvPowerSeries (Fin d) K → 𝓔) : Prop :=
  s 1 = 1 ∧ ∀ f g, HasBoundedCoefficients₂ f → HasBoundedCoefficients₂ g → s (f + g) = s f + s g ∧ s (f * g) = s f * s g ∧ (∀ c : K, s (c • f) = c • s f) ∧
    (∀ t : ℝ, ‖s f‖ ≤ t ↔ ∀ n, ‖f n‖ ≤ t) ∧ ((∀ n, g n = f (Q • n)) → U (s f) = s g ∧ ((∀ n, f n ≠ 0 → ∃ n', n = Q • n') → V (s g) = s f)) ∧
    ∀ i, (∀ n, g n = n i • f n) → δ i (s f) = s g
def IntegralPolynomialValues (Y : I → 𝓔) : Set 𝓔 := {x | ∃ P : MvPolynomial I K, (∀ α, ‖P.coeff α‖ ≤ 1) ∧ x = aeval Y P}
def Lr (Y : I → 𝓔) (ρ s t : ℝ) : Set 𝓔 :=
  closure {x | ∃ P : MvPolynomial I K, (∀ α, ‖P.coeff α‖ ≤ s ∧ ‖P.coeff α‖ * ρ ^ α.degree ≤ t) ∧ x = aeval Y P}
def SmallValuesDivisibleByUniformizer (ϖ : K) (Y : I → 𝓔) : Prop := (∀ i, ‖Y i‖ ≤ 1) ∧ ∀ x ∈ IntegralPolynomialValues (K := K) Y, ‖x‖ < 1 → ∃ b ∈ IntegralPolynomialValues (K := K) Y, x = ϖ • b
def HasUnitJacobian (δ : Fin d → Derivation K 𝓔 𝓔) (y : Fin d → 𝓔) : Prop := (∀ i, ‖y i‖ ≤ 1) ∧ ‖(of fun i j => δ i (y j)).det‖ = 1
def IsAlgebraicOverCoordinates (K : Type) [Field K] [Algebra K 𝓔] (y : Fin d → 𝓔) (x : 𝓔) : Prop := IsAlgebraic (Algebra.adjoin K (Set.range y)) x
def ym {Q : ℕ} (y : Fin d → 𝓔) (c : Fin d → Fin Q) : 𝓔 := ∏ i, y i ^ (c i : ℕ)
def IsEtaleChartData (Q : ℕ) (ϖ : K) (y : Fin d → 𝓔) (X : Fin r → 𝓔) : Prop := SmallValuesDivisibleByUniformizer ϖ (Sum.elim y X) ∧
  (∃ (f : Fin r → MvPolynomial (Fin d ⊕ Fin r) K) (A : Matrix (Fin r) (Fin r) 𝓔), ∀ a, (∀ α, ‖(f a).coeff α‖ ≤ 1) ∧
    aeval (Sum.elim y X) (f a) = 0 ∧ ∀ b, A a b ∈ IntegralPolynomialValues (K := K) (Sum.elim y X) ∧
      ‖(A * (of fun a b => aeval (Sum.elim y X) (pderiv (Sum.inr b) (f a))) - 1) a b‖ < 1) ∧
  ∀ x ∈ IntegralPolynomialValues (K := K) (Sum.elim y X), ∃ b : (Fin d → Fin Q) → 𝓔, (∀ c, b c ∈ IntegralPolynomialValues (K := K) (Sum.elim y X)) ∧ ‖x - ∑ c, b c ^ Q * ym y c‖ < 1
def H1 (Q : ℕ) (ϖ : K) (V : 𝓔 → 𝓔) (Y : I → 𝓔) : Prop :=
  ∃ (C : ℕ), ∃ ρ₀ > (1 : ℝ), ∀ ρ > 1, ρ ≤ ρ₀ → ∀ i, V (Y i) - Y i ^ Q ∈ Lr (K := K) Y ρ ‖ϖ‖ (‖ϖ‖ * ρ ^ C)
variable {S : Type} [NormedAddCommGroup S] [NormedSpace K S]
def BoundedBackwardOrbitSet (T : S → S) (r : ℝ) (X : Submodule K S) : Set S :=
  {x | ∃ (t : ℝ) (z : ℕ → S), z 0 = x ∧ ∀ i, z i ∈ X ∧ T (z (i + 1)) = z i ∧ ‖z i‖ * r ^ i ≤ t}
def IsNonNormRadius (K : Type) [NormedField K] (r : ℝ) : Prop := 0 < r ∧ ∀ m > 0, ∀ c : K, r ^ m ≠ ‖c‖
def IsLimitOfFiniteSlopeSystems (T : ℕ → S → S) (X : ℕ → Submodule K S) (F : S) : Prop := ∃ (r t : ℝ) (R : ℕ) (φ : ℕ → ℕ) (b : ℕ → Fin R → S) (b₀ : Fin R → S),
  0 < r ∧ StrictMono φ ∧ Tendsto b atTop (nhds b₀) ∧ LinearIndependent K b₀ ∧ F ∈ Submodule.span K (Set.range b₀) ∧
  ∀ n, (Submodule.span K (Set.range (b n)) : Set S) = BoundedBackwardOrbitSet (T (φ n)) r (X (φ n)) ∧ ∀ z ∈ Submodule.span K (Set.range (b n)), ‖z‖ ≤ t * ‖T (φ n) z‖
def IsPolynomialGrowthFiltration {M : Type} [AddCommGroup M] [Module K M] (d : ℕ) (X : ℕ → Submodule K M) : Prop :=
  Monotone X ∧ ∃ C : ℕ, ∀ n, FiniteDimensional K (X n) ∧ Module.finrank K (X n) ≤ C * (n + 1) ^ d
def IsFilteredWithConnection (y : Fin d → 𝓔) (X : ℕ → Submodule K 𝓔) : Prop := IsPolynomialGrowthFiltration d X ∧ ∃ (c : ℕ) (J : 𝓔) (D : Fin d → 𝓔 →ₗ[K] 𝓔), J ≠ 0 ∧
  (∀ i (P : MvPolynomial (Fin d) K) m, D i (aeval y P * m) = aeval y (pderiv i P) * J * m + aeval y P * D i m) ∧
  ∀ n, ∀ m ∈ X n, J * m ∈ X (n + c) ∧ ∀ i, y i * m ∈ X (n + 1) ∧ D i m ∈ X (n + c)
def IsFinitelyGeneratedAfterLocalizing (y : Fin d → 𝓔) (X : ℕ → Submodule K 𝓔) {h : ℕ} (Δ : MvPolynomial (Fin d) K) (m : Fin h → 𝓔) : Prop := Δ ≠ 0 ∧ (∀ j, ∃ n, m j ∈ X n) ∧
  ∀ n, ∀ x ∈ X n, ∃ (e : ℕ) (P : Fin h → MvPolynomial (Fin d) K), aeval y Δ ^ e * x = ∑ j, aeval y (P j) * m j
end D
def E0 : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (d Q : ℕ) (ϖ : K), IsDiscreteWithFrobeniusLift K Q ‖ϖ‖ id →
  ∃ (𝓔 : Type) (_ : NormedField 𝓔) (_ : NormedAlgebra K 𝓔) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔) (s : _),
    IsFrobeniusDerivationField Q ϖ V U δ ∧ IsBoundedSeriesEmbedding Q V U δ s
def PerfectFieldDerivationStatement : Prop := ∀ (k L : Type) [Field k] [Field L] [Algebra k L] [PerfectField k] (d : ℕ) (y : Fin d → L) (δ : Fin d → Derivation k L L),
  (of fun i j => δ i (y j)).det ≠ 0 → AlgebraicIndependent k y ∧
    ∀ x : L, IsAlgebraic (IntermediateField.adjoin k (Set.range y)) x → IsSeparable (IntermediateField.adjoin k (Set.range y)) x
def DerivationFieldLemmaA : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), IsFrobeniusDerivationField Q ϖ V U δ → ∀ y, HasUnitJacobian δ y →
  (∀ (P : MvPolynomial (Fin d) K) (t : ℝ), ‖aeval y P‖ ≤ t → ∀ α, ‖P.coeff α‖ ≤ t) ∧ ∀ x, ‖x‖ ≤ 1 → IsAlgebraicOverCoordinates K y x →
    ∃ g : Polynomial 𝓔, (∀ i, g.coeff i ∈ IntegralPolynomialValues (K := K) y) ∧ ‖g.eval x‖ < 1 ∧ ‖g.derivative.eval x‖ = 1
def DerivationFieldLemmaB : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), IsFrobeniusDerivationField Q ϖ V U δ → ∀ y (T : Finset 𝓔), HasUnitJacobian δ y → (∀ x ∈ T, ‖x‖ ≤ 1 ∧ IsAlgebraicOverCoordinates K y x) →
  ∃ (r : ℕ) (X : Fin r → 𝓔), SmallValuesDivisibleByUniformizer ϖ (Sum.elim y X) ∧ (∀ a, IsAlgebraicOverCoordinates K y (X a)) ∧ ∀ x ∈ T, x ∈ IntegralPolynomialValues (K := K) (Sum.elim y X)
def DerivationFieldLemmaC : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), IsFrobeniusDerivationField Q ϖ V U δ → ∀ y (T : Finset 𝓔), HasUnitJacobian δ y → (∀ x ∈ T, ‖x‖ ≤ 1 ∧ IsAlgebraicOverCoordinates K y x) →
  ∃ (r : ℕ) (X : Fin r → 𝓔), IsEtaleChartData Q ϖ y X ∧ ∀ x ∈ T, x ∈ IntegralPolynomialValues (K := K) (Sum.elim y X)
def Lc : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), IsFrobeniusDerivationField Q ϖ V U δ → ∀ (I : Type) [Finite I] (Y : I → 𝓔) (ρ s t : ℝ), (∀ i, ‖Y i‖ ≤ 1) → 1 < ρ →
  IsCompact (Lr (K := K) Y ρ s t) ∧ (∀ ρ' > ρ, ∀ ε > (0 : ℝ), ∃ T : Finset 𝓔, ∀ x ∈ Lr (K := K) Y ρ' s t, ∃ z ∈ T, x - z ∈ Lr (K := K) Y ρ ε ε) ∧
  ∀ x ∈ Lr (K := K) Y ρ s t, ‖x‖ ≤ s ∧ (∀ c : K, c • x ∈ Lr (K := K) Y ρ (‖c‖ * s) (‖c‖ * t)) ∧ ∀ s' t', ∀ x' ∈ Lr (K := K) Y ρ s' t',
    x - x' ∈ Lr (K := K) Y ρ (max s s') (max t t') ∧ x * x' ∈ Lr (K := K) Y ρ (s * s') (t * t')
def DerivationFieldLemmaE : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), IsFrobeniusDerivationField Q ϖ V U δ → ∀ (r : ℕ) (y : Fin d → 𝓔) (X : Fin r → 𝓔), IsEtaleChartData Q ϖ y X →
  (∀ i, V (y i) ∈ IntegralPolynomialValues (K := K) (Sum.elim y X)) → H1 Q ϖ V (Sum.elim y X)
def DerivationFieldLemmaF : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), IsFrobeniusDerivationField Q ϖ V U δ → ∀ (r : ℕ) (y : Fin d → 𝓔) (X : Fin r → 𝓔) e, IsEtaleChartData Q ϖ y X → H1 Q ϖ V (Sum.elim y X) →
  e ∈ IntegralPolynomialValues (K := K) (Sum.elim y X) → ‖e - 1‖ < 1 → ∃ ρ₀ > (1 : ℝ), ∀ ρ > 1, ρ ≤ ρ₀ → ∃ t, ∀ x ∈ Lr (K := K) (Sum.elim y X) ρ 1 1,
    ∃ g : (Fin d → Fin Q) → 𝓔, (∀ c, g c ∈ Lr (K := K) (Sum.elim y X) (ρ ^ Q) 1 t) ∧ x = ∑ c, V (g c) * (e * ym y c)
def ClosedBoundedModuleBanachSpace : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (S : Type) [NormedAddCommGroup S] [NormedSpace K S]
    [IsUltrametricDist S] [CompleteSpace S] (L : AddSubgroup S), IsClosed (L : Set S) → (∀ x ∈ L, ‖x‖ ≤ 1 ∧ ∀ c : K, ‖c‖ ≤ 1 → c • x ∈ L) →
  ∃ (S' : Type) (_ : NormedAddCommGroup S') (_ : NormedSpace K S') (_ : IsUltrametricDist S') (_ : CompleteSpace S') (i : S' →L[K] S),
    Function.Injective i ∧ i '' Metric.closedBall 0 1 = L
def DerivationFieldLemmaG : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), IsFrobeniusDerivationField Q ϖ V U δ → ∀ y e (X : ℕ → Submodule K 𝓔) (h : ℕ) Δ (m : Fin h → 𝓔), HasUnitJacobian δ y → IsFinitelyGeneratedAfterLocalizing y X Δ m →
  Monotone X → (∀ i, IsAlgebraicOverCoordinates K y (V (y i))) → IsAlgebraicOverCoordinates K y e → ‖e - 1‖ < 1 → (∀ n, ∀ x ∈ X n, U (e ^ n * x) ∈ X n ∧ ∀ i, y i * x ∈ X (n + 1)) →
  ∃ (S : Type) (_ : NormedAddCommGroup S) (_ : NormedSpace K S) (_ : IsUltrametricDist S) (_ : CompleteSpace S) (i : S →L[K] 𝓔)
    (T ε : S →L[K] S), Function.Injective i ∧ (∀ n, ∀ x ∈ X n, x ∈ Set.range i) ∧ IsCompactOperator T ∧
    (∀ x, i (T x) = U (i x) ∧ i (ε x) = e * i x) ∧ Tendsto (fun n => ε ^ Q ^ n) atTop (nhds 1)
def DerivationFieldLemmaH : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), IsFrobeniusDerivationField Q ϖ V U δ → ∀ (y : Fin d → 𝓔) (X : ℕ → Submodule K 𝓔), AlgebraicIndependent K y → IsPolynomialGrowthFiltration d X →
  (∀ n, ∀ m ∈ X n, ∀ i, y i * m ∈ X (n + 1)) →
  FiniteDimensional (IntermediateField.adjoin K (Set.range y)) (Submodule.span (IntermediateField.adjoin K (Set.range y)) (⋃ n, (X n : Set 𝓔)))
def PrimePolynomialMonomialSetExists : Prop := ∀ (K : Type) [Field K] (d n : ℕ) (p : MvPolynomial (Fin (d + 1)) K), Prime p → ∃ T : Finset (Fin (d + 1) →₀ ℕ),
  (n + d).choose d ≤ T.card ∧ (∀ α ∈ T, α.degree ≤ n) ∧ ∀ P : MvPolynomial (Fin (d + 1)) K, P.support ⊆ T → p ∣ P → P = 0
def DerivationFieldLemmaI : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), IsFrobeniusDerivationField Q ϖ V U δ → ∀ (y : Fin d → 𝓔) (X : ℕ → Submodule K 𝓔), AlgebraicIndependent K y → IsFilteredWithConnection y X →
  ∃ (h : ℕ) (Δ : _) (m : Fin h → 𝓔), IsFinitelyGeneratedAfterLocalizing y X Δ m
def NormedSpaceOperatorLemma : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (S : Type) [NormedAddCommGroup S] [NormedSpace K S]
    [IsUltrametricDist S] [CompleteSpace S] (T : S →L[K] S) (r : ℝ), IsCompactOperator T → 0 < r →
  ∃ b : ℕ, ∀ (m : ℕ) (x : Fin m → S), LinearIndependent K x → (∀ a, x a ∈ BoundedBackwardOrbitSet T r (⊤ : Submodule K S)) → m ≤ b
def NormedSpaceOperatorStatement : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (S : Type) [NormedAddCommGroup S] [NormedSpace K S]
    [IsUltrametricDist S] [CompleteSpace S] (T : S →L[K] S) (r : ℝ), IsCompactOperator T → IsNonNormRadius K r →
  ∃ C : ℝ, ∀ (x : ℤ → S) (t t' : ℝ), (∀ i, ‖x i‖ ≤ t' * r ^ i ∧ ‖x (i + 1) - T (x i)‖ ≤ t * r ^ i) → ∀ i, ‖x i‖ ≤ C * t * r ^ i
def UltrametricNormedModuleStatement : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (S : Type) [NormedAddCommGroup S] [NormedSpace K S]
    [IsUltrametricDist S] [CompleteSpace S] (T : S →L[K] S) (r : ℝ) (X : Submodule K S), IsNonNormRadius K r → FiniteDimensional K X →
  (∀ x ∈ X, T x ∈ X) → ∀ x ∈ X, ∃ z ∈ BoundedBackwardOrbitSet T r X, ∃ t : ℝ, ∀ i : ℕ, ‖(T ^ i) (x - z)‖ ≤ t * r ^ i
def Zn : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (S : Type) [NormedAddCommGroup S] [NormedSpace K S]
    [IsUltrametricDist S] [CompleteSpace S] (T : ℕ → S →L[K] S) (T₀ : S →L[K] S) (X : ℕ → Submodule K S) (F : S) (p : Polynomial K),
  IsCompactOperator T₀ → Tendsto T atTop (nhds T₀) → (∀ n, FiniteDimensional K (X n) ∧ F ∈ X n ∧ ∀ x ∈ X n, T n x ∈ X n) →
  p.coeff 0 ≠ 0 → Polynomial.aeval T₀ p F = 0 → IsLimitOfFiniteSlopeSystems (fun n => T n) X F
def DerivationFieldMainStatement : Prop := ∀ (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [ProperSpace K] [CharZero K] (𝓔 : Type) [NormedField 𝓔] [NormedAlgebra K 𝓔]
    (d Q : ℕ) (ϖ : K) (V : 𝓔 →ₐ[K] 𝓔) (U : 𝓔 →ₗ[K] 𝓔) (δ : Fin d → Derivation K 𝓔 𝓔), IsFrobeniusDerivationField Q ϖ V U δ → ∀ y e F (X X' : ℕ → Submodule K 𝓔), HasUnitJacobian δ y → IsFilteredWithConnection y X → IsPolynomialGrowthFiltration d X' →
  (∀ n n', ∀ x ∈ X' n, ∀ x' ∈ X' n', x * x' ∈ X' (n + n')) → e⁻¹ ∈ X' 1 → (∀ i, y i ∈ X' 1 ∧ V (y i) / e ∈ X' 1) → ‖e - 1‖ < 1 →
  (∀ n, ∀ x ∈ X n, U (e ^ n * x) ∈ X n) → F ∈ X 0 → (∃ p : Polynomial K, p.coeff 0 ≠ 0 ∧ Polynomial.aeval U p F = 0) →
  IsLimitOfFiniteSlopeSystems (fun n x => U (e ^ Q ^ n * x)) (fun n => X (Q ^ n)) F
end PadicSections.G.HodgeTateEtaleChartDefinitions
