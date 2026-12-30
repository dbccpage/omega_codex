import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.SumsInFreeVariables
noncomputable section
open Classical Polynomial Matrix Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
section
variable {F F' E : Type} [Field F] [Field F'] [Field E] [Algebra F F'] [Algebra F E] (s : F' ≃ₐ[F] F')
def tt : F' ⊗[F] E →ₐ[F] F' ⊗[F] E := Algebra.TensorProduct.map (s : F' →ₐ[F] F') (AlgHom.id F E)
def IsSemilocalOrder (A : Subalgebra F E) : Prop := Finite (MaximalSpectrum A) ∧ IsFractionRing A E ∧ ∀ c : A, c ≠ 0 → Finite (A ⧸ Ideal.span {c})
def IsSpanningLattice (A : Subalgebra F E) (Y : Submodule F' (F' ⊗[F] E)) : Prop := (∀ a ∈ A, ∀ y ∈ Y, 1 ⊗ₜ a * y ∈ Y) ∧ ∃ c : E, c ≠ 0 ∧ 1 ⊗ₜ c ∈ Y ∧ ∀ y ∈ Y, 1 ⊗ₜ c * y ∈ A.toSubmodule.baseChange F'
end
def ForAllFiniteFieldExtensions (H : (F F' E : Type) → [Field F] → [Field F'] → [Field E] → [Algebra F F'] → [Algebra F E] → (F' ≃ₐ[F] F') → Subalgebra F E → Prop) : Prop :=
  ∀ (F F' E : Type) [Field F] [Field F'] [Finite F'] [Field E] [Algebra F F'] [Algebra F E] (s : F' ≃ₐ[F] F') (A : Subalgebra F E), Subgroup.zpowers s = ⊤ → IsSemilocalOrder A → H F F' E s A
def HilbertNinetyModulo := ForAllFiniteFieldExtensions fun F F' E _ _ _ _ _ s R => IsPrincipalIdealRing R → ∀ c ∈ (⊥ : Ideal R).jacobson, ∀ (ε : F' ⊗[F] E), ∀ r ∈ R.toSubmodule.baseChange F',
  nm (tt s) (Module.finrank F F') ε = 1 + 1 ⊗ₜ (c : E) * r → ∃ u : F' ⊗[F] E, ∃ r' ∈ R.toSubmodule.baseChange F', IsUnit u ∧ ε * tt s u = u * (1 + 1 ⊗ₜ (c : E) * r')
def TwistedInvariantModuleDescent := ForAllFiniteFieldExtensions fun F F' E _ _ _ _ _ s A => Module.Finite A (integralClosure A E) → ∀ (γ : Aˣ) (δ : F' ⊗[F] E), nm (tt s) (Module.finrank F F') δ = 1 ⊗ₜ ((γ : A) : E) →
  ∃ u : F' ⊗[F] E, IsUnit u ∧ ∀ Y, IsSpanningLattice A Y → ((∀ y, δ * tt s y ∈ Y ↔ y ∈ Y) ↔ ∃ Y₀ : Submodule F E, ∀ y, u * y ∈ Y ↔ y ∈ Y₀.baseChange F')
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
section
variable (X : Ce ka K) (x : P ka K) (γ : GL (Fin k) K)
def IsIntegralAbove₂ (g : G X k) : Prop := ∀ V, liesOverPlace₄ X x V → ∀ a b, g.val a b ∈ V.1
def cl (c : G X k ⧸ Kb X x 0) : Set (G X k ⧸ Kb X x 0) := {c' | ∃ N : ℕ, IsIntegralAbove₂ X x (c.out⁻¹ * io X γ ^ N * c'.out) ∧ IsIntegralAbove₂ X x (c'.out⁻¹ * io X γ ^ N * c.out)}
def uc (δ : G X k) : Om := os (TwistedCentralizerUnits X x δ) fun Y : Set (G X k ⧸ Kb X x 0) =>
  if ∃ c, Y = cl X x γ c ∧ IsIntegralAbove₂ X x (c.out⁻¹ * io X γ * c.out) ∧ ((δ * tg X c.out : G X k) : G X k ⧸ Kb X x 0) ∈ Y then 1 else 0
def HasIntegralCharpolyDetValuation (j : ℤ) : Prop := (∀ i, γ.val.charpoly.coeff i ∈ x.1) ∧ ∀ t, B.IsUnif x t → x.1.valuation γ.val.det = x.1.valuation t ^ j
end
def AdjoinRingOverPlace : Prop := ∀ (ka K E : Type) [Field ka] [Finite ka] [Field K] [Field E] [Algebra ka K] [Algebra K E] [Algebra ka E] [IsScalarTower ka K E] [FiniteDimensional K E] (x : P ka K) (A : Subalgebra ka E),
  B.IsFunField ka K → (∀ a ∈ x.1, algebraMap K E a ∈ A) → Algebra.adjoin K (A : Set E) = ⊤ → IsSemilocalOrder A ∧ Module.Finite A (integralClosure A E) ∧ IsPrincipalIdealRing (integralClosure A E)
def LocalUnitCountComparison := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ (x : P ka K) (γ : GL (Fin k) K) δ j, IsEllipticNormPair X γ δ → HasIntegralCharpolyDetValuation x γ j → (uc X x γ δ : Om) = uc (one ka K) x γ γ
def LA : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (Om : Type) [Field Om] [CharZero Om] k (x : P ka K) (γ : GL (Fin k) K) (j₀ : ℤ), 0 < j₀ → Irreducible γ.val.charpoly → HasIntegralCharpolyDetValuation x γ j₀ →
  ∃ κ : ℕ, ∀ (X : Ce ka K) V (j : ℤ), X.IsValidConstantExtension → liesOverPlace₄ X x V → j₀ * x.deg = j * X.n * V.deg → (κ ≠ 0 → IsLocalNormUpToUnit X x γ) ∧ ∀ δ, IsEllipticNormPair X γ δ → (LocalOrbitalSum X x 0 δ (lg X x V j) : Om) = κ * uc X x γ δ
def LegBiinvariance := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ (x : P ka K) V (j j₀ : ℤ), liesOverPlace₄ X x V → j₀ * x.deg = j * X.n * V.deg → IsBiinvariantCompactSupport X x 0 (lg X x V j : G X k → Om) ∧ ∀ (γ : GL (Fin k) K) δ, IsEllipticNormPair X γ δ →
  (0 < j → ¬ HasIntegralCharpolyDetValuation x γ j₀ → (LocalOrbitalSum X x 0 δ (lg X x V j) : Om) = 0) ∧ ∃ δ', IsEllipticNormPair X γ⁻¹ δ' ∧ (LocalOrbitalSum X x 0 δ (lg X x V (-j)) : Om) = LocalOrbitalSum X x 0 δ' (lg X x V j)
section
variable (ka) (C : CoordinateChart K) [Fact C.p.Prime] (σ : Type)
def R1 (h : (X : Ce ka K) → (σ → X.kb) → HR.Qb) : Prop := ∃ h', R0 C σ h' ∧ ∀ (X : Ce ka K) ι a, X.IsValidConstantExtension → h' X.n (cv X ι ∘ a) = h X a
def D1 (Q : (X : Ce ka K) → (σ → X.kb) → Prop) : Prop := R1 ka C σ fun X a => if Q X a then 1 else 0
def IsPolynomialFamily₂ (f : (X : Ce ka K) → (σ → X.kb) → X.L) : Prop := ∃ l : List (MvPolynomial σ ka × K), ∀ X a, X.IsValidConstantExtension → f X a = (l.map fun y => MvPolynomial.aeval a y.1 • algebraMap K X.L y.2).sum
variable {ka σ} (T : Finset (P ka K))
def IsPolynomialModuleFamily (s₀ : K) (Q : (X : Ce ka K) → (σ → X.kb) → Prop) (M : (X : Ce ka K) → (σ → X.kb) → AffineRingSubmodule X T k) : Prop := D1 ka C σ Q ∧
  (∃ (r : ℕ) (g : (X : Ce ka K) → (σ → X.kb) → Fin r → Fin k → X.L) (s : (X : Ce ka K) → (σ → X.kb) → X.L), (∀ i j, IsPolynomialFamily₂ ka σ fun X a => g X a i j) ∧ IsPolynomialFamily₂ ka σ s ∧ ∀ X a, X.IsValidConstantExtension → Q X a →
    M X a = Submodule.span _ (Set.range (g X a)) ∧ (∀ v ∈ M0 X T k, s X a • v ∈ M X a) ∧ ∀ x ∈ T, ∀ V, liesOverPlace₄ X x V → V.1.valuation (s X a) = V.1.valuation (algebraMap K X.L s₀)) ∧
  ∀ (τ : Type) (e : σ → τ) (v : (X : Ce ka K) → (τ → X.kb) → Fin k → X.L), (∀ j, IsPolynomialFamily₂ ka τ fun X a => v X a j) → D1 ka C τ fun X a => Q X (a ∘ e) ∧ v X a ∈ M X (a ∘ e)
end
def K1 := ForAllCurveCharts fun ka K _ _ _ C _ _ _ => ∀ (σ τ : Type) [Fintype τ], (∀ h h', R1 ka C σ h → R1 ka C σ h' → R1 ka C σ (fun X a => h X a + h' X a) ∧ R1 ka C σ fun X a => h X a * h' X a) ∧
  (∀ h, R1 ka C (σ ⊕ τ) h → R1 ka C σ fun X a => ∑ᶠ z : τ → X.kb, h X (Sum.elim a z)) ∧ (∀ h (p : τ → MvPolynomial σ ka), R1 ka C τ h → R1 ka C σ fun X a => h X fun i => MvPolynomial.aeval a (p i)) ∧
  ∀ f : (X : Ce ka K) → (σ → X.kb) → X.L, IsPolynomialFamily₂ ka σ f → (∀ f', IsPolynomialFamily₂ ka σ f' → IsPolynomialFamily₂ ka σ (fun X a => f X a + f' X a) ∧ IsPolynomialFamily₂ ka σ fun X a => f X a * f' X a) ∧ IsPolynomialFamily₂ ka σ (fun X a => X.θ (f X a)) ∧
    D1 ka C σ (fun X a => f X a = 0) ∧ ∀ x : P ka K, D1 ka C σ fun X a => ∀ V, liesOverPlace₄ X x V → f X a ∈ V.1
def CodimensionModuleCharts := ForAllCurveCharts fun ka K _ _ _ C _ _ T => ∀ k c : ℕ, ∃ (n m : ℕ) (s₀ : K) (Q : Fin n → (X : Ce ka K) → (Fin m → X.kb) → Prop) (M : Fin n → (X : Ce ka K) → (Fin m → X.kb) → AffineRingSubmodule X T k), s₀ ≠ 0 ∧
  (∀ i, IsPolynomialModuleFamily C T s₀ (Q i) (M i)) ∧ ∀ (X : Ce ka K) (L : AffineRingSubmodule X T k), X.IsValidConstantExtension → ((L ≤ M0 X T k ∧ ix X T L (M0 X T k) = Nat.card X.kb ^ c) ↔ ∃ i a, Q i X a ∧ M i X a = L) ∧
    ∀ i a i' a', Q i X a → Q i' X a' → M i X a = M i' X a' → i = i' ∧ a = a'
def ModuleIndexDegree := ForAllConstantExtensions fun ka K _ _ _ X _ _ k => ∀ (T : Finset (P ka K)) (A A' : AffineRingSubmodule X T k) (δ : G X k) (D : B.HDiv X.kb X.L) (a b : ℕ), T.Nonempty → A ≤ M0 X T k → A' ≤ M0 X T k → ix X T A (M0 X T k) = Nat.card X.kb ^ a →
  ix X T A' (M0 X T k) = Nat.card X.kb ^ b → (∀ V t, B.IsUnif V t → if ∃ x ∈ T, liesOverPlace₄ X x V then V.1.valuation δ.val.det = V.1.valuation t ^ D V else D V = 0) → D.deg = b - a →
  (∀ v ∈ A', δ.val *ᵥ v ∈ A) → ∀ v, δ.val *ᵥ v ∈ A ↔ v ∈ A'
def CoprimePlaceDegrees : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (T : Finset (P ka K)), B.IsFunField ka K → ∃ D : B.HDiv ka K, D.deg = 1 ∧ ∀ x ∈ T, D x = 0
def CuspidalTypesImplication : Prop := CoprimePlaceDegrees → CuspFormsFiniteSupport → HoweIwahoriTypeLine → SatakeTypeRealization
def DescentImplications : Prop := (Lo.Nrm → HilbertNinetyModulo) ∧ (Lo.Nrm → HilbertNinetyModulo → TwistedInvariantModuleDescent) ∧ (E0 → ClosureApproximationDescent → TwistedClassNorms → AdjoinRingOverPlace → (HilbertNinetyModulo → CloseNormsCloseTwistedClasses) ∧ OrbitalSumFiniteness ∧ (TwistedInvariantModuleDescent → LocalUnitCountComparison) ∧ (OrbitalSumFiniteness → LocalUnitCountComparison → L1) ∧ (OrbitalSumFiniteness → SymmetricFunctionAlgebra.PosetMoebiusVanishing → MoebiusInversionSemilinear → SubspaceSumOverFiniteField → OrbitSumFreeComplement → LA) ∧ LegBiinvariance ∧ (LocalUnitCountComparison → LA → LegBiinvariance → L3)) ∧
  (FreeVariableSumClosure → E0 → PointsAreDegreeOnePlaces → K1) ∧ (HermiteNormalForm → E0 → AffineRingFree → K1 → CodimensionModuleCharts) ∧ (E0 → E1 → ModuleIndexDegree) ∧ (E0 → E1 → PointsAreDegreeOnePlaces → FreeVariableSumClosure → K1 → CodimensionModuleCharts → ModuleIndexDegree → BaseWeightInCoordinates → C2)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
