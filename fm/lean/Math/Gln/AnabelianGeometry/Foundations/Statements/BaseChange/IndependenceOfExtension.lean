import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.NormAndCharacters
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
def IndependentOfExtensionClaim := ForAllConstantExtensions fun ka K _ _ _ X _ _ k => ∀ (γ e : GL (Fin k) K) δ (x : P ka K) (c : TwistedCentralizer₂ X δ), IsEllipticNormPair X γ δ → io X e = c.1 → (c ∈ TwistedCentralizerUnits X x δ ↔ HasIntegralCharpolyDetValuation x e 0)
def UniformStableLatticeDepth := ForAllConstantExtensions fun ka K _ _ _ X _ _ k => ∀ (γ : GL (Fin k) K) (x : P ka K) (N : ℕ), Irreducible γ.val.charpoly → ∃ c : ℕ, ∀ ε g : G X k, Commute (io X γ) ε → ε ∈ Kb X x c →
  IsIntegralAbove₂ X x (g⁻¹ * io X γ * g) → g⁻¹ * ε * g ∈ Kb X x N
def CommutantBoundUniformInElement := ForAllConstantExtensions fun ka K _ _ _ X _ _ k => ∀ (γ : GL (Fin k) K) δ (x : P ka K) (c : ℕ), IsEllipticNormPair X γ δ → ∃ c' : ℕ, ∀ η, Commute (io X γ) η → (io X γ)⁻¹ * TwistedNorm₃ X η ∈ Kb X x c' →
  ∃ u, Commute (io X γ) u ∧ η⁻¹ * (u⁻¹ * δ * tg X u) ∈ Kb X x c
def CharpolyNearUnipotentClaim := ForAllConstantExtensions fun ka K _ _ _ X _ _ k => ∀ (γ : GL (Fin k) K) (x : P ka K) (c : ℕ), (∀ i < k, x.1.valuation ((γ.val - 1).charpoly.coeff i) < 1) → ∃ η : G X k,
  η.val - 1 ∈ Submodule.span X.kb (Set.range fun i : ℕ => ((io X γ).val - 1) ^ (i + 1)) ∧ (io X γ)⁻¹ * TwistedNorm₃ X η ∈ Kb X x c
def OnePlusIdealIndexAndLang : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] k (x : P ka K) (N : ℤ) (J : NonUnitalMatrixSubalgebra ka K k), IsNilpotentLevelSubalgebra x N J → ∃ e : ℕ, ∀ X : Ce ka K, X.IsValidConstantExtension →
  (∀ y ∈ Submodule.span X.kb ((fun y : Matrix (Fin k) (Fin k) K => y.map (algebraMap K X.L)) '' (J : Set (Matrix (Fin k) (Fin k) K))), ∃ g : G X k, g.val = 1 + y) ∧
  (∀ g : G X k, (g ∈ OnePlusExtendedSubalgebra X J ↔ g.val - 1 ∈ Submodule.span X.kb ((fun y : Matrix (Fin k) (Fin k) K => y.map (algebraMap K X.L)) '' (J : Set (Matrix (Fin k) (Fin k) K)))) ∧
    (tg X g ∈ OnePlusExtendedSubalgebra X J ↔ g ∈ OnePlusExtendedSubalgebra X J) ∧ (g⁻¹ * tg X g ∈ OnePlusExtendedSubalgebra X J → ∃ γ : GL (Fin k) K, (io X γ)⁻¹ * g ∈ OnePlusExtendedSubalgebra X J)) ∧ (∀ γ : GL (Fin k) K, io X γ ∈ OnePlusExtendedSubalgebra X J ↔ γ.val - 1 ∈ J) ∧
  Kb X x N ≤ OnePlusExtendedSubalgebra X J ∧ OnePlusExtendedSubalgebra X J ≤ Kb X x 0 ∧ (Kb X x N).relIndex (OnePlusExtendedSubalgebra X J) = Nat.card X.kb ^ e
def H2 := ForAllConstantExtensions fun _ _ _ _ _ X Om _ k => ∀ (V V' : P X.kb X.L) (j j' : ℤ) (φ : ExtendedMatrixFamily X k → Om), {c : G X k ⧸ Kx k V | (fj V j c.out : Om) ≠ 0}.Finite ∧
  (∀ c : G X k, ∀ h ∈ Kx k V, (fj V j (h * c) : Om) = fj V j c ∧ (fj V j (c * h) : Om) = fj V j c) ∧
  ((∀ g h : ExtendedMatrixFamily X k, (∀ W, W ≠ V → W ≠ V' → h W = 1) → IsInPrincipalCongruenceLevel 0 h → φ (g * h) = φ g) → j ≠ 0 → j' ≠ 0 → hk V j (hk V' j' φ) = hk V' j' (hk V j φ))
def K2 := ForAllConstantExtensions fun _ _ _ _ _ X Om _ k => ∀ N N' T (Φ : ExtendedMatrixFamily X k → Om) Φx (l : List (P X.kb X.L × ℤ)) u, IsPullbackDivisor X N N' → IsProductOfLocalFunctions X N T Φ Φx → (∀ a ∈ l, a.2 ≠ 0 ∧ ¬ liesOverSet X T a.1) → IsAdelicFamily u →
  (∀ h, IsInPrincipalCongruenceLevel N' h → kr l Φ (h * u) = kr l Φ u ∧ kr l Φ (u * h) = kr l Φ u) ∧ (∀ l', l.Perm l' → kr l' Φ u = kr l Φ u) ∧ (∀ V j, j ≠ 0 → ¬ liesOverSet X T V → kr ((V, j) :: l) Φ u = hk V (-j) (kr l Φ) u) ∧
  ∀ g, IsAdelicFamily g → {δ : G X k | kr l Φ (g⁻¹ * cst δ * u) ≠ 0}.Finite
def ExistsChartOverExtension := ForAllCurveCharts fun ka K _ _ _ C _ S _ => ∀ X : Ce ka K, X.IsValidConstantExtension → ∃ C' : CoordinateChart X.L, C'.p = C.p ∧ C'.f = C.f * X.n ∧ IsAdmissibleCurveCoordinates C' X.kb {V | V.comap (algebraMap K X.L) ∈ S}
def ExtensionIndependenceImplications : Prop := E0 → ClosureApproximationDescent → (TwistedClassNorms → IndependentOfExtensionClaim) ∧ UniformStableLatticeDepth ∧ (AdjoinRingOverPlace → HilbertNinetyModulo → MatrixToTensorAlgebra → CommutantBoundUniformInElement) ∧ (Lo.Nrm → CharpolyNearUnipotentClaim ∧ OnePlusIdealIndexAndLang) ∧ (FunctionFieldLFunctionRoots.WeilDifferentialExists → TwoPlaceOperatorRelation → H2) ∧ (DistinctLegsProduct → SupportedCharpolySet → H2 → K2) ∧ ExistsChartOverExtension ∧ (TwistedClassNorms → OrbitalSumFiniteness → IndependentOfExtensionClaim → UniformStableLatticeDepth → CommutantBoundUniformInElement → CharpolyNearUnipotentClaim → OnePlusIdealIndexAndLang → L2)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
