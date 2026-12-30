import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.MoebiusFunction
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldLanglands.PoissonSummation
import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.OrbitSums
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics
structure Ce (ka K : Type) [Field ka] [Field K] [Algebra ka K] where
  (kb L : Type)
  [f1 : Field kb] [f2 : Field L] [a1 : Algebra ka kb] [a2 : Algebra K L] [a3 : Algebra kb L]
  θ : L ≃ₐ[K] L
  n : ℕ
attribute [instance] Ce.f1 Ce.f2 Ce.a1 Ce.a2 Ce.a3
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
abbrev one (ka K : Type) [Field ka] [Field K] [Algebra ka K] : Ce ka K := {kb := ka, L := K, θ := 1, n := 1}
def nm {M : Type} [Monoid M] (t : M → M) (n : ℕ) (δ : M) : M := ((List.range n).map fun i => t^[i] δ).prod
def fp (V : P ka K) (j : ℤ) (c : GL (Fin k) K) : Om := if h : ∃ M : Matrix (Fin k) (Fin k) V.1, M.map V.1.subtype = c.val ∧ ∀ t, B.IsUnif V t → V.1.valuation c.val.det = V.1.valuation t ^ j then
  ∏ i ∈ Finset.Ico 1 (k - (h.choose.map (IsLocalRing.residue V.1)).rank), (1 - (Nat.card ka : Om) ^ (V.deg * i)) else 0
def fj (V : P ka K) (j : ℤ) (c : GL (Fin k) K) : Om := if 0 ≤ j then fp V j c else fp V (-j) c⁻¹
def sc (k : ℕ) (s : Kˣ) : GL (Fin k) K := Units.map (Matrix.scalar (Fin k) : K →+* _).toMonoidHom s
variable (X : Ce ka K)
def Ce.IsValidConstantExtension : Prop := Finite X.kb ∧ B.IsFunField ka K ∧ B.IsFunField X.kb X.L ∧ Module.finrank ka X.kb = X.n ∧
  (∀ c : ka, algebraMap X.kb X.L (algebraMap ka _ c) = algebraMap K X.L (algebraMap ka K c)) ∧ (∀ c : X.kb, X.θ (algebraMap _ X.L c) = algebraMap _ X.L c ^ Nat.card ka) ∧
  Algebra.adjoin K (Set.range (algebraMap X.kb X.L)) = ⊤
abbrev G (k : ℕ) := GL (Fin k) X.L
abbrev ExtendedMatrixFamily (k : ℕ) := Fam X.kb X.L k
def tg : G X k →* G X k := GeneralLinearGroup.map (X.θ : X.L →+* X.L)
def io : GL (Fin k) K →* G X k := GeneralLinearGroup.map (algebraMap K X.L)
def TwistedNorm₃ (δ : G X k) : G X k := nm (tg X) X.n δ
def liesOverPlace₄ (x : P ka K) (V : P X.kb X.L) : Prop := V.1.comap (algebraMap K X.L) = x.1
def pl (V : P X.kb X.L) : P X.kb X.L := if h : ∃ W : P X.kb X.L, W.1 = V.1.comap (X.θ : X.L →+* X.L) then h.choose else V
def tf (g : ExtendedMatrixFamily X k) : ExtendedMatrixFamily X k := fun V => tg X (g (pl X V))
def IsPullbackDivisor (N : B.HDiv ka K) (N' : B.HDiv X.kb X.L) : Prop := ∀ x V, liesOverPlace₄ X x V → N' V = N x
def TwistedKernelTrace (N' : B.HDiv X.kb X.L) (d : ℤ) (Φ : ExtendedMatrixFamily X k → Om) (Y : Set (G X k)) : Om := DegreeClassIntegral N' d fun g => ∑ᶠ δ ∈ Y, Φ (g⁻¹ * cst δ * tf X g)
abbrev Tr (N' : B.HDiv X.kb X.L) (d : ℤ) (Φ : ExtendedMatrixFamily X k → Om) : Om := TwistedKernelTrace X N' d Φ Set.univ
def HasFiniteTwistedSupport (N' : B.HDiv X.kb X.L) (Φ : ExtendedMatrixFamily X k → Om) : Prop := ∀ d, {c : Cls N' k | IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d ∧ ∃ δ, Φ ((Quot.out c)⁻¹ * cst δ * tf X (Quot.out c)) ≠ 0}.Finite
def Sup (Φ : ExtendedMatrixFamily X k → Om) (δ : G X k) : Prop := ∃ g, IsAdelicFamily g ∧ Φ (g⁻¹ * cst δ * tf X g) ≠ 0
def IsEllipticSupported (Φ : ExtendedMatrixFamily X k → Om) : Prop := ∀ δ, Sup X Φ δ → ∀ Q : K[X], Q.map (algebraMap K X.L) = (TwistedNorm₃ X δ).val.charpoly → Irreducible Q
def IsEllipticNormPair (γ : GL (Fin k) K) (δ : G X k) : Prop := Irreducible γ.val.charpoly ∧ Commute (io X γ) δ ∧ TwistedNorm₃ X δ = io X γ
def TwistedCentralizer₂ (δ : G X k) : Subgroup (G X k) := Subgroup.closure {c | c * δ = δ * tg X c}
variable (x : P ka K)
def Kb (N : ℤ) : Subgroup (G X k) := Subgroup.closure {g | ∀ V, liesOverPlace₄ X x V → Cong V N g}
def TwistedCentralizerUnits (δ : G X k) : Subgroup (TwistedCentralizer₂ X δ) := Subgroup.closure {c | ∃ g, g⁻¹ * c.1 * g ∈ Kb X x 0}
def lo (N : ℤ) (δ : G X k) (Φ : G X k → Om) (c : G X k ⧸ Kb X x N) : Om := Φ (c.out⁻¹ * δ * tg X c.out)
def LocalOrbitalSum (N : ℤ) (δ : G X k) (Φ : G X k → Om) : Om := os (TwistedCentralizerUnits X x δ) (lo X x N δ Φ)
def IsBiinvariantCompactSupport (N : ℤ) (Φ : G X k → Om) : Prop := (∀ u, ∀ h ∈ Kb X x N, Φ (h * u) = Φ u ∧ Φ (u * h) = Φ u) ∧ ∃ T : Finset (G X k), ∀ u, Φ u ≠ 0 → ∃ t ∈ T, t⁻¹ * u ∈ Kb X x N
def IsLocalNormUpToUnit (γ : GL (Fin k) K) : Prop := ∃ δ g, Commute (io X γ) δ ∧ g⁻¹ * (TwistedNorm₃ X δ * (io X γ)⁻¹) * g ∈ Kb X x 0
def HasMatchingOrbitalIntegrals (N : ℤ) (Φ' : G X k → Om) (Φ : GL (Fin k) K → Om) : Prop := IsBiinvariantCompactSupport X x N Φ' ∧ IsBiinvariantCompactSupport (one ka K) x N Φ ∧ ∀ γ, Irreducible γ.val.charpoly →
  (∀ δ, IsEllipticNormPair X γ δ → LocalOrbitalSum X x N δ Φ' = LocalOrbitalSum (one ka K) x N γ Φ) ∧ (LocalOrbitalSum (one ka K) x N γ Φ ≠ 0 → IsLocalNormUpToUnit X x γ)
def un : G X k → Om := fun g => if g ∈ Kb X x 0 then 1 else 0
def lg (V : P X.kb X.L) (j : ℤ) (δ : G X k) : Om := if ∀ W, liesOverPlace₄ X x W → W ≠ V → δ ∈ Kx k W then fj V j δ else 0
abbrev NonUnitalMatrixSubalgebra (ka K : Type) [Field ka] [Field K] [Algebra ka K] (k : ℕ) := NonUnitalSubalgebra ka (Matrix (Fin k) (Fin k) K)
def OnePlusExtendedSubalgebra (J : NonUnitalMatrixSubalgebra ka K k) : Subgroup (G X k) := Subgroup.closure {g | g.val - 1 ∈ Submodule.span X.kb ((fun y : Matrix (Fin k) (Fin k) K => y.map (algebraMap K X.L)) '' (J : Set (Matrix (Fin k) (Fin k) K)))}
def Nil (J : NonUnitalMatrixSubalgebra ka K k) : Prop := ∀ y ∈ J, (∀ a b, y a b ∈ x.1) ∧ ∀ a b, x.1.valuation ((y ^ k) a b) < 1
def IsNilpotentLevelSubalgebra (N : ℤ) (J : NonUnitalMatrixSubalgebra ka K k) : Prop := 1 ≤ N ∧ Nil x J ∧ ∀ h, Cong x N h → h.val - 1 ∈ J
def wt (N : ℤ) (J : NonUnitalMatrixSubalgebra ka K k) (W : G X k → Om) (δ : G X k) : Om := if δ ∈ OnePlusExtendedSubalgebra X J then W δ / ((Kb X x N).relIndex (OnePlusExtendedSubalgebra X J) : Om) else 0
def IsTwistedClassLift (N : ℤ) (J : NonUnitalMatrixSubalgebra ka K k) (W' : G X k → Om) (W : GL (Fin k) K → Om) : Prop := ∀ δ ∈ OnePlusExtendedSubalgebra X J, (∀ u ∈ OnePlusExtendedSubalgebra X J, W' (u⁻¹ * δ * tg X u) = W' δ) ∧ (∀ h ∈ Kb X x N, W' (δ * h) = W' δ) ∧
  ∀ γ, (io X γ)⁻¹ * TwistedNorm₃ X δ ∈ Kb X x N → W' δ = W γ
variable {x}
def IsProductOfLocalFunctions (N : B.HDiv ka K) (T : Finset (P ka K)) (Φ : ExtendedMatrixFamily X k → Om) (Φx : P ka K → G X k → Om) : Prop := 0 ≤ N ∧ (∀ x ∉ T, N x = 0) ∧ (∀ x ∈ T, IsBiinvariantCompactSupport X x (N x) (Φx x)) ∧
  ∀ u (c : P ka K → G X k), IsAdelicFamily u → (∀ x V, liesOverPlace₄ X x V → Cong V (N x) ((c x)⁻¹ * u V)) → Φ u = if ∀ x ∉ T, c x ∈ Kb X x 0 then ∏ x ∈ T, Φx x (c x) else 0
def ForAllConstantExtensions (H : (ka K : Type) → [Field ka] → [Field K] → [Algebra ka K] → Ce ka K → (Om : Type) → [Field Om] → ℕ → Prop) : Prop :=
  ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (X : Ce ka K) (Om : Type) [Field Om] [CharZero Om] (k : ℕ), X.IsValidConstantExtension → 1 ≤ k → H ka K X Om k
def TwistedTraceComparison := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ N N' T (Φ' : ExtendedMatrixFamily X k → Om) Φ Φx' Φx (z : P ka K) (M : ℕ), IsPullbackDivisor X N N' → IsProductOfLocalFunctions X N T Φ' Φx' → IsProductOfLocalFunctions (one ka K) N T Φ Φx →
  (∀ x ∈ T, HasMatchingOrbitalIntegrals X x (N x) (Φx' x) (Φx x)) → IsEllipticSupported X Φ' → IsEllipticSupported (one ka K) Φ → HasFiniteTwistedSupport X N' Φ' ∧
  ∑ d ∈ Finset.range (k * M * z.deg), Tr X N' d Φ' = ∑ d ∈ Finset.range (k * M * z.deg), Tr (one ka K) N d Φ
def E0 := ForAllConstantExtensions fun ka K _ _ _ X _ _ _ => (one ka K).IsValidConstantExtension ∧ 1 ≤ X.n ∧ orderOf X.θ = X.n ∧ (∀ a, X.θ a = a → a ∈ (algebraMap K X.L).range) ∧
  (∀ (I : Type) (b : I → K), LinearIndependent ka b → LinearIndependent X.kb fun i => algebraMap K X.L (b i)) ∧ (∀ V, (∃! x, liesOverPlace₄ X x V) ∧ (pl X V).1 = V.1.comap (X.θ : X.L →+* X.L)) ∧
  ∀ x : P ka K, {V | liesOverPlace₄ X x V}.ncard = Nat.gcd X.n x.deg ∧ (∀ V, liesOverPlace₄ X x V → V.deg * Nat.gcd X.n x.deg = x.deg ∧ (∀ t, B.IsUnif x t → B.IsUnif V (algebraMap K X.L t)) ∧
    ∀ W, liesOverPlace₄ X x W → ∃ i, (pl X)^[i] V = W) ∧ ∀ a, (∀ V, liesOverPlace₄ X x V → a ∈ V.1) ↔ a ∈ Submodule.span X.kb (algebraMap K X.L '' (x.1 : Set K))
def E1 := ForAllConstantExtensions fun ka K _ _ _ X _ _ _ => (∀ D : B.HDiv ka K, ∃ D', IsPullbackDivisor X D D' ∧ D'.deg = D.deg ∧ B.LSp D' = Submodule.span X.kb (algebraMap K X.L '' (B.LSp D : Set K))) ∧
  ∀ gen K0 om, FunctionFieldLFunctionRoots.WeilDifferentialData ka K gen K0 om → ∃ K0' om', IsPullbackDivisor X K0 K0' ∧ FunctionFieldLFunctionRoots.WeilDifferentialData X.kb X.L gen K0' om'
def ClosureApproximationDescent := ForAllConstantExtensions fun ka K _ _ _ X _ _ k => ∀ (x : P ka K) (N : ℤ), 0 ≤ N → (∀ g : G X k, g ∈ Kb X x N ↔ ∀ V, liesOverPlace₄ X x V → Cong V N g) ∧ (∀ u : ExtendedMatrixFamily X k, ∃ c : G X k, ∀ V, liesOverPlace₄ X x V → Cong V N (c⁻¹ * u V)) ∧
  (∀ g : G X k, g⁻¹ * tg X g ∈ Kb X x N → ∃ γ : GL (Fin k) K, (io X γ)⁻¹ * g ∈ Kb X x N) ∧ (Kb X x N : Subgroup (G X k)).relIndex (Kb X x 0) ≠ 0
def TwistedClassNorms := ForAllConstantExtensions fun _ K _ _ _ X _ _ k => ∀ δ : G X k, (∃ Q : K[X], Q.map (algebraMap K X.L) = (TwistedNorm₃ X δ).val.charpoly) ∧ ∀ γ : GL (Fin k) K, Irreducible γ.val.charpoly →
  (γ.val.charpoly.map (algebraMap K X.L) = (TwistedNorm₃ X δ).val.charpoly → ∃ u, IsEllipticNormPair X γ (u⁻¹ * δ * tg X u)) ∧
  (IsEllipticNormPair X γ δ → (∀ c, c ∈ TwistedCentralizer₂ X δ ↔ ∃ e, Commute γ e ∧ io X e = c) ∧ ∀ δ', IsEllipticNormPair X γ δ' → ∃ u, Commute (io X γ) u ∧ δ' = u⁻¹ * δ * tg X u)
def NP := ForAllConstantExtensions fun ka K _ _ _ X _ _ _ => ∀ D : B.HDiv ka K, (X.n : ℤ) ∣ D.deg → ∃ D' : B.HDiv ka K, D - D' ∈ B.Prin ka K ∧ ∀ x, (X.n : ℤ) ∣ x.deg * D' x
def N1 := ForAllConstantExtensions fun ka K _ _ _ X _ _ _ => ∀ (γ : K) (D : B.HDiv ka K), γ ≠ 0 → B.IsDivOf ka K γ D → (∀ x, (X.n : ℤ) ∣ x.deg * D x) → ∃ δ, nm X.θ X.n δ = algebraMap K X.L γ
def LocalGlobalNormPrinciple := ForAllConstantExtensions fun _ K _ _ _ X _ _ k => ∀ γ : GL (Fin k) K, Irreducible γ.val.charpoly → (∀ x, IsLocalNormUpToUnit X x γ) → ∃ δ, IsEllipticNormPair X γ δ
def OrbitalSumFiniteness := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ (γ : GL (Fin k) K) δ, IsEllipticNormPair X γ δ → (∀ x N (Φ : G X k → Om), 0 ≤ N → IsBiinvariantCompactSupport X x N Φ → HasFiniteOrbitSupport (TwistedCentralizerUnits X x δ) (lo X x N δ Φ)) ∧
  ∃ (T : Finset (P ka K)), ∀ x ∉ T, (∀ c ∈ TwistedCentralizerUnits X x δ, c.1 ∈ Kb X x 0) ∧ lo X x 0 δ (un X x : _ → Om) = (MulAction.orbit (TwistedCentralizer₂ X δ) ((1 : G X k) : G X k ⧸ Kb X x 0)).indicator 1
def CloseNormsCloseTwistedClasses := ForAllConstantExtensions fun ka K _ _ _ X _ _ k => ∀ (γ : GL (Fin k) K) δ (x : P ka K) (c : ℕ), IsEllipticNormPair X γ δ → ∃ c' : ℕ, ∀ η, Commute (io X γ) η → (io X γ)⁻¹ * TwistedNorm₃ X η ∈ Kb X x c' → η ∈ Kb X x 0 →
  ∃ u, Commute (io X γ) u ∧ η⁻¹ * (u⁻¹ * δ * tg X u) ∈ Kb X x c
def L0 := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ (x : P ka K) N (Φ' : G X k → Om) Φ (s : Kˣ), HasMatchingOrbitalIntegrals X x N Φ' Φ → HasMatchingOrbitalIntegrals X x N (fun δ : G X k => Φ' (io X (sc k s) * δ)) fun γ : GL (Fin k) K => Φ (sc k (s ^ X.n) * γ)
def L1 := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ x : P ka K, HasMatchingOrbitalIntegrals X x 0 (un X x : G X k → Om) (un (one ka K) x)
def L2 := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ (x : P ka K) N J (W' : G X k → Om) W, IsNilpotentLevelSubalgebra x N J → IsTwistedClassLift X x N J W' W → IsTwistedClassLift (one ka K) x N J W W → HasMatchingOrbitalIntegrals X x N (wt X x N J W') (wt (one ka K) x N J W)
def L3 := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ (x : P ka K) V (j j₀ : ℤ), liesOverPlace₄ X x V → j ≠ 0 → j₀ * x.deg = j * X.n * V.deg → HasMatchingOrbitalIntegrals X x 0 (lg X x V j : G X k → Om) (fj x j₀)
def ClassSumVolumeFactorization : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (Om : Type) [Field Om] [CharZero Om] (k M : ℕ) (z : P ka K) (γ : GL (Fin k) K), ∃ vol : Om,
  ∀ (X : Ce ka K) N N' T (Φ : ExtendedMatrixFamily X k → Om) Φx δ, X.IsValidConstantExtension → IsPullbackDivisor X N N' → IsProductOfLocalFunctions X N T Φ Φx → IsEllipticNormPair X γ δ →
    (∀ d, {c : Cls N' k | IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d ∧ ∃ u, Φ ((Quot.out c)⁻¹ * cst (u⁻¹ * δ * tg X u) * tf X (Quot.out c)) ≠ 0}.Finite) ∧ ∃ T₀, ∀ T', T ∪ T₀ ⊆ T' →
    ∑ d ∈ Finset.range (k * M * z.deg), TwistedKernelTrace X N' d Φ {δ' | ∃ u, δ' = u⁻¹ * δ * tg X u} = vol * ∏ x ∈ T', LocalOrbitalSum X x (N x) δ (if x ∈ T then Φx x else un X x)
def SupportedCharpolySet := ForAllConstantExtensions fun _ _ _ _ _ X Om _ k => ∀ N T (Φ : ExtendedMatrixFamily X k → Om) Φx, IsProductOfLocalFunctions X N T Φ Φx → {Q | ∃ δ, Sup X Φ δ ∧ Q = (TwistedNorm₃ X δ).val.charpoly}.Finite ∧
  ∀ g g', IsAdelicFamily g → IsAdelicFamily g' → {δ | Φ (g⁻¹ * cst δ * g') ≠ 0}.Finite
def TwistedNormImplications : Prop := (E0 → E1) ∧ (E0 → ClosureApproximationDescent) ∧ (E0 → TwistedClassNorms) ∧ (E0 → NP) ∧ (E0 → E1 → NP → N1) ∧ (E0 → ClosureApproximationDescent → N1 → LocalGlobalNormPrinciple) ∧ (Lo.Nrm → E0 → ClosureApproximationDescent → TwistedClassNorms → CloseNormsCloseTwistedClasses) ∧ (Lo.Nrm → E0 → ClosureApproximationDescent → TwistedClassNorms → CloseNormsCloseTwistedClasses → OrbitalSumFiniteness) ∧ (E0 → ClosureApproximationDescent → SupportedCharpolySet)
def LocalMatchingImplications : Prop := Lo.Nrm → E0 → ClosureApproximationDescent → TwistedClassNorms → OrbitalSumFiniteness → CloseNormsCloseTwistedClasses → L0 ∧ L1 ∧ L2 ∧ (SymmetricFunctionAlgebra.PosetMoebiusVanishing → MoebiusInversionSemilinear → SubspaceSumOverFiniteField → OrbitSumFreeComplement → L3)
def TraceComparisonImplications : Prop := (OrbitSumFubini → OrbitVolumeFormula → RestrictedProductOrbitSum → E0 → ClosureApproximationDescent → TwistedClassNorms → OrbitalSumFiniteness → SupportedCharpolySet → ClassSumVolumeFactorization) ∧ (E0 → TwistedClassNorms → LocalGlobalNormPrinciple → OrbitalSumFiniteness → L1 → ClassSumVolumeFactorization → SupportedCharpolySet → TwistedTraceComparison)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
