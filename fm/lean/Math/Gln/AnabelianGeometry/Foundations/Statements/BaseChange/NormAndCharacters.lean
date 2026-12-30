import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.CoprimeDegrees
noncomputable section
open Classical Polynomial Matrix Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
def OnePlusRadicalCoordinates : Prop := ∀ (F R : Type) [Field F] [CommRing R] [Algebra F R] [Module.Finite F R] (J : Ideal R) (E : F[X]), IsNilpotent J → E.coeff 0 = 1 → E.coeff 1 = 1 → ∃ (r : ℕ) (ε : Fin r → R), (∀ u, ε u ∈ J) ∧
  ∀ (F' : Type) [Field F'] [Algebra F F'], ∀ y ∈ (J.restrictScalars F).baseChange F', ∃! a : Fin r → F', ∏ u, aeval (a u ⊗ₜ[F] ε u) E = 1 + y
def TruncatedExponentialModP : Prop := ∀ (p N : ℕ) [Fact p.Prime], ∃ E : (ZMod p)[X], E.coeff 0 = 1 ∧ E.coeff 1 = 1 ∧ ∀ (k R : Type) [Field k] [CharP k p] [PerfectRing k p] [Algebra (ZMod p) k] [CommRing R] [Algebra (ZMod p) R]
  (ε : R) (x : k) (f j t : ℕ), ε ^ N = 0 → aeval ε E ^ p ^ j = 1 → 1 ≤ f → x ^ p ^ f = x → ((p : WittVector p k) ^ j ∣ ∑ i ∈ Finset.range f, WittVector.teichmuller p (x ^ p ^ i) - t) →
  ∏ i ∈ Finset.range f, aeval ((x ^ p ^ i) ⊗ₜ[ZMod p] ε) E = (1 : k) ⊗ₜ[ZMod p] (aeval ε E ^ t)
def WittCharacterProperty : Prop := ∀ (p j : ℕ) [Fact p.Prime] (k Om : Type) [Field k] [CharP k p] [PerfectRing k p] [Field Om], (∀ ζ : Om, ζ ^ p ^ j = 1 → ∃ Ψ : AddChar (WittVector p k) Om, (∀ w, Ψ ((p ^ j) • w) = 1) ∧ Ψ 1 = ζ) ∧
  ∀ (x : k) (f : ℕ), x ^ p ^ f = x → ∃ t : ℕ, (p : WittVector p k) ^ j ∣ ∑ i ∈ Finset.range f, WittVector.teichmuller p (x ^ p ^ i) - t
def FiniteRingCharacterChartFact := ForAllCurveCharts fun ka K _ _ _ C _ _ _ => ∀ (R : Type) [CommRing R] [Algebra ka R] [Finite R] (J : Ideal R) (Θ : Rˣ →* HR.Qb) (r : ℕ) (b : Fin r → R), IsNilpotent J → (∀ u, b u ∈ J) →
  ∃ h, R0 C (Fin r) h ∧ ∀ (X : Ce ka K) ι (a : Fin r → X.kb) (s : X.kb ≃ₐ[ka] X.kb) (γ : Rˣ), X.IsValidConstantExtension → (∀ c, s c = c ^ Nat.card ka) →
    nm (Algebra.TensorProduct.map (s : X.kb →ₐ[ka] X.kb) (AlgHom.id ka R)) X.n (1 + ∑ u, a u ⊗ₜ[ka] b u) = 1 ⊗ₜ[ka] (γ : R) → h X.n (cv X ι ∘ a) = Θ γ
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
def Ys (om : (P ka K → K) →ₗ[ka] ka) (ψ : AddChar ka Om) (pi : P ka K → Kˣ) (m : ℕ) (D : WeightData ka K Om (k + 1)) (sq : Om) (A : Sat ka K Om) (v : P ka K) (a : (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ) :=
  CuspFormSpan (one ka K) D D.N fun φ => (∀ V, D.N V = 0 → EigAt sq φ V (A V)) ∧ HoweAt om ψ pi (D.T.erase v) m φ ∧ ∀ g, IsAdelicFamily g → ∀ h : GL (Fin (k + 1)) K, h ∈ OnePlusExtendedSubalgebra (one ka K) (D.i v) → φ (g * Pi.mulSingle v h) =
    ψ (om (Pi.single v (((∑ i : Fin k, h.val i.castSucc i.succ) + FunctionFieldLFunctionRoots.resLift v a.1 * ((h.val - 1) (Fin.last k) 0 / (pi v : K))) / (pi v : K)))) * φ g
def HS (H : (ka K Om : Type) → [Field ka] → [Field K] → [Algebra ka K] → [Field Om] → (k : ℕ) → WeightData ka K Om (k + 1) → Om → (v : P ka K) → MulChar (FunctionFieldLFunctionRoots.PlaceResidueField ka K v) Om →
    (Sat ka K Om → (FunctionFieldLFunctionRoots.PlaceResidueField ka K v)ˣ → Submodule Om (Fam ka K (k + 1) → Om)) → Prop) : Prop := ForAllUniformizersAndPlaceSets fun ka K Om _ _ _ _ om ψ pi k T => ∀ (sq : Om) m (D : WeightData ka K Om (k + 1)) v ω,
  sq ^ 2 = Nat.card ka → D.IsValidWeightData → D.T = T → TyS om ψ pi m D v ω → H ka K Om k D sq v ω fun A a => Ys om ψ pi m D sq A v a
def ShiftedKernelIntegralCoefficient := HS fun ka K Om _ _ _ _ _ D sq _ ω Y => ∀ Φ₀, IsShiftedBaseKernel (one ka K) D 0 Φ₀ → ∃ c : Om, c ≠ 0 ∧ IsIntegral ℤ c ∧ ∀ A : Sat ka K Om,
  trc (one ka K) (HeckeEigenspace (one ka K) D D.N sq A) (Rop (one ka K) D.N Φ₀) = c * ∑ᶠ a, ω⁻¹ a.1 * (Module.finrank Om (Y A a) : Om)
def MultiplicityOneAndUniqueness := HS fun _ _ Om _ _ _ _ _ _ _ _ _ Y => ∀ A a, Y A a ≠ ⊥ → Module.finrank Om (Y A a) = 1 ∧ ∀ a', Y A a' ≠ ⊥ → a' = a
def SelfTwistCoprimeDegree := HS fun _ _ _ _ _ _ _ k D _ v _ Y => ∀ A a e, Nat.Coprime v.deg (k + 1) → Y A a ≠ ⊥ → (∀ V ∉ D.T, A V = A.tw e V) → e = 1
def EigenformTypeRealization := ForAllUniformizersAndPlaceSets fun ka K Om _ _ _ _ om ψ pi k T => ∀ (sq : Om) (A : Sat ka K Om), sq ^ 2 = Nat.card ka → IsSupercuspidalEigensystem k sq (Pl' T) A → ∃ (M m₀ : ℕ) (v : P ka K), 1 ≤ M ∧ v ∈ T ∧ 2 ≤ v.deg ∧ Nat.Coprime v.deg (k + 1) ∧
  ∀ m ≥ m₀, ∀ (D : WeightData ka K Om (k + 1)) ω, D.IsValidWeightData → D.T = T → D.M = M → TyS om ψ pi m D v ω → ∃ a, Ys om ψ pi m D sq A v a ≠ ⊥
section
variable (X : Ce ka K) (T : Finset (P ka K))
def liesOverSet (V : P X.kb X.L) : Prop := ∃ x ∈ T, liesOverPlace₄ X x V
def IsModuleOfFamily (s : Kˣ) (g : ExtendedMatrixFamily X k) (M : AffineRingSubmodule X T k) : Prop := IsAdelicFamily g ∧ (∀ V, liesOverSet X T V → g V = io X (sc k s)) ∧ ∀ v, v ∈ M ↔ ∀ V, ¬ liesOverSet X T V → ∀ i, ((g V)⁻¹.val *ᵥ v) i ∈ V.1
abbrev LevelSubgroup₇ (k : ℕ) (N' : B.HDiv X.kb X.L) : Subgroup (ExtendedMatrixFamily X k) := Subgroup.closure {h | IsInPrincipalCongruenceLevel N' h}
variable (x : P ka K) (δ : G X k) (V : P X.kb X.L)
def InLegSupport (c : G X k ⧸ Kb X x 0) : Prop := IsIntegralAbove₂ X x (c.out⁻¹ * δ * tg X c.out) ∧ ∀ W, liesOverPlace₄ X x W → W ≠ V → c.out⁻¹ * δ * tg X c.out ∈ Kx k W
def IsTwistedStableCosetClass (γ : GL (Fin k) K) (Y : Set (G X k ⧸ Kb X x 0)) : Prop := ∃ c, Y = cl X x γ c ∧ IsIntegralAbove₂ X x (c.out⁻¹ * io X γ * c.out) ∧ ((δ * tg X c.out : G X k) : G X k ⧸ Kb X x 0) ∈ Y
def IsFundamentalLemmaClassData {s : ℕ} (f : Fin s → ℕ) (v : G X k ⧸ Kb X x 0 → Fin s → ℤ) (Y : Set (G X k ⧸ Kb X x 0)) (π : Multiplicative (Fin s → ℤ) →* TwistedCentralizer₂ X δ) : Prop := (∀ a, π a • Y = Y) ∧
  (∀ a t, B.IsUnif V t → V.1.valuation (π a).1.val.det = V.1.valuation t ^ ∑ i, f i * a.toAdd i) ∧ ∃ c₀ ∈ Y, InLegSupport X x δ V c₀ ∧ ∀ c ∈ Y, InLegSupport X x δ V c → ∀ a, IsIntegralAbove₂ X x (((π a).1 * c₀.out)⁻¹ * c.out) ↔ a.toAdd ≤ v c
end
def AdelicFamilyFactOverPlaceSet := ForAllConstantExtensions fun ka K _ _ _ X _ _ k => ∀ (T : Finset (P ka K)) (s : Kˣ), T.Nonempty → (∀ g : ExtendedMatrixFamily X k, IsAdelicFamily g → (∀ V, liesOverSet X T V → g V = io X (sc k s)) → ∃! M, IsModuleOfFamily X T s g M) ∧
  (∀ M : AffineRingSubmodule X T k, M ≤ M0 X T k → ix X T M (M0 X T k) ≠ 0 → ∃ g, IsModuleOfFamily X T s g M) ∧ IsModuleOfFamily X T s (fun V => if liesOverSet X T V then io X (sc k s) else 1) (M0 X T k) ∧
  ∀ (g g' : ExtendedMatrixFamily X k) M M', IsModuleOfFamily X T s g M → IsModuleOfFamily X T s g' M' → (M' ≤ M ↔ ∀ V a b, ((g V)⁻¹ * g' V).val a b ∈ V.1) ∧ ∀ d : ℤ, M' ≤ M → IsDeg (g⁻¹ * g') d → 0 ≤ d ∧ ix X T M' M = Nat.card X.kb ^ d.toNat
def ModuleHeckeComparison := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ (T : Finset (P ka K)) s V (φ : ExtendedMatrixFamily X k → Om) (f : AffineRingSubmodule X T k → Om) g M, T.Nonempty → V.deg = 1 → ¬ liesOverSet X T V → (∀ g M, IsModuleOfFamily X T s g M → φ g = f M) →
  IsModuleOfFamily X T s g M → hk V 1 φ g = cn X T [V] M f
def ModuleSumComparisonFact := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ N (T : Finset (P ka K)) s (up dn : List (P X.kb X.L)) (Φ : ExtendedMatrixFamily X k → Om) Φx g g' L L', T.Nonempty → IsProductOfLocalFunctions X N T Φ Φx → (∀ V ∈ up ++ dn, V.deg = 1 ∧ ¬ liesOverSet X T V) →
  IsModuleOfFamily X T s g L → IsModuleOfFamily X T s g' L' → ∑ᶠ δ : G X k, kr (lgs up dn) Φ (g⁻¹ * cst δ * g') =
    cn X T up L fun A => cn X T dn L' fun A' => ∑ᶠ (δ : G X k) (_ : ∀ v : Fin k → X.L, δ.val *ᵥ v ∈ A ↔ v ∈ A'), ∏ x ∈ T, Φx x δ
def ModuleCountFormula := ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ (T : Finset (P ka K)) (s : Kˣ) (N' E K0 : B.HDiv X.kb X.L) gen om (d : ℤ) (b c : ℕ) (F : ExtendedMatrixFamily X k → Om) (f : AffineRingSubmodule X T k → Om), T.Nonempty → FunctionFieldLFunctionRoots.WeilDifferentialData X.kb X.L gen K0 om →
  (∀ V t, B.IsUnif V t → if liesOverSet X T V then 1 ≤ N' V ∧ V.1.valuation (algebraMap K X.L s) = V.1.valuation t ^ E V else N' V = 0 ∧ E V = 0) → (c : ℤ) = d - k * E.deg →
  (b : ℤ) = k * (k * (1 - gen - E.deg - N'.deg) + d) → Inv N' F → (∀ g M, IsModuleOfFamily X T s g M → F g = f M) →
  (∀ g (v : Fin k → X.L), IsAdelicFamily g → IsDeg g d → F g ≠ 0 → (∀ i, (fun V => ((g V)⁻¹.val *ᵥ v) i) ∈ PadicSections.K.RrA (K0 + E + N')) → v = 0) →
  (Nat.card X.kb : Om) ^ b * DegreeClassIntegral N' d F = ∑ᶠ (M : AffineRingSubmodule X T k) (_ : M ≤ M0 X T k ∧ ix X T M (M0 X T k) = Nat.card X.kb ^ c), f M
def ClassSumOverCentralizer := ForAllConstantExtensions fun _ _ _ _ _ X Om _ k => ∀ N N' T (Φ : ExtendedMatrixFamily X k → Om) Φx (δ : G X k) d, IsPullbackDivisor X N N' → IsProductOfLocalFunctions X N T Φ Φx →
  let F := fun c : ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N' => if IsAdelicFamily c.out ∧ IsDeg c.out d then Φ (c.out⁻¹ * cst δ * tf X c.out) else 0; let Γ := (TwistedCentralizer₂ X δ).map (Pi.constMonoidHom (P X.kb X.L) (G X k)); IsInvariantFiniteStabilizers Γ F →
  {c : Cls N' k | IsAdelicFamily (Quot.out c) ∧ IsDeg (Quot.out c) d ∧ ∃ u, Φ ((Quot.out c)⁻¹ * cst (u⁻¹ * δ * tg X u) * tf X (Quot.out c)) ≠ 0}.Finite ∧ TwistedKernelTrace X N' d Φ {δ' | ∃ u, δ' = u⁻¹ * δ * tg X u} = gs Γ F
def LevelQuotientProductEquiv := ForAllConstantExtensions fun ka K _ _ _ X _ _ k => ∀ (N : B.HDiv ka K) N', 0 ≤ N → IsPullbackDivisor X N N' → ∃ e : (ExtendedMatrixFamily X k ⧸ LevelSubgroup₇ X k N') ≃ ∀ x : P ka K, G X k ⧸ Kb X x (N x), ∀ u : ExtendedMatrixFamily X k,
  (∀ x (c : G X k), e u x = c ↔ ∀ V, liesOverPlace₄ X x V → Cong V (N x) (c⁻¹ * u V)) ∧ (IsAdelicFamily u ↔ {x | e u x ≠ (1 : G X k)}.Finite)
def CentralizerIdeleProperty := ForAllConstantExtensions fun ka K _ _ _ _ _ _ k => ∀ (γ : GL (Fin k) K) (A : Subgroup (P ka K → TwistedCentralizer₂ (one ka K) γ)), Irreducible γ.val.charpoly → (∀ a, a ∈ A ↔ {x | a x ∉ TwistedCentralizerUnits (one ka K) x γ}.Finite) →
  let U := (Subgroup.pi Set.univ fun x => TwistedCentralizerUnits (one ka K) x γ).subgroupOf A; let Γ := (Pi.constMonoidHom (P ka K) (TwistedCentralizer₂ (one ka K) γ)).range; Γ ≤ A ∧ Finite ↥(U ⊓ Γ.subgroupOf A) ∧
  ∃ dg : A →* Multiplicative ℤ, (∀ a, IsDeg (fun x => (a.1 x).1 : Fam ka K k) (dg a).toAdd) ∧ U ⊔ Γ.subgroupOf A ≤ dg.ker ∧ ∀ a, dg a ≠ 1 → (U ⊔ Γ.subgroupOf A ⊔ Subgroup.zpowers a).index ≠ 0
def MatrixToTensorAlgebra := ForAllConstantExtensions fun ka K _ _ _ X _ _ k => ∀ (γ : GL (Fin k) K) δ, IsEllipticNormPair X γ δ → ∀ (E : Type) [Field E] [Algebra K E] [Algebra ka E] [IsScalarTower ka K E] (e : Eˣ), aeval (e : E) γ.val.charpoly = 0 →
  Algebra.adjoin K {(e : E)} = ⊤ → ∃ (s : X.kb ≃ₐ[ka] X.kb) (δ₀ : X.kb ⊗[ka] E) (Ψ : (Fin k → X.L) ≃ₗ[X.kb] X.kb ⊗[ka] E) (ρ : Eˣ ≃* TwistedCentralizer₂ X δ), Subgroup.zpowers s = ⊤ ∧ (ρ e).1 = io X γ ∧
    nm (tt s) X.n δ₀ = 1 ⊗ₜ (e : E) ∧ (∀ y, (ρ y).1.val.det = algebraMap K X.L (Algebra.norm K (y : E))) ∧ (∀ u : X.kb ⊗[ka] E, IsUnit u → ∃ g : G X k, Commute (io X γ) g ∧ ∀ v, Ψ (g.val *ᵥ v) = u * Ψ v) ∧
    (∀ g : G X k, Commute (io X γ) g → ∃ u, IsUnit u ∧ ∀ v, Ψ (g.val *ᵥ v) = (u : X.kb ⊗[ka] E) * Ψ v) ∧
    ∀ v, (∀ a : K, Ψ (algebraMap K X.L a • v) = 1 ⊗ₜ algebraMap K E a * Ψ v) ∧ (∀ y, Ψ ((ρ y).1.val *ᵥ v) = 1 ⊗ₜ (y : E) * Ψ v) ∧ Ψ (δ.val *ᵥ v) = δ₀ * Ψ v ∧ Ψ (X.θ ∘ v) = tt s (Ψ v)
def ForAllLocalLegData (H : (ka K : Type) → [Field ka] → [Field K] → [Algebra ka K] → (X : Ce ka K) → (Om : Type) → [Field Om] → (k : ℕ) → P ka K → GL (Fin k) K → G X k → P X.kb X.L → ℤ → Prop) : Prop :=
  ForAllConstantExtensions fun ka K _ _ _ X Om _ k => ∀ (x : P ka K) γ δ V (j j₀ : ℤ), 0 < j₀ → IsEllipticNormPair X γ δ → HasIntegralCharpolyDetValuation x γ j₀ → liesOverPlace₄ X x V → j₀ * x.deg = j * X.n * V.deg → H ka K X Om k x γ δ V j
def OnePlaceLegFormula := ForAllLocalLegData fun _ _ _ _ _ X Om _ k x _ δ V j => ∀ (π : X.Lˣ) (φ : (Fin k → X.L) ≃+ (Fin k → X.L)), B.IsUnif V (π : X.L) → (∀ v, φ v = (fun w => δ.val *ᵥ (X.θ ∘ w))^[Nat.gcd X.n x.deg] v) →
  (∀ c, (lo X x 0 δ (lg X x V j) c : Om) ≠ 0 ↔ InLegSupport X x δ V c) ∧ ∃ e : {c // InLegSupport X x δ V c} ≃ Lo.Lat V.1 φ, ∀ c, (∀ v, v ∈ (e c).1 ↔ ∀ i, (c.1.out⁻¹.val *ᵥ v) i ∈ V.1) ∧ (∃ v ∈ (e c).1, φ.symm v ∉ (e c).1) ∧
    (∀ c', (e c').1 ≤ (e c).1 ↔ IsIntegralAbove₂ X x (c.1.out⁻¹ * c'.1.out)) ∧ (lo X x 0 δ (lg X x V j) c.1 : Om) =
      ((-∑ᶠ L', Lo.mu V.1 π φ L' (e c) * (Module.length V.1 ((e c).1 ⧸ L'.1.submoduleOf (e c).1)).toNat : ℤ) : Om)
def LF := ForAllLocalLegData fun _ _ _ _ _ X Om _ _ x γ δ V j => ∀ (s : ℕ) (f : Fin s → ℕ) v Y π, 1 ≤ s → IsTwistedStableCosetClass X x δ γ Y → IsFundamentalLemmaClassData X x δ V f v Y π → {c ∈ Y | InLegSupport X x δ V c ∧ v c = 0}.Finite →
  ∑ᶠ (c) (_ : c ∈ Y ∧ v c = 0), (lo X x 0 δ (lg X x V j) c : Om) = if s = 1 then ((∑ i, f i : ℕ) : Om) else 0
def CentralizerValuations : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] k (x : P ka K) (γ : GL (Fin k) K) (j₀ : ℤ), 0 < j₀ → Irreducible γ.val.charpoly → HasIntegralCharpolyDetValuation x γ j₀ → ∃ (s s' : ℕ) (f : Fin s → ℕ), 1 ≤ s ∧
  ∀ (X : Ce ka K) V (j : ℤ), X.IsValidConstantExtension → liesOverPlace₄ X x V → j₀ * x.deg = j * X.n * V.deg → (s = 1 → IsLocalNormUpToUnit X x γ) ∧ ∀ δ, IsEllipticNormPair X γ δ →
    ∃ (q : TwistedCentralizer₂ X δ →* Multiplicative ((Fin s → ℤ) × (Fin s' → ℤ))) (v : G X k ⧸ Kb X x 0 → Multiplicative ((Fin s → ℤ) × (Fin s' → ℤ))), Function.Surjective q ∧ q.ker = TwistedCentralizerUnits X x δ ∧ (∀ y c, v (y • c) = q y * v c) ∧
      ∀ Y, IsTwistedStableCosetClass X x δ γ Y → (∀ c ∈ Y, ∀ c' ∈ Y, (v c).toAdd.2 = (v c').toAdd.2) ∧ ∃ π, IsFundamentalLemmaClassData X x δ V f (fun c => (v c).toAdd.1) Y π ∧ ∀ a, (q (π a)).toAdd = (a.toAdd, 0)
def NormCharacterImplications : Prop := (DworkTheory.ArtinHasseSplitting → TruncatedExponentialModP) ∧ (FreeVariableSumClosure → K1 → PointsAreDegreeOnePlaces → OnePlusRadicalCoordinates → TruncatedExponentialModP → WittCharacterProperty → FiniteRingCharacterChartFact) ∧ (E0 → ClosureApproximationDescent → FiniteRingCharacterChartFact → NormCharacterCoordinates) ∧ (CuspFormsFiniteSupport → E0 → ClosureApproximationDescent → WeightLiftsMatch → ShiftedKernelIntegralCoefficient) ∧ (HoweIwahoriTypeLine → MultiplicityOneAndUniqueness ∧ EigenformTypeRealization ∧ (CoprimePlaceDegrees → TwoPlaceOperatorRelation → MultiplicityOneAndUniqueness → SelfTwistCoprimeDegree)) ∧ (ShiftedKernelIntegralCoefficient → MultiplicityOneAndUniqueness → SelfTwistCoprimeDegree → EigenformTypeRealization → SatakeTypeRealization) ∧
  (E0 → AdelicFamilyFactOverPlaceSet ∧ (AdelicFamilyFactOverPlaceSet → ModuleHeckeComparison) ∧ (ClosureApproximationDescent → TwoPlaceOperatorRelation → DistinctLegsProduct → SupportedCharpolySet → AdelicFamilyFactOverPlaceSet → ModuleHeckeComparison → ModuleSumComparisonFact) ∧ (OrbitSumFubini → RiemannRochDualLattice → AdelicFamilyFactOverPlaceSet → ModuleCountFormula) ∧ (FunctionFieldLFunctionRoots.WeilDifferentialExists → E1 → ClosureApproximationDescent → TwoPlaceOperatorRelation → DistinctLegsProduct → NoSectionVanishingOnLargeDivisor → AdelicFamilyFactOverPlaceSet → ModuleSumComparisonFact → ModuleCountFormula → C1))
def GeometricSideImplications : Prop := E0 → ClosureApproximationDescent → TwistedClassNorms → (OrbitSumFubini → SupportedCharpolySet → ClassSumOverCentralizer) ∧ LevelQuotientProductEquiv ∧ MatrixToTensorAlgebra ∧ (AdjoinRingOverPlace → MatrixToTensorAlgebra → OrbitalSumFiniteness → CentralizerIdeleProperty) ∧ (OrbitVolumeFormula → RestrictedProductOrbitSum → E1 → OrbitalSumFiniteness → ClassSumOverCentralizer → CentralizerIdeleProperty → LevelQuotientProductEquiv → ClassSumVolumeFactorization) ∧ (SubspaceSumOverFiniteField → OnePlaceLegFormula) ∧ (SymmetricFunctionAlgebra.PosetMoebiusVanishing → MoebiusInversionSemilinear → OnePlaceLegFormula → LF) ∧
  (AdjoinRingOverPlace → MatrixToTensorAlgebra → CentralizerValuations) ∧ (OrbitalSumFiniteness → OrbitSumFreeComplement → LegBiinvariance → OnePlaceLegFormula → LF → CentralizerValuations → LA)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
