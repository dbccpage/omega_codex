import Gln.AnabelianGeometry.Foundations.Statements.UnramifiedCorrespondence.ArtinHasseSeries
import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.DualLatticeRiemannRoch
noncomputable section
open Classical Polynomial Matrix
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {Om : Type} [Field Om] {k : ℕ}
section
variable (C : CoordinateChart K) [Fact C.p.Prime]
def R0 (σ : Type) (h : ℕ → (σ → Cl K) → HR.Qb) : Prop := ∃ L : List (Term C 1 σ), ∀ n, 1 ≤ n → ∀ x : σ → Cl K, (∀ i, Fx C n (x i)) → h n x = (L.map fun T => T.val n x).sum
def HasFrobeniusFixedCoeffs {σ : Type} (f : MvPolynomial σ (Cl K)) : Prop := ∀ u, Fx C 1 (f.coeff u)
variable (X : Ce ka K) (ι : X.L →ₐ[K] Cl K)
def IsPlaceOfPoint (V : P X.kb X.L) (z : ClosureCoordinateTuple C) : Prop := ∃ s, ValuationLiesOverPoint C s z ∧ s.comap (ι : X.L →+* Cl K) = V.1
def cv (a : X.kb) : Cl K := ι (algebraMap _ X.L a)
end
section
variable (X : Ce ka K) (T : Finset (P ka K))
def RegularFunctionsOff : Subring X.L := ⨅ (V : P X.kb X.L) (_ : ∀ x ∈ T, ¬ liesOverPlace₄ X x V), V.1.toSubring
abbrev AffineRingSubmodule (k : ℕ) := Submodule (RegularFunctionsOff X T) (Fin k → X.L)
def ix (M' M : AffineRingSubmodule X T k) : ℕ := M'.toAddSubgroup.relIndex M.toAddSubgroup
def cn : List (P X.kb X.L) → AffineRingSubmodule X T k → (AffineRingSubmodule X T k → Om) → Om
  | [], M, f => f M
  | V :: l, M, f => ∑ᶠ (M' : AffineRingSubmodule X T k) (_ : M' ≤ M ∧ ix X T M' M = Nat.card X.kb ∧ ∀ a : RegularFunctionsOff X T, V.1.valuation a.1 < 1 → ∀ v ∈ M, a • v ∈ M'), cn l M' f
def M0 (k : ℕ) : AffineRingSubmodule X T k := Submodule.span _ (Set.range fun i : Fin k => (Pi.single i 1 : Fin k → X.L))
def CodimensionModuleSum (c : ℕ) (up dn : List (P X.kb X.L)) (w : G X k → Om) : Om := ∑ᶠ (L : AffineRingSubmodule X T k) (L' : AffineRingSubmodule X T k) (_ : L ≤ M0 X T k ∧ ix X T L (M0 X T k) = Nat.card X.kb ^ c ∧ ∀ v : Fin k → X.L, X.θ ∘ v ∈ L' ↔ v ∈ L),
  cn X T up L fun A => cn X T dn L' fun B => ∑ᶠ (δ : G X k) (_ : ∀ v : Fin k → X.L, δ.val *ᵥ v ∈ A ↔ v ∈ B), w δ
end
def lgs {α : Type} (up dn : List α) : List (α × ℤ) := up.map (·, 1) ++ dn.map (·, -1)
def ForAllCurveCharts (H : (ka K : Type) → [Field ka] → [Field K] → [Algebra ka K] → (C : CoordinateChart K) → [Fact C.p.Prime] → ValuationSubringSet K → Finset (P ka K) → Prop) : Prop :=
  ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (C : CoordinateChart K) [Fact C.p.Prime] (S : ValuationSubringSet K) (T : Finset (P ka K)), IsAdmissibleCurveCoordinates C ka S → (∀ x, x ∈ T ↔ x.1 ∈ S) → H ka K C S T
def FreeVariableSumClosure := ForAllCurveCharts fun _ K _ _ _ C _ S _ => (∀ (s : ℕ) (h : ℕ → (Fin s → ClosureCoordinateTuple C) → HR.Qb) h', R0 C (Fin s × Fin C.m) h' → (∀ n x, h n x = h' n fun u => x u.1 u.2) → IsFiniteSumOfTermsOnPoints C S 1 s h) ∧ ∀ (σ τ : Type) [Fintype τ],
  (∀ h h', R0 C σ h → R0 C σ h' → R0 C σ (h + h') ∧ R0 C σ (h * h')) ∧ (∀ a (g : HR.Qbˣ), Cyc a → R0 C σ fun n _ => a * (g : HR.Qb) ^ n) ∧
  (∀ f : τ → MvPolynomial σ (Cl K), (∀ i, HasFrobeniusFixedCoeffs C (f i)) → (R0 C σ fun _ x => if ∀ i, MvPolynomial.eval x (f i) = 0 then 1 else 0) ∧ ∀ h, R0 C τ h → R0 C σ fun n x => h n fun i => MvPolynomial.eval x (f i)) ∧
  ∀ h, R0 C (σ ⊕ τ) h → R0 C σ fun n x => ∑ᶠ (z : τ → Cl K) (_ : ∀ i, Fx C n (z i)), h n (Sum.elim x z)
def PointsAreDegreeOnePlaces := ForAllCurveCharts fun ka K _ _ _ C _ S T => T.Nonempty ∧ (∀ n, 1 ≤ n → ∃ X : Ce ka K, X.IsValidConstantExtension ∧ X.n = n ∧ Nonempty (X.L →ₐ[K] Cl K)) ∧ ∀ (X : Ce ka K) ι, X.IsValidConstantExtension → Set.range (cv X ι) = {a | Fx C X.n a} ∧
  ∀ z ∈ RationalChartPoints C S X.n, (∃! V, IsPlaceOfPoint C X ι V z) ∧ ∀ (V : P X.kb X.L) (x : P ka K), IsPlaceOfPoint C X ι V z → liesOverPlace₄ X x V → V.deg = 1 ∧ x ∉ T ∧ x.deg ∣ X.n ∧ (∀ W, IsPlaceOfPoint C X ι W (th C 1 z) → pl X W = V) ∧ (Prim C X.n z ↔ x.deg = X.n) ∧
    (∀ (Om : Type) [Field Om] (A : Sat ka K Om), A.av C X.n z = psm (A x) (X.n / x.deg)) ∧ (∀ z' ∈ RationalChartPoints C S X.n, ∀ W, IsPlaceOfPoint C X ι W z' → (Apart C z z' ↔ ¬ liesOverPlace₄ X x W)) ∧
    ∀ W : P X.kb X.L, (∀ y ∈ T, ¬ liesOverPlace₄ X y W) → (∀ i a, cv X ι a = z i → W.1.valuation (algebraMap K X.L (C.t i) - algebraMap X.kb X.L a) < 1) → W = V
def NormCharacterCoordinates := ForAllCurveCharts fun ka K _ _ _ C _ _ _ => ∀ k (x : P ka K) N (c i J : NonUnitalMatrixSubalgebra ka K k) (Θ : GL (Fin k) K → HR.Qb) (r : ℕ) (b : Fin r → Matrix (Fin k) (Fin k) K), IsNilpotentLevelSubalgebra x N i → Nil x J → c ≤ J → i ≤ J →
  (∀ a ∈ c, ∀ a' ∈ c, Commute a a') → Chr x N i J Θ → (∀ u, b u ∈ c) → ∃ h, R0 C (Fin r) h ∧ ∀ (X : Ce ka K) ι (a : Fin r → X.kb) (g : G X k) γ, X.IsValidConstantExtension →
    g.val = 1 + ∑ u, a u • (b u).map (algebraMap K X.L) → TwistedNorm₃ X g = io X γ → h X.n (cv X ι ∘ a) = Θ γ
def BaseWeightInCoordinates := ForAllCurveCharts fun ka K _ _ _ C _ _ _ => ∀ k (D : WeightData ka K HR.Qb k) r, ∀ x ∈ D.T, ∀ (e : ℕ) (b : Fin e → K) (s₀ : K), D.IsValidWeightData → s₀ ≠ 0 → ∃ h, R0 C (Option (Fin k × Fin k) × Fin e) h ∧
  ∀ (X : Ce ka K) ι (W' : P ka K → G X k → HR.Qb) (a : Option (Fin k × Fin k) × Fin e → X.kb), X.IsValidConstantExtension → IsNormTraceLift₂ X D x (W' x) → let f := fun o => ∑ u, a (o, u) • algebraMap K X.L (b u);
    (∀ V, liesOverPlace₄ X x V → V.1.valuation (f none) = V.1.valuation (algebraMap K X.L s₀)) → h X.n (cv X ι ∘ a) = ∑ᶠ (δ : G X k) (_ : ∀ i j, f none * δ.val i j = f (some (i, j))), bx X D r W' x δ
def AffineRingFree := ForAllCurveCharts fun ka K _ _ _ _ _ _ T => ∃ (t : K) (ρ : ℕ) (ω : Fin ρ → K), (∀ x : P ka K, t ∈ x.1 ↔ x ∉ T) ∧ ∀ X : Ce ka K, X.IsValidConstantExtension → ∀ a : X.L,
  a ∈ RegularFunctionsOff X T ↔ ∃! f : Fin ρ → X.kb[X], a = ∑ i, aeval (algebraMap K X.L t) (f i) * algebraMap K X.L (ω i)
def NoSectionVanishingOnLargeDivisor : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (Om : Type) [Field Om] k (D : WeightData ka K Om k) (r d : ℤ) (s : ℕ), D.IsValidWeightData → ∃ e : ℤ, ∀ (X : Ce ka K) (up dn : List (P X.kb X.L)) (Φ : ExtendedMatrixFamily X k → Om) (g : ExtendedMatrixFamily X k) (δ : G X k) (E : B.HDiv ka K) E' (v : Fin k → X.L),
  X.IsValidConstantExtension → IsLegListOffPlaces X D r (lgs up dn) → (∀ V ∈ up ++ dn, V.deg = 1) → (up ++ dn).length ≤ s → IsShiftedBaseKernel X D r Φ → HasNoInvariantSubspace X (kr (lgs up dn) Φ) → IsAdelicFamily g → IsDeg g d →
  kr (lgs up dn) Φ (g⁻¹ * cst δ * tf X g) ≠ 0 → IsPullbackDivisor X E E' → E.deg ≤ e → (∀ i, (fun V => ((g V)⁻¹.val *ᵥ v) i) ∈ PadicSections.K.RrA E') → v = 0
def C1 : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (Om : Type) [Field Om] [CharZero Om] k (D : WeightData ka K Om k) (r d : ℤ) (s : ℕ), D.IsValidWeightData → 1 ≤ k → ∃ b c : ℕ,
  ∀ (X : Ce ka K) N' (up dn : List (P X.kb X.L)) Φ (W' : P ka K → G X k → Om), X.IsValidConstantExtension → IsPullbackDivisor X D.N N' → IsLegListOffPlaces X D r (lgs up dn) → (∀ V ∈ up ++ dn, V.deg = 1) → (up ++ dn).length ≤ s → (∀ x ∈ D.T, IsNormTraceLift₂ X D x (W' x)) →
    IsProductOfLocalFunctions X D.N D.T Φ (bx X D r W') → HasNoInvariantSubspace X (kr (lgs up dn) Φ) → (Nat.card X.kb : Om) ^ b * Tr X N' d (kr (lgs up dn) Φ) = CodimensionModuleSum X D.T c up dn fun δ => ∏ x ∈ D.T, bx X D r W' x δ
def C2 := ForAllCurveCharts fun ka K _ _ _ C _ S T => ∀ k (D : WeightData ka K HR.Qb k) (r : ℤ) (s c : ℕ) (up dn : List (Fin s)), D.IsValidWeightData → D.T = T → (up.length : ℤ) - dn.length = D.b * r → ∃ h, IsFiniteSumOfTermsOnPoints C S 1 s h ∧
  ∀ (X : Ce ka K) ι (W' : P ka K → G X k → HR.Qb) (z : Fin s → ClosureCoordinateTuple C) (V : Fin s → P X.kb X.L), X.IsValidConstantExtension → (∀ i, z i ∈ RationalChartPoints C S X.n ∧ IsPlaceOfPoint C X ι (V i) (z i)) → (∀ x ∈ T, IsNormTraceLift₂ X D x (W' x)) →
    h X.n z = CodimensionModuleSum X T c (up.map V) (dn.map V) fun δ => ∏ x ∈ T, bx X D r W' x δ
def ChangeOfValueField := ForAllWeightData₂ fun ka K _ _ _ X Om _ k D N' => ∀ (Om' : Type) [Field Om'] (j : Om →+* Om') (D' : WeightData ka K Om' k), D' = ⟨D.T, D.N, D.c, D.i, D.J, fun x g => j (D.W x g), D.z, D.t, D.M⟩ →
  D'.IsValidWeightData ∧ ∀ r l (Φ : ExtendedMatrixFamily X k → Om) d, IsShiftedBaseKernel X D r Φ → IsShiftedBaseKernel X D' r (j ∘ Φ) ∧ Tr X N' d (kr l (j ∘ Φ)) = j (Tr X N' d (kr l Φ))
def IsSatakeBaseChange₂ (X : Ce ka K) (T : Finset (P ka K)) (A : Sat ka K Om) (A' : Sat X.kb X.L Om) : Prop := ∀ x ∉ T, ∀ V, liesOverPlace₄ X x V → A' V = (A x).map (· ^ (X.n / Nat.gcd X.n x.deg))
def CuspidalStrongMultiplicityOne := All fun l _ ka K _ _ _ _ _ S _ sq => ∀ k (A A' : Sat ka K (PadicAlgCl l)), Cusp k sq S A → Cusp k sq S A' → ({V | A V ≠ A' V}.Finite → ∀ V : P ka K, V.1 ∉ S → A V = A' V) ∧
  ∀ e, 1 ≤ e → {V : P ka K | (A V).map (· ^ (e / Nat.gcd e V.deg)) ≠ (A' V).map (· ^ (e / Nat.gcd e V.deg))}.Finite → ∃ c, (∀ V : P ka K, V.1 ∉ S → A' V = A.tw c V) ∧
    ((∀ c', (∀ V : P ka K, V.1 ∉ S → A V = A.tw c' V) → c' = 1) → c ^ e = 1)
def Rec := All fun l _ ka _ _ _ _ C _ S _ sq => ∀ ta : Sys C l S, ta.c = 1 → ta.d = 1 → (Set.range ta.ρ).Finite → Cusp 1 sq S (ta.sat ka)
def B1 := All fun l _ ka K _ _ _ _ _ S _ sq => ∀ k (A : Sat ka K (PadicAlgCl l)) (T : Finset (P ka K)), (∀ x, x ∈ T ↔ x.1 ∈ S) → IsSupercuspidalEigensystem k sq S A → ∃ b, 1 ≤ b ∧ ∀ X : Ce ka K, X.IsValidConstantExtension → Nat.Coprime X.n b →
  ∃ A', Cusp (k + 1) (sq ^ X.n) {V : ValuationSubring X.L | V.comap (algebraMap K X.L) ∈ S} A' ∧ IsSatakeBaseChange₂ X T A A'
def B2 := All fun l _ ka K _ _ _ C _ S _ sq => ∀ (X : Ce ka K) (ta : Sys C l S) (T : Finset (P ka K)), (∀ x, x ∈ T ↔ x.1 ∈ S) → X.IsValidConstantExtension → ta.c = X.n → ta.d = 1 → (Set.range ta.ρ).Finite →
  let S' : ValuationSubringSet X.L := {V | V.comap (algebraMap K X.L) ∈ S}; (∃ C' : CoordinateChart X.L, C'.p = C.p ∧ C'.f = C.f * X.n ∧ IsAdmissibleCurveCoordinates C' X.kb S') ∧ ∃ χ : Sat X.kb X.L (PadicAlgCl l), Cusp 1 (sq ^ X.n) S' χ ∧
    ∀ (A : Sat ka K (PadicAlgCl l)) (A' : Sat X.kb X.L (PadicAlgCl l)), IsSatakeBaseChange₂ X T A A' → ∀ n, 1 ≤ n → ∑ᶠ z ∈ RationalChartPoints C S (X.n * n), A.av C (X.n * n) z * ta.tr (X.n * n) z = (A'.mul χ.inv).sn S' n
def FreeVariableSumImplications : Prop := (E0 → PointsAreDegreeOnePlaces) ∧ (DworkTheory.ArtinHasseSplitting → FreeVariableSumClosure → E0 → PointsAreDegreeOnePlaces → NormCharacterCoordinates) ∧ (FreeVariableSumClosure → E0 → ClosureApproximationDescent → PointsAreDegreeOnePlaces → WeightLiftsMatch → NormCharacterCoordinates → BaseWeightInCoordinates) ∧ (E0 → E1 → AffineRingFree) ∧ (E0 → E1 → ClosureApproximationDescent → NoSectionVanishingOnLargeDivisor) ∧
  (OrbitSumFubini → RiemannRochDualLattice → E0 → E1 → ClosureApproximationDescent → TwoPlaceOperatorRelation → SupportedCharpolySet → NoSectionVanishingOnLargeDivisor → C1) ∧ (HermiteNormalForm → FreeVariableSumClosure → E0 → E1 → PointsAreDegreeOnePlaces → AffineRingFree → BaseWeightInCoordinates → C2) ∧ (TwoPlaceOperatorRelation → SupportedCharpolySet → ChangeOfValueField)
def BaseChangeHypotheses₂ : Prop := FunctionFieldLFunctionRoots.WeilDifferentialExists ∧ E0 ∧ E1 ∧ FreeVariableSumClosure ∧ PointsAreDegreeOnePlaces ∧ WeightDataExistence ∧ WeightLiftsMatch ∧ TwoPlaceOperatorRelation ∧ DistinctLegsCount ∧ LegRotationProperties ∧ IR ∧ S0 ∧ S1 ∧ TwistsShareCoefficient ∧ C1 ∧ C2 ∧ ChangeOfValueField
def CuspidalCountImplications : Prop := (BaseChangeHypotheses₂ → CuspFormsFiniteSupport → RelationKillingKernelSpan → CuspidalLegRelation → CuspidalTypeRealization → CuspidalPointCountForAll) ∧ (BaseChangeHypotheses₂ → MapsToCuspFormsBothSides → SatakeTypeRealization → SupercuspidalPointCountForAll) ∧ (BaseChangeHypotheses₂ → EigenvalueFamilyIndependence → MapsToCuspFormsBothSides → SatakeTypeRealization → CuspidalStrongMultiplicityOne → B2 → B1) ∧ (E0 → PointsAreDegreeOnePlaces → Rec → B2) ∧ (RankinSelbergForAll → PointsAreDegreeOnePlaces → B1 → B2 → BaseChangeForAll)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
