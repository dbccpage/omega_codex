import Gln.AnabelianGeometry.Foundations.Statements.UnitRoot.CompactGroupWithDegree
import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.CoprimeDegrees
noncomputable section
open Classical Polynomial Matrix TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics _root_.PadicSections.G.HE
def BaseChangeBasicFacts := ForAllConstantExtensions fun _ _ _ _ _ X _ _ k => ∀ g h : ExtendedMatrixFamily X k, tf X (g * h) = tf X g * tf X h ∧ (tf X)^[X.n] g = g ∧ (IsAdelicFamily (tf X g) ↔ IsAdelicFamily g) ∧ (∀ d, IsDeg (tf X g) d ↔ IsDeg g d) ∧
  (∀ N N', IsPullbackDivisor X N N' → (IsInPrincipalCongruenceLevel N' (tf X g) ↔ IsInPrincipalCongruenceLevel N' g)) ∧ (∀ δ, tf X (cst δ : ExtendedMatrixFamily X k) = cst (tg X δ)) ∧ ∀ V (c : G X k), tf X (Pi.mulSingle (pl X V) c) = Pi.mulSingle V (tg X c)
def BaseChangeAuxiliaryClaim := ForAllWeightData₂ fun _ _ _ _ _ X Om _ k D N' => ∀ r l (Φ : ExtendedMatrixFamily X k → Om), IsShiftedBaseKernel X D r Φ → (∀ a ∈ l, a.2 ≠ 0 ∧ N' a.1 = 0) → (∀ u h, IsAdelicFamily u → IsInPrincipalCongruenceLevel N' h → kr l Φ (h * u) = kr l Φ u ∧ kr l Φ (u * h) = kr l Φ u) ∧
  (∃ R : Finset (ExtendedMatrixFamily X k), ∀ u, IsAdelicFamily u → kr l Φ u ≠ 0 → IsDeg u (dl l - D.b * r) ∧ ∃ t ∈ R, IsInPrincipalCongruenceLevel N' (t⁻¹ * u)) ∧ (∀ V j u, j ≠ 0 → N' V = 0 → IsAdelicFamily u → kr ((V, j) :: l) Φ u = hk V (-j) (kr l Φ) u) ∧
  ∀ φ V j g, Inv N' φ → N' V = 0 → IsAdelicFamily g → Inv N' (Rop X N' (kr l Φ) φ) ∧ Rop X N' (kr ((V, j) :: l) Φ) φ g = hk V j (Rop X N' (kr l Φ) φ) g
def LiftedWeightFirstClaim := ForAllUniformizersAndPlaceSets fun ka K Om _ _ _ _ om ψ pi k T => ∀ (X : Ce ka K) m (D : WeightData ka K Om (k + 1)) l Φ δ g₀, X.IsValidConstantExtension → D.IsValidWeightData → D.T = T → IsLegListOffPlaces X D 0 l → IsShiftedBaseKernel X D 0 Φ → IsTranslatedHoweType om ψ pi m D D.z g₀ → Sup X (kr l Φ) δ →
  ∃ (V : _) (g : G X (k + 1)), liesOverPlace₄ X D.z V ∧ Cong V m ((io X g₀)⁻¹ * (g⁻¹ * TwistedNorm₃ X δ * g))
def LiftedWeightSecondClaim : Prop := ∀ (ka K : Type) [Field ka] [Field K] [Algebra ka K] (k m : ℕ) (V : P ka K) (t : K) (g₀ γ : GL (Fin k) K), B.IsUnif V t → t ≠ 0 → k < m → g₀.val = (1 + t) • (1 + lw k K) → Cong V m (g₀⁻¹ * γ) →
  minpoly K γ.val = γ.val.charpoly ∧ ∀ Q : ka[X], Q.map (algebraMap ka K) ∣ γ.val.charpoly → Q.natDegree = 0
def IC := ForAllConstantExtensions fun _ _ _ _ _ X _ _ k => ∀ (g : ExtendedMatrixFamily X k) (δ c : G X k) (W : P X.kb X.L) (Y : Submodule X.L (Fin k → X.L)), (∀ a b, c.val a b ∈ W.1) → (∀ t, B.IsUnif W t → W.1.valuation c.val.det = W.1.valuation t) →
  (∀ V a b, ((g⁻¹ * cst δ * tf X g * Pi.mulSingle W c : ExtendedMatrixFamily X k) V).val a b ∈ V.1) → (∀ v ∈ Y, δ.val *ᵥ (X.θ ∘ v) ∈ Y) → Y ≠ ⊥ → Y ≠ ⊤ →
  ∃ Q : X.kb[X], Q.natDegree ≠ 0 ∧ Q.map (algebraMap X.kb X.L) ∣ (TwistedNorm₃ X δ).val.charpoly
def BaseChangeAuxiliaryStatement := ForAllUniformizersAndPlaceSets fun ka K Om _ _ _ _ om ψ pi k T => ∀ (X : Ce ka K) m (D : WeightData ka K Om (k + 1)) v ω r l Φ δ, X.IsValidConstantExtension → D.IsValidWeightData → D.T = T → IsLegListOffPlaces X D r l → IsShiftedBaseKernel X D r Φ → TyS om ψ pi m D v ω → Sup X (kr l Φ) δ →
  Irreducible (TwistedNorm₃ X δ).val.charpoly
def BaseChangeNormClaim : Prop := ∀ (ka K : Type) [Field ka] [Finite ka] [Field K] [Algebra ka K] (χ : Multiplicative (B.HDiv ka K) →* ℂˣ), B.IsFunField ka K → (∀ D ∈ B.Prin ka K, χ (.ofAdd D) = 1) →
  (∃ D : B.HDiv ka K, D.deg = 0 ∧ χ (.ofAdd D) ≠ 1) → ∃ Z : Multiset ℂ, ∀ m, 1 ≤ m → ∑ᶠ (x : P ka K) (_ : x.deg ∣ m), (x.deg : ℂ) * (χ (.ofAdd (Finsupp.single x 1)) : ℂ) ^ (m / x.deg) = -psm Z m
def BaseChangeNormSecondClaim := ForAllConstantExtensions fun ka K _ _ _ X _ _ _ => (∀ D' : B.HDiv X.kb X.L, D'.mapDomain (pl X) - D' ∈ B.Prin X.kb X.L → ∃ (D : B.HDiv ka K) (D'' : _), IsPullbackDivisor X D D'' ∧ D'' - D' ∈ B.Prin X.kb X.L) ∧
  ∀ (D : B.HDiv ka K) D', IsPullbackDivisor X D D' → (D' ∈ B.Prin X.kb X.L ↔ D ∈ B.Prin ka K)
def BaseChangeNormThirdClaim := ForAllConstantExtensions fun ka K _ _ _ X _ _ _ => ∀ (E : Type) [Field E] [Algebra K E] [Algebra ka E] [IsScalarTower ka K E] [FiniteDimensional K E] (s : X.kb ≃ₐ[ka] X.kb) (γ : Eˣ), Subgroup.zpowers s = ⊤ →
  (∀ w : ValuationSubring E, ∃ (δ : X.kb ⊗[ka] E) (y : E), nm (tt s) X.n δ = 1 ⊗ₜ y ∧ w.valuation y = w.valuation (γ : E)) → ∃ δ : X.kb ⊗[ka] E, nm (tt s) X.n δ = 1 ⊗ₜ (γ : E)
def UntwistedSideTraceAsSum := ForAllUniformizersAndPlaceSets fun ka K Om _ _ _ _ om ψ pi k T => ∀ (sq : Om) m (D : WeightData ka K Om (k + 1)) Φ, sq ^ 2 = Nat.card ka → D.IsValidWeightData → D.T = T → TyP om ψ pi m D → IsShiftedBaseKernel (one ka K) D 0 Φ →
  ∃ (M : ℕ) (A : Fin M → Sat ka K Om) (c : ℕ → Fin M → Fin M → Om), (∀ i, ∃ j ≤ k, Cusp j sq (Pl' T) (A i)) ∧ ∀ x ∉ T, ∀ y ∉ T, ∀ j : ℤ, x ≠ y → x.deg * j = y.deg →
    ∑ d ∈ Finset.range D.b, Tr (one ka K) D.N d (kr [(x, j), (y, -1)] Φ) = trc (one ka K) (CuspFormSpan (one ka K) D D.N fun _ => True) (Rop (one ka K) D.N (kr [(x, j), (y, -1)] Φ)) +
      ∑ i, ∑ i', c y.deg i i' * ev 1 sq (A i) (x, j) * ev 1 sq (A i') (y, -1)
def BaseChangeSecondAuxiliaryStatement := ForAllCurveCharts fun ka K _ _ _ C _ S T => ∀ k (D : WeightData ka K HR.Qb k) (r d : ℤ) (s : ℕ) (up dn : List (Fin s)), 1 ≤ k → D.IsValidWeightData → D.T = T → (up.length : ℤ) - dn.length = D.b * r → ∃ h, IsFiniteSumOfTermsOnPoints C S 1 s h ∧
  ∀ (X : Ce ka K) ι N' Φ (z : Fin s → ClosureCoordinateTuple C) (V : Fin s → P X.kb X.L), X.IsValidConstantExtension → IsPullbackDivisor X D.N N' → (∀ i, z i ∈ RationalChartPoints C S X.n ∧ IsPlaceOfPoint C X ι (V i) (z i)) → IsShiftedBaseKernel X D r Φ →
    HasNoInvariantSubspace X (kr (lgs (up.map V) (dn.map V)) Φ) → h X.n z = Tr X N' d (kr (lgs (up.map V) (dn.map V)) Φ)
def AuxiliaryBaseChangeImplications : Prop := E0 → BaseChangeBasicFacts ∧ (ClosureApproximationDescent → E1 → WeightLiftsMatch → TwoPlaceOperatorRelation → DistinctLegsProduct → BaseChangeBasicFacts → BaseChangeAuxiliaryClaim) ∧ (ClosureApproximationDescent → WeightLiftsMatch → BaseChangeBasicFacts → LiftedWeightFirstClaim ∧ BaseChangeAuxiliaryStatement) ∧ (BaseChangeBasicFacts → IC) ∧ (TwistedClassNorms → ClosureApproximationDescent → LiftedWeightFirstClaim → LiftedWeightSecondClaim → IC → BaseChangeAuxiliaryStatement → IR) ∧ (LocalSystemEquidistribution.Lan → CoprimePlaceDegrees → BaseChangeNormClaim → NP) ∧
  (HilbertNinetyModulo → BaseChangeNormSecondClaim) ∧ (E1 → NP → BaseChangeNormSecondClaim → N1) ∧ (N1 → BaseChangeNormThirdClaim) ∧ (ClosureApproximationDescent → TwistedClassNorms → BaseChangeNormThirdClaim → LocalGlobalNormPrinciple) ∧ (CuspFormsFiniteSupport → RelationKillingKernelSpan → SupportedCharpolySet → BaseChangeAuxiliaryClaim → LegRotationProperties → IR → S0 → CuspidalLegRelation → UntwistedSideTraceAsSum) ∧ (PointsAreDegreeOnePlaces → C1 → C2 → BaseChangeSecondAuxiliaryStatement) ∧ (BaseChangeHypotheses₂ → CuspidalTypeRealization → UntwistedSideTraceAsSum → BaseChangeSecondAuxiliaryStatement → CuspidalPointCountForAll)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
