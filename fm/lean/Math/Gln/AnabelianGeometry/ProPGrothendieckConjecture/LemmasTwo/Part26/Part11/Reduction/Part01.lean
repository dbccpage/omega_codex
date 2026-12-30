import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Assembly.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Part11.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part26.Reduction.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Part20.Part03.StatementPart01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.DenseActionStatements

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal IntermediateField ProPGrothendieck.CurveTowers
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)
section
variable (q : ℕ) [Fact q.Prime] {p : ℕ} [Fact p.Prime] {K κ Ω P E : Type} [Field K] [Field κ] [Algebra K κ] [Field Ω] [Algebra (Qb p) Ω] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ))
def InertiaFixesClasses (O : OpenSubgroup P) (c : Finset κ) : Prop := ∃ U : OpenSubgroup E, ∀ e ∈ U, ∀ A : ValuationSubring κ, (c : Set κ) ⊆ A → IsInertiaMap A (π e) → ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms q (∅ : Set O), ∀ x y : O, j y = e * j x * e⁻¹ → l y = l x
def InertiaPowerFixesClasses (L : IntermediateField (Qb p) Ω) : Prop := ∃ S : Finset Ω, ∃ n ≠ (0 : ℕ), ∀ (γ : RingAut Ω) (σ : padicAbsGaloisGroup p), (∀ x, γ (algebraMap _ Ω x) = algebraMap _ Ω (σ x)) → (∀ x, ‖x‖ ≤ 1 → ‖σ x - x‖ < 1) → (∀ z ∈ S, γ z = z) →
  ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms q (MaxProPUnramifiedKernel L ∅ q : Set (Ge L)), ∀ u v : Ge L, (∀ z, v.1 ((γ ^ n) z) = (γ ^ n) (u.1 z)) → l v = l u
def IsFieldOfLayer {M : IntermediateField (Qb p) Ω} (h : Ge M →* P) (O : OpenSubgroup P) (L : IntermediateField (Qb p) Ω) : Prop := M ≤ L ∧ ∀ s, h s ∈ O ↔ ∀ z ∈ L, s.1 z = z
end
def ForallGroupExtensionData (R : ∀ (p : ℕ) [Fact p.Prime] (_ : ℕ) (K κ P E : Type) [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E], (P →* E) → (E →* (κ ≃ₐ[K] κ)) → (_ _ : Prop) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (g : ℕ) (K κ P E : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] j π (a b : Fin g → P),
    p ≠ 2 → IsGaloisExtensionByGroup j π → 2 ≤ g → AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.PreAll a b (Fin.elim0 : Fin 0 → P) → R p g K κ P E j π (ActsOnSecondHomologyCyclotomic p j π a b) (LayerCohomologyPowerIsMotivic p {{1}} j π)
def ForallOrientationMotivesWeightsCurve (R : (_ _ _ _ _ : Prop) → Prop) : Prop := ForallGroupExtensionData fun p _ g _ _ P E _ _ _ _ _ _ _ _ j π o m => ∀ ι (N : Subgroup (E × padicAbsGaloisGroup p)) (k : N →* MulAut P), ↑N = MotivicMarkedExtensions.PairsOverPlace (p := p) π ι → (∀ z d, j (k z d) = z.1.1 * j d * z.1.1⁻¹) →
  R o m (SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (k ·) (·.1.2) Set.univ) (MarkedSurfaceGroups.ActsAsOnCurve p k (·.1.2) Set.univ Set.univ {{1}})
    (∃ (Ω : Type) (_ : Field Ω) (_ : Algebra (Qb p) Ω) (_ : IsAlgClosed Ω) (M : IntermediateField (Qb p) Ω) (h : Ge M →* P), IsFunctionFieldOfGenus (Qb p) M g ∧ SurfaceActionLimitTower.IsHyperbolicCurveProGroup p Set.univ {{1}} M ∅ h ∧ Lo ι h j π)
def ExtensionWeights : Prop := ForallOrientationMotivesWeightsCurve fun _ m w _ _ => m → w
def ProPQuotientStatement : Prop := ForallGroupExtensionData fun p _ g K κ P E _ _ _ _ _ _ _ _ j π o m => o → m → ∃ (Q E' : Type) (_ : Group Q) (_ : TopologicalSpace Q) (_ : Pf Q) (_ : Group E') (_ : TopologicalSpace E') (_ : Pf E') (X : CuspidalExtension.Mx (cy p K κ) g 0 Q E') (r : P →* Q) (φ : E →* E'),
  AbsoluteGrothendieck.ProfiniteSurfaceGroupLocal.Up p ⊤ (r.comp (Subgroup.subtype ⊤)) ∧ Continuous φ ∧ Function.Surjective φ ∧ (∀ y, φ (j y) = X.j (r y)) ∧ (∀ e, X.π (φ e) = π e) ∧ LocalExtensionCondition X
def LC : Prop := ForallOrientationMotivesWeightsCurve fun o m _ c _ => o → m → c
def LocalExtensionStatement : Prop := ForallOrientationMotivesWeightsCurve fun _ _ _ c d => c → d
def CurveUnramifiedAlmostEverywhere : Prop := ∀ (q : ℕ) [Fact q.Prime] (K κ F : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Field F] [Algebra κ F] [IsAlgClosed F] (C : IntermediateField κ F), q ≠ 2 → Cv C ∅ →
  ∃ (t : Finset C) (c : Finset κ), ∀ (A : ValuationSubring κ) (a : RingAut F) (s : κ ≃ₐ[K] κ), (c : Set κ) ⊆ A → IsInertiaMap A s → (∀ x, a (algebraMap κ F x) = algebraMap κ F (s x)) → (∀ z ∈ t, a z = z) →
    ∀ l ∈ AbsoluteGenusZero.PadicComplexHoms q (MaxProPUnramifiedKernel C ∅ q : Set (Ge C)), ∀ u v : Ge C, (∀ z, v.1 (a z) = a (u.1 z)) → l v = l u
def UnramifiedConsequence : Prop := ForallGroupExtensionData fun q _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π _ m => m → ∀ O, ∃ c, InertiaFixesClasses q j π O c
def InertiaActionStatement : Prop := ForallGaloisExtensionData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ι h j π => ∀ (q : ℕ) [Fact q.Prime] O c L, InertiaFixesClasses q j π O c → (∀ z ∈ c, ‖ι z‖ ≤ 1) → IsFieldOfLayer h O L → InertiaPowerFixesClasses q L
def FX : Prop := ForallGroupOfCompleteCurve fun p _ _ _ _ _ _ _ _ _ _ h => ∀ (q : ℕ) [Fact q.Prime] O L, q ≠ p → IsFieldOfLayer h O L → InertiaPowerFixesClasses q L → DeepMembersAreFixed L q
def TT : Prop := ForallGroupOfCompleteCurve fun p _ g _ _ _ _ _ _ _ M h => (∃ t ∈ M, Transcendental (Qb p) t ∧ relfinrank (Qb p)⟮t⟯ M ≤ g + 1) ∧ ∀ l ≠ 0, ∀ y, Kv M l (y ^ l) → ∃ O, O.toSubgroup.index ≤ l ∧ IsFieldOfLayer h O (M ⊔ (Qb p)⟮y⟯)
def ExtensionAuxiliaryStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (Ω : Type) [Field Ω] [Algebra (Qb p) Ω] (M : IntermediateField (Qb p) Ω) x, p ≠ 2 → Cv M ∅ → HasGoodModel₂ M x → ∃ v, HasGoodReductionAt₂ M v
def G0 : Prop := ForallGroupOfCompleteCurve fun p _ g _ _ _ _ _ _ _ M h => ∀ (l l' : ℕ) [Fact l.Prime] [Fact l'.Prime], l ≠ p → l' ≠ p → g + 1 < l → l * (g + 1) < l' → InertiaPowerFixesClasses l M → (∀ O L, O.toSubgroup.index ≤ l → IsFieldOfLayer h O L → InertiaPowerFixesClasses l' L) → ∃ v, HasGoodReductionAt₂ M v
def ConditionsNecessary : Prop := ForallGroupExtensionData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π o _ => ∀ l, SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ {{1}} j π → o
def NecessityAuxiliaryStatement : Prop := ForallGroupExtensionData fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ j π _ m => ∀ l, SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup l Set.univ {{1}} j π → m
def ExtensionImplications : Prop := (CurveAtEachPlace.Z.MotivesGiveCurveAllTypes → ExtensionWeights → ProPQuotientStatement → LC) ∧ (CenterlessWithSurfaceGroupLayers → LocalExtensionStatement) ∧ (CurveUnramifiedAlmostEverywhere → UnramifiedConsequence) ∧ (CenterlessWithSurfaceGroupLayers → FX) ∧ (TT → FX → FixedClassesGiveGoodModel → ExtensionAuxiliaryStatement → G0) ∧ (C1 → LC → LocalExtensionStatement → UnramifiedConsequence → InertiaActionStatement → G0 → ConditionsNecessary → NecessityAuxiliaryStatement → CriterionWithoutLocalClause)
end ProPGrothendieck.MotivicMarkedExtensions.T1.K
