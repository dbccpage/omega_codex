import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.CompleteCurveGroup
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.CurveFamilies
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IsomorphismStatement

noncomputable section
namespace ProPGrothendieck.DiscVertices
open IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SurfaceActionWeightCriterion ProPGrothendieck.CurveFamilyReduction
open scoped Pointwise
def TwoPointDiscIsVertex : Prop := NodalCurveReduction.ForAllValuationResidueMaps fun _ _ _ _ O π => ∀ T B, NodalCurveReduction.IsTreeOfFinset O π T B → ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → ∃ j, O.valuation (T.ρ j) = O.valuation (b - b') ∧ (b - T.c j) / T.ρ j ∈ O
def S2 : Prop := ForAllTowersWithDiscTree fun _ _ _ _ _ _ _ _ _ _ _ T O _ x 𝒯 => Fr O 𝒯 x T.af → ∀ j j' R R', LiesOverDiscGaussPoint O 𝒯 x j R → LiesOverDiscGaussPoint O 𝒯 x j' R' → (∀ d, PreservesValuationSubring₃ (T.af d) R) → (∀ d, PreservesValuationSubring₃ (T.af d) R') → R = R'
def BranchSetExists : Prop := SurfaceActionWeightCriterion.ForAllSurfaceTowers fun _ _ _ k _ _ _ T => ∀ x ∈ fx k T.af ⊤, Transcendental k x → ∃ B : Finset k, ∀ B' ⊇ B, IsUnramifiedOutside₄ x B'
def ST : Prop := SurfaceActionWeightCriterion.ForAllUnramifiedBaseExtensions fun _ _ _ Z W => ∀ T Φ, Z.ActsOnTowerOverBase W.π T Φ → ∀ V ∈ W.P, ∃ R, (∀ a, algebraMap W.X.Ω T.KK a ∈ R ↔ a ∈ V) ∧ CurveFamilyReduction.HasReducedTower T V (W.X.ev V) R ∧ (∀ e ∈ W.De V, PreservesValuationSubring₃ (Φ e) R) ∧
  ∀ z ∈ fx W.X.Ω T.af ⊤, z ≠ 0 → ∃ a, R.valuation (algebraMap W.X.Ω T.KK a * z) = 1
def AV (S : ∀ (F L : Type) [Field F] [Field L] [Algebra F L], ValuationSubring L → Prop) : Prop :=
  ∀ (F L : Type) [Field F] [Field L] [Algebra F L] [IsGalois F L] (V : ValuationSubring L), (∀ n : ℕ, n ≠ 0 → V.valuation n = 1) → S F L V
def FixedResidueDescends : Prop := AV fun F L _ _ _ V => ∀ w ∈ V, (∀ g : L ≃ₐ[F] L, PreservesValuationSubring₃ g V → V.valuation (g w - w) < 1) → ∃ f, V.valuation (w - algebraMap F L f) < 1
def InertiaFixedValueDescends : Prop := AV fun F L _ _ _ V => (∀ x y, V.valuation x < 1 → y ≠ 0 → ∃ n : ℕ, V.valuation x ^ n < V.valuation y) → ∀ a ≠ 0,
  (∀ g : L ≃ₐ[F] L, Ine g V → V.valuation (g a / a - 1) < 1) → ∃ f, V.valuation a = V.valuation (algebraMap F L f)
def FixedFieldIsCurve : Prop := SurfaceActionWeightCriterion.ForAllSurfaceTowers fun p _ Y k _ _ _ T => Nonempty (k →+* Qb p) → ∀ (F E Ω : Type) [Field F] [Algebra F k] [Algebra.IsAlgebraic F k] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E]
  [Field Ω] [IsAlgClosed Ω] [Algebra F Ω] (π : E →* (k ≃ₐ[F] k)) (Φ : E →* RingAut T.KK) (ε : T.KK →+* Ω) (L : IntermediateField F Ω), Function.Surjective π →
  (∀ e c, Φ e (algebraMap k _ c) = algebraMap k _ (π e c)) → (∀ z, IsOpen {e | Φ e z = z}) → (∀ τ, (∃ q, T.af q = τ) ↔ ∃ e, π e = 1 ∧ Φ e = τ) → Algebra.IsAlgebraic ε.fieldRange Ω →
  (∀ c, ε (algebraMap k _ (algebraMap F k c)) = algebraMap F Ω c) → (∀ y, y ∈ L ↔ ∃ z, ε z = y ∧ ∀ e, Φ e z = z) →
  Cv L ∅ ∧ ∃ h : ProPGrothendieck.Ge L →* Y.Q, Continuous h ∧ Function.Surjective h ∧ h.ker = MaxProPUnramifiedKernel L ∅ p ∧ ∀ u z, ε (T.af (h u) z) = u.1 (ε z)
def ForAllBaseModels (S : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (Z : Ac Y) (W : UnramifiedBaseExtension Z) (F Ω : Type) [Field F] [Algebra F W.X.Ω] [Field Ω] [Algebra F Ω] (M : IntermediateField F Ω),
    (Z.E →* (W.X.Ω ≃ₐ[F] W.X.Ω)) → (W.X.Ω →ₐ[F] Ω) → ((Ω ≃ₐ[M] Ω) →* Z.E) → Prop) : Prop := SurfaceActionWeightCriterion.ForAllUnramifiedBaseExtensions fun p _ Y Z W =>
  ∀ (F Ω : Type) [Field F] [Algebra F W.X.Ω] [Algebra.IsAlgebraic F W.X.Ω] [Field Ω] [Algebra F Ω] [IsAlgClosed Ω] (M : IntermediateField F Ω) (π : Z.E →* (W.X.Ω ≃ₐ[F] W.X.Ω)) θ i,
    Function.Surjective π → (∀ e z, π e z = W.π e z) → SurfaceActionLimitTower.IsCompleteCurveGroup p π θ i → S p Y Z W F Ω M π θ i
def G3 : Prop := ForAllBaseModels fun _ _ _ Z W _ Ω _ _ _ _ _ _ θ i => ∃ (T : _) (Φ : _) (ε : T.KK →+* Ω), Z.ActsOnTowerOverBase W.π T Φ ∧ (∀ c, ε (algebraMap _ _ c) = θ c) ∧ (∀ s z, ε (Φ (i s) z) = s (ε z)) ∧
  ∀ y, y ∈ ε.fieldRange ↔ ∀ s, i s = 1 → s y = y
def GoodReductionAtPlaces : Prop := ForAllBaseModels fun p _ _ Z W _ _ _ _ _ _ _ π θ i => ∀ V ∈ W.P, SurfaceActionLimitTower.Gdr p Z.j π θ i V
def OfG : Prop := (TwoPointDiscIsVertex → S2 → BranchSetExists → ST) ∧ (ST → FixedResidueDescends → InertiaFixedValueDescends → FixedFieldIsCurve → G3 → GoodReductionAtPlaces) ∧ (GoodReductionAtPlaces → SurfaceActionLimitTower.GG) ∧ (ProPGrothendieck.ProPIsomorphismUniquelyGeometric → SurfaceActionLimitTower.SubPadicCurveUniqueness)
end ProPGrothendieck.DiscVertices
