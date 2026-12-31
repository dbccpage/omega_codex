import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements

noncomputable section
namespace ProPGrothendieck.Birational₂
open Subgroup IntermediateField
abbrev Fd.kb (X : Fd) := algebraicClosure X.L X.Ω
section
variable {X Y : Fd} (α : X.G ≃ₜ* Y.G)
def MatchesDecompositionGroups (V : ValuationSubring X.Ω) (W : ValuationSubring Y.Ω) : Prop := ∀ g, PreservesValuationSubring₂ W (α g) ↔ PreservesValuationSubring₂ V g
def LiesOverConstantIsoNearOne : Prop := ∃ (τ : X.kb ≃+* Y.kb) (S : Finset X.Ω), ∀ g : X.G, (∀ x ∈ S, g x = x) → ∀ x y : X.kb, (y : X.Ω) = g x → (τ y : Y.Ω) = α g (τ x)
end
def ForAllGaloisIsosWithValuation (T : ∀ (X Y : Fd), (X.G ≃ₜ* Y.G) → ValuationSubring X.Ω → ℕ → Prop) : Prop := AV fun X _ V j _ => ∀ Y α, T X Y α V j
def ValuationComparisonUnderIso : Prop := ForAllGaloisIsosWithValuation fun X Y α V j => ∀ (l : ℕ) S (y : Fin j → X.G) U' W (t' : Fin j → Y.Ω), l.Prime → Fr l (V.decompositionSubgroup X.F) S y → (∀ a ≠ 0, (∀ i, IterateFixesPowerRoots l (y i) a) ↔ V.valuation a = 1) →
  IsGreatestUnitValuation W (fun a => ∀ i, IterateFixesPowerRoots l (α (y i)) a) → Y.IsTranscendenceBasisValuation U' W t' → MatchesDecompositionGroups α V W
def ExistsCorrespondingValuation : Prop := ForAllGaloisIsosWithValuation fun X Y α V j => ∀ (p n : ℕ) [Fact p.Prime], HaveTowerConstantFields p n X Y → PreservesGeometricSubgroup α ∨ Y.d ≤ j → ∃ (W : ValuationSubring Y.Ω) (t' : Fin j → Y.Ω), (∀ c ∈ Y.kb, c ∈ W) ∧ IsMulIndependentModulo t' (W.valuation · = 1) ∧
  (∀ g : X.G, PreservesValuationSubring₂ V g → PreservesValuationSubring₂ W (α g)) ∧ ∀ U', Y.IsTranscendenceBasisValuation U' W t' → MatchesDecompositionGroups α V W
def ForAllGaloisIsosOverTowers (T : ∀ (X Y : Fd), (X.G ≃ₜ* Y.G) → Prop) : Prop := ∀ (p n : ℕ) [Fact p.Prime] (X Y : Fd) (α : X.G ≃ₜ* Y.G), HaveTowerConstantFields p n X Y → T X Y α
def InertiaMapsToGeometricGroup : Prop := ForAllGaloisIsosOverTowers fun X Y α => Y.d ≤ X.d → ∀ V j (t : Fin j → X.Ω), X.IsTranscendenceBasisValuation ∅ V t → X.d = Y.d ∧ ∀ g : X.G, IsInertiaElement₃ V g → α g ∈ Ge Y.F
def CompleteCurveGroupFinitelyGenerated : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Fd), X.d = 1 → Nonempty (AlgebraicClosure X.L →+* PadicAlgCl p) → ∃ T : Finset (Ge X.F), (NuS X.F ∅ Set.univ ⊔ Subgroup.closure T).topologicalClosure = ⊤
def Fd.GenericFibreGroup (X : Fd) (U : Finset X.Ω) : Subgroup X.G := fixingSubgroup _ {x | X.IsAlgebraicOverAdjoin U x}
def Fd.C1 (X : Fd) (U : Finset X.Ω) : Prop := (U : Set X.Ω) ⊆ X.F ∧ Algebra.trdeg (adjoin X.L (U : Set X.Ω)) X.Ω = 1
def GenericFibreGroupsFiniteIndex : Prop := ∀ (X : Fd) (N : Subgroup X.G), (∀ U, X.C1 U → X.GenericFibreGroup U ≤ N) → N.relIndex (Ge X.F) ≠ 0
def GenericFibreGroupImage : Prop := ForAllGaloisIsosOverTowers fun X Y α => (∀ V j (t : Fin j → X.Ω), X.IsTranscendenceBasisValuation ∅ V t → ∀ g : X.G, IsInertiaElement₃ V g → α g ∈ Ge Y.F) → ∀ U, X.C1 U → ∀ g ∈ X.GenericFibreGroup U, α g ∈ Ge Y.F
def HasCorrespondingValuationPair {X Y : Fd} (α : X.G ≃ₜ* Y.G) : Prop := ∃ u u' V W j, ∃ (t : Fin j → X.Ω) (t' : Fin j → Y.Ω), Transcendental X.L u ∧ Transcendental Y.L u' ∧ X.IsTranscendenceBasisValuation {u} V t ∧ Y.IsTranscendenceBasisValuation {u'} W t' ∧ MatchesDecompositionGroups α V W
def CorrespondingValuationPairExists : Prop := ForAllGaloisIsosOverTowers fun X Y α => PreservesGeometricSubgroup α → X.d = Y.d → HasCorrespondingValuationPair α
def P4 (K : Type) [Field K] : Prop := ∀ (Ω Ω' : Type) [Field Ω] [Algebra K Ω] [IsAlgClosed Ω] [Field Ω'] [Algebra K Ω'] [IsAlgClosed Ω'] (F : IntermediateField K Ω) [Algebra.IsAlgebraic F Ω]
  (F' : IntermediateField K Ω') [Algebra.IsAlgebraic F' Ω'] (e : algebraicClosure K Ω' ≃ₐ[K] algebraicClosure K Ω) (α : (Ω ≃ₐ[F] Ω) ≃ₜ* (Ω' ≃ₐ[F'] Ω')), F.FG → F'.FG → Algebra.trdeg K F' ≠ 0 →
  (∀ s, ∀ x y : algebraicClosure K Ω', (y : Ω') = α s x → (e y : Ω) = s (e x)) → ∃ θ : Ω' ≃+* Ω, (∀ x : algebraicClosure K Ω', θ x = e x) ∧ ∀ s x, θ (α s x) = s (θ x)
def PadicConstantFieldCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → HyperbolicCurves.IsGaloisOverSubPadic p K → HyperbolicCurves.MissesAlgebraicNumber K → P4 K
def TowerConstantFieldProperties : Prop := ∀ (p : ℕ) [Fact p.Prime] (X : Fd), X.HasTowerConstantField p 1 → HyperbolicCurves.IsGaloisOverSubPadic p X.L ∧ HyperbolicCurves.MissesAlgebraicNumber X.L
def ForAllAdmissibleGaloisIsos (T : ∀ (X Y : Fd), (X.G ≃ₜ* Y.G) → Prop) : Prop := ∀ (X Y : Fd) (α : X.G ≃ₜ* Y.G), P4 X.L → P4 Y.L → PreservesGeometricSubgroup α → T X Y α
def ActAlikeNearOne {X Y : Fd} (α : X.G ≃ₜ* Y.G) (φ : X.Ω → X.Ω) (ψ : Y.Ω → Y.Ω) : Prop := ∃ S : Finset X.Ω, ∀ g ∈ Ge X.F, (∀ x ∈ S, g x = x) → ∃ h ∈ Ge X.F, (∀ x, φ (g x) = h (φ x)) ∧ ∀ x, ψ (α g x) = α h (ψ x)
def A0 : Prop := ForAllAdmissibleGaloisIsos fun X Y α => ∀ φ : X.Ω ≃ₐ[X.kb] X.Ω, ∃ ψ : Y.Ω ≃ₐ[Y.kb] Y.Ω, ActAlikeNearOne α φ ψ
def ExtendsToAutomorphismGroups : Prop := ForAllAdmissibleGaloisIsos fun X Y α => ∃ A : (X.Ω ≃ₐ[X.kb] X.Ω) ≃* (Y.Ω ≃ₐ[Y.kb] Y.Ω), ∀ (g : X.G) φ, ((∀ x, φ x = g x) ↔ ∀ x, A φ x = α g x) ∧ ∀ ψ, (∀ x, ψ (g x) = g (φ x)) → ∀ x, A ψ (α g x) = α g (A φ x)
def ForAllClosedFieldAutIsos (T : ∀ (k Ω k' Ω' : Type) [Field k] [Field Ω] [Algebra k Ω] [Field k'] [Field Ω'] [Algebra k' Ω'], ((Ω ≃ₐ[k] Ω) ≃* (Ω' ≃ₐ[k'] Ω')) → Prop) : Prop :=
  ∀ (k Ω k' Ω' : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Field k'] [CharZero k'] [IsAlgClosed k'] [Field Ω'] [IsAlgClosed Ω'] [Algebra k' Ω'] A,
    Algebra.trdeg k Ω = 1 → Algebra.trdeg k' Ω' = 1 → T k Ω k' Ω' A
def FiniteSetStabilizerStatement : Prop := ForAllClosedFieldAutIsos fun k Ω k' Ω' _ _ _ _ _ _ A => ∀ (S : Finset Ω) (S' : Finset Ω'), (∃ x ∈ S, Transcendental k x) → (∃ x ∈ S', Transcendental k' x) → (∀ φ, (∀ x ∈ S, φ x = x) ↔ ∀ x ∈ S', A φ x = x) →
  ∃ t ∈ adjoin k (S : Set Ω), ∃ t' ∈ adjoin k' (S' : Set Ω'), Transcendental k t ∧ Transcendental k' t' ∧ ∀ φ, φ t = t ↔ A φ t' = t'
def LineAutomorphismNormalForm : Prop := ∀ (k Ω : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (t : Ω) (φ : Ω ≃ₐ[k] Ω), Transcendental k t → k⟮φ t⟯ = k⟮t⟯ →
  (∃ s, k⟮s⟯ = k⟮t⟯ ∧ (φ s = s + 1 ∨ ∃ c : k, φ s = c • s)) ∧ ∀ ψ : Ω ≃ₐ[k] Ω, ψ t = t + 1 → ψ (φ t) = φ t + 1 → ∃ b, φ t = t + algebraMap k Ω b
def GeneratorStabilizerMatching : Prop := ForAllClosedFieldAutIsos fun k Ω k' Ω' _ _ _ _ _ _ A => ∀ t t', Transcendental k t → Transcendental k' t' → (∀ φ, φ t = t ↔ A φ t' = t') →
  ∃ τ : k ≃+* k', ∃ s ∈ k'⟮t'⟯, ∀ φ b, φ t = t + algebraMap k Ω b → A φ s = s + algebraMap k' Ω' (τ b)
def T1d : Prop := ForAllAdmissibleGaloisIsos fun X Y α => X.d = 1 → Y.d = 1 → LiesOverConstantIsoNearOne α
def FieldIsoOfConstantIsoNearOne : Prop := ForAllAdmissibleGaloisIsos fun _ _ α => LiesOverConstantIsoNearOne α → IsInducedByUniqueFieldIso α
def ReductionFromValuationPair : Prop := ForAllAdmissibleGaloisIsos fun _ _ α => HasCorrespondingValuationPair α → LiesOverConstantIsoNearOne α
def OfC : Prop := (RootFixingSubgroupProperties → FrameValuationStatement → ProLRootFixingOverClosedSubfield → ResidueFieldValueGroupDimension → TameInertiaConjugation → ValuationComparisonUnderIso) ∧ (RootFixingSubgroupProperties → FrameValuationStatement → ValuationTrivialOnAlgebraicNumbers → PadicValuationGroupStatement → ValuationIndependenceStatement → TowerGivesGroupChain → ExistsValuationGroupData → ValuationComparisonUnderIso → ExistsCorrespondingValuation) ∧ (ExistsCorrespondingValuation → ValuationIndependenceStatement → ResidueFieldValueGroupDimension → TameInertiaConjugation → DecompositionGroupOpenImage → (NormalSubgroupsOfOpenImage → InertiaMapsToGeometricGroup) ∧ (ValuationRefinementAndExistence → Z0 → CorrespondingValuationPairExists)) ∧ (CompleteCurveGroupFinitelyGenerated → TowerGivesGroupChain → NormalSubgroupsOfOpenImage → ValuationRefinementAndExistence → GenericFibreGroupImage) ∧ (ValuationRefinementAndExistence → NormalSubgroupsOfOpenImage → InertiaMapsToGeometricGroup → GenericFibreGroupsFiniteIndex → GenericFibreGroupImage → DK) ∧
  (Z0 → A0 → ExtendsToAutomorphismGroups) ∧ (LineAutomorphismNormalForm → GeneratorStabilizerMatching) ∧ (ExtendsToAutomorphismGroups → FiniteSetStabilizerStatement → GeneratorStabilizerMatching → T1d) ∧ (Z0 → FieldIsoOfConstantIsoNearOne) ∧ (Z0 → ResidueFieldValueGroupDimension → TameInertiaConjugation → DecompositionGroupOpenImage → T1d → ReductionFromValuationPair) ∧ (PadicConstantFieldCriterion → T1d → FieldIsoOfConstantIsoNearOne → B1) ∧ (PadicConstantFieldCriterion → TowerConstantFieldProperties → DK → CorrespondingValuationPairExists → ReductionFromValuationPair → FieldIsoOfConstantIsoNearOne → BirationalGrothendieckOverTowers 1)
end ProPGrothendieck.Birational₂
