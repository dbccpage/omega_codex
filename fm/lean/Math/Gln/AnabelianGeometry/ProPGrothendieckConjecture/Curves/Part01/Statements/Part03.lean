import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Conclusion
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.Statements.Part03
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.Levels

noncomputable section
namespace ProPGrothendieck.CurveTowers.A
open Filter IntermediateField ProPGrothendieck.SurfaceActionWeightCriterion
open ProPGrothendieck.IR (ContinuousTwistedCocycles ActsIrreduciblyOnLayer DetectsOrderPTranslations cs)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q]
abbrev HomSpace (Q : Type) [Group Q] [TopologicalSpace Q] := Q →ₜ* Multiplicative ℤ_[p]
def Tr (O : Subgroup Q) (k : Q → Q) : Prop := ∀ y : O, ∃ z : O, z = k y ∧ ∀ l : HomSpace p O, l z = l y
def AgreeOnCocyclesAtCommutators {P : Type} [Group P] (k k' : P → Q) : Prop := ∀ ψ : Q →* ℂ_[p], Continuous ψ → ∀ c ∈ ContinuousTwistedCocycles ψ, ∀ y ∈ commutator P, c (k y) = c (k' y)
def PowerCommutatorSubgroup {N : Type} [Group N] (m : ℕ) (T : Set N) : Subgroup N := ⁅Subgroup.closure ((· ^ m) '' T), Subgroup.closure ((· ^ m) '' T)⁆
def IntermediateFieldCondition {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] (L : IntermediateField (PadicAlgCl p) Ω) : Prop := ∀ t : L, Module.finrank (PadicAlgCl p)⟮t⟯ L ≠ 2
end
def ForAllGroupsWithTuples (T : ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] (r : ℕ), (Fin (r + 2) → Q) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Q : Type) [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [TotallyDisconnectedSpace Q] r x, p ≠ 2 → IsFreeProPOn₂ p x → T p Q r x
def GroupTupleLemma : Prop := ForAllGroupsWithTuples fun p _ Q _ _ _ _ => ∀ O : OpenSubgroup Q, ∃ (s : ℕ) (y : Fin (s + 2) → O), IsFreeProPOn₂ p y
def BallToAllCharacters : Prop := ForAllGroupsWithTuples fun p _ Q _ _ _ _ => ∀ (N : Type) [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [CompactSpace N] (ρ ρ' : N →* MulAut Q) (O : OpenSubgroup Q), (Continuous fun z : N × Q => ρ z.1 z.2) →
  (Continuous fun z : N × Q => ρ' z.1 z.2) → (∀ n, Tr p O.toSubgroup (ρ n) ∧ Tr p O.toSubgroup (ρ' n)) → ContainsCharacterBall p (ActionPairRelation O.toSubgroup · ρ ρ') → ∃ m ≠ 0, ∀ u ∈ PowerCommutatorSubgroup m Set.univ, AgreeOnCocyclesAtCommutators p (ρ u) (ρ' u)
def L0 : Prop := ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut Y.Q) (U : OpenSubgroup E) e (τ : U →* Matrix (Fin e) (Fin e) ℤ_[p]) (N : Subgroup E) (s : Y.Q ≃ₜ* Y.Q) m,
  (Continuous fun z : E × Y.Q => κ z.1 z.2) → MulAut.conj.range ≤ κ.range → (∀ n (l : HomSpace p Y.Q) y, l (κ n y) = l y) → ActsIrreduciblyOnLayer p (cs κ.range) ⊤ → DetectsOrderPTranslations p (cs κ.range) ⊤ → Continuous τ → N.Normal → (∀ u, τ u = 1 → u.1 ∈ N) → m ≠ 0 →
  (∀ (l : HomSpace p Y.Q) y, (p : ℤ_[p]) ^ 2 ∣ (l (s y)).toAdd - (l y).toAdd) → (∀ n ∈ PowerCommutatorSubgroup m N, AgreeOnCocyclesAtCommutators p (s ∘ κ n) (κ n ∘ s)) → ∀ (l : HomSpace p Y.Q) y, l (s y) = l y
def CuspFillingLemma : Prop := ForAllCurvesGenusTwoOrMore fun p _ Ω Q _ _ _ _ _ M _ _ h 𝓘 => ∀ S : OpenNormalSubgroup Q, ∃ (l : TowerLevels₃.ProPLevel p (⋃₀ 𝓘)) (L : IntermediateField (PadicAlgCl p) Ω) (k : Ge L →* l.Y.Q), l.O = S ∧ (∀ z, z ∈ L ↔ ∀ u, h u ∈ S → u.1 z = z) ∧ HyperbolicCurves.IsProPCurveGroup p ∅ k ∧
  (∀ (u : Ge M) (v : Ge L) m, (∀ z, u.1 z = v.1 z) → l.q ⟨h u, m⟩ = k v) ∧ (¬ IsCyclic (Q ⧸ S.toSubgroup) → 6 ≤ l.Y.g ∧ IntermediateFieldCondition p L)
def HomologyModPRigidity : Prop := CurveTowers.ForAllGeometricGroupMaps fun p _ Ω _ _ Y M h => ∀ θ : Ω ≃ₐ[PadicAlgCl p] Ω, ActsByRelation h θ.toRingEquiv (fun y z => ∀ l : HomSpace p Y.Q, (p : ℤ_[p]) ∣ (l z).toAdd - (l y).toAdd) → ∀ z ∈ M, θ z = z
def LayerGivesCurveMap : Prop := CurveTowers.ForAllGeometricGroupMaps fun p _ Ω _ _ Y M h => ∀ (Y' : ClosedProPSurfaceGroup p) M' (h' : Ge M' →* Y'.Q) (φ : Y'.Q ≃ₜ* Y.Q) (L : Fin 2 → IntermediateField (PadicAlgCl p) Ω) (C : ∀ i, Set (ValuationSubring (L i))) (S : Finset Ω) (G : Set (RingAut Ω)) m, 6 ≤ Y.g → IntermediateFieldCondition p M → HyperbolicCurves.IsProPCurveGroup p ∅ h' → (∀ i, Cv (L i) (C i)) → M' ≤ L 0 → M ≤ L 1 →
  (∀ γ, γ ∈ G ↔ (∀ z ∈ S, γ z = z) ∧ ∀ c : ℚ_[p], γ (algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) = algebraMap (PadicAlgCl p) Ω (algebraMap _ _ c)) → m ≠ 0 →
  (∀ γ ∈ G, ∀ k k', ActsByRelation h γ (k · = ·) → ActsByRelation h' γ (k' · = ·) → (∀ (l : HomSpace p Y.Q) y, l (φ (k' y)) = l (k (φ y))) ∧
    (γ ∈ PowerCommutatorSubgroup m {δ ∈ G | ∀ i, ActsByRelation (.id (Ge (L i))) δ fun y z => ∀ l : HomSpace p (Ge (L i)), MaxProPUnramifiedKernel (L i) (C i) p ≤ l.ker → l z = l y} → AgreeOnCocyclesAtCommutators p (φ ∘ k') (k ∘ φ))) →
  ∃ θ : Ω ≃ₐ[PadicAlgCl p] Ω, M'.map θ = M ∧ ∀ (u : Ge M') (v : Ge M), (∀ z, v.1 (θ z) = θ (u.1 z)) → ∀ l : HomSpace p Y.Q, l (h v) = l (φ (h' u))
def H1 : Prop := AV fun p _ _ _ Ω Q E _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 ι h j π => ∀ (S : OpenNormalSubgroup Q) O, ¬ IsCyclic (Q ⧸ S.toSubgroup) → O ≤ S.toOpenSubgroup → ContainsCharacterBall p (ActAlikeOnCohomology ι h j π O.toSubgroup) → ∃ (T : Finset Ω) (U : OpenSubgroup E),
  ∀ γ : RingAut Ω, ∀ e ∈ U, (∀ z ∈ T, γ z = z) → ExtendsImageOnConstants ι π γ e → ActsByRelation h γ fun a b => ∀ l : HomSpace p S.toSubgroup, (∀ y, y.1 ∈ ⋃₀ 𝓘 → l y = 1) → ∀ y z z' : S.toSubgroup, a = y → b = z → j z' = e * j y * e⁻¹ → l z = l z'
def OneGroupForAllLayers : Prop := AV fun p _ _ _ Ω Q _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ι h j π => ∃ T : Finset Ω, ∀ γ : RingAut Ω, (∀ z ∈ T, γ z = z) → ∀ e, ExtendsImageOnConstants ι π γ e → ∃ k k' : Q ≃ₜ* Q, ActsByRelation h γ (k' · = ·) ∧ (∀ y, j (k' (k y)) = e * j y * e⁻¹) ∧
  ∀ (S : OpenNormalSubgroup Q) O, ¬ IsCyclic (Q ⧸ S.toSubgroup) → O ≤ S.toOpenSubgroup → ContainsCharacterBall p (ActAlikeOnCohomology ι h j π O.toSubgroup) → ∃ q, ∀ y, (k y)⁻¹ * (q * y * q⁻¹) ∈ S
def GroupTupleAuxiliaryLemma : Prop := ForAllGroupsWithTuples fun _ _ Q _ _ _ x => ∀ S, FirstTwoGenerateQuotient x S → ∃ S' ≤ S, FirstTwoGenerateQuotient x S' ∧ ¬ IsCyclic (Q ⧸ S'.toSubgroup)
def G2 : Prop := ∀ (p d : ℕ) [Fact p.Prime], p ≠ 2 → ∃ (A : Fin 2 → Matrix (Fin d) (Fin d) ℤ_[p]) (N : ℕ), ∀ B : Fin 2 → Matrix (Fin d) (Fin d) ℤ_[p], ∀ Z : Matrix (Fin d) (Fin d) ℤ_[p],
  1 + p ^ (N + 1) • Z ∈ closure (Submonoid.closure (Set.range fun i => 1 + p • (A i + p ^ N • B i)) : Set _)
def GroupTupleSecondLemma : Prop := ForAllGroupsWithTuples fun _ _ Q _ _ _ x => ∀ y z : Q, (∀ S, FirstTwoGenerateQuotient x S → ∃ q, z⁻¹ * (q * y * q⁻¹) ∈ S) → IsConj y z
def LayerAuxStatement : Prop := ForAllGroupsWithTuples fun _ _ Q _ _ _ _ => ∀ k : Q ≃ₜ* Q, (∀ y, IsConj y (k y)) → ∃ q, ∀ y, k y = q * y * q⁻¹
def LF : Prop := AV fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ x _ ι h j π => HasRigidCharacterBalls x ι h j π → GeometricExtensionCompatibility ι h j π
def D3 : Prop := ForAllCurveExtensions fun p _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ 𝓘 ι h j π => GeometricExtensionCompatibility ι h j π → SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} 𝓘 j π
def OfE : Prop := (GroupTupleLemma → BallToAllCharacters ∧ LayerAuxStatement) ∧ (GroupTupleLemma → BallToAllCharacters → L0 → CuspFillingLemma → H1) ∧ (GroupTupleLemma → BallToAllCharacters → CuspFillingLemma → HomologyModPRigidity → LayerGivesCurveMap → H1 → OneGroupForAllLayers) ∧ (G2 → GroupTupleSecondLemma) ∧ (OneGroupForAllLayers → GroupTupleAuxiliaryLemma → GroupTupleSecondLemma → LayerAuxStatement → LF) ∧ (LF → D3 → OpenCurveAtPlaceIsCurve)
end ProPGrothendieck.CurveTowers.A
