import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.MarkedArithmeticStatement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.GraphsOfSurfaceGroups.Defs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Semisimplicity.StableComplementStatements

namespace ProPGrothendieck.SO.W
open IntermediateField MulAut AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (Cusp)
open ProPGrothendieck.TowerLevels₃ (ProPLevel)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup MarkedGroupWithDouble)
section
variable {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (j : Q →* E) (κ : E →* MulAut Q) (Γ : Subgroup E)
def IsUnramifiedGaloisExtension : Prop := ∃ (K Ω : Type) (_ : Field K) (_ : CharZero K) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω) (A : Finset Ω) (_ : Algebra.IsAlgebraic (adjoin K (A : Set Ω)) Ω) (π : E →* (Ω ≃ₐ[adjoin K (A : Set Ω)] Ω)), IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K ∧ TowerLevels₃.IsGaloisExtensionBy j π κ ∧
  TowerLevels₃.Ce π κ {s | ∃ n : Ideal (integralClosure (Algebra.adjoin K (A : Set Ω)) Ω), n.IsMaximal ∧ ∀ y z : integralClosure (Algebra.adjoin K (A : Set Ω)) Ω, z.1 = s y.1 → z - y ∈ n} ∧ Γ = (Ge _).comap π
def HasInfiniteOuterImage : Prop := (conj : Q →* _).range.relIndex (Γ.map κ) = 0
end
def ForallExtensionsWithAction (Q : Type) [Group Q] [TopologicalSpace Q] (T : ∀ (E : Type) [Group E] [TopologicalSpace E], (Q →* E) → (E →* MulAut Q) → Subgroup E → Prop) : Prop :=
  ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] j κ Γ, IsUnramifiedGaloisExtension j κ Γ → T E j κ Γ
def VertexFrameStatement : Prop := SurfaceGraphMultiplier.ForallMarkedGraphs fun p _ F _ _ _ _ _ G => ForallExtensionsWithAction F fun E _ _ j κ Γ => ∀ u : E →* ℤ_[p]ˣ, Continuous u → (∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (u e) G) → (∀ e, κ e ∈ (conj : F →* _).range → u e = 1) → ∀ v, ∃ (M : MarkedGroupWithDouble p) (ι : M.Q →* F) (N : Subgroup E) (j' : M.Q →* N) (κ' : N →* MulAut M.Q),
  Continuous ι ∧ Function.Injective ι ∧ ι.range = G.D v ∧ M.g = G.gv v ∧ M.n + 1 = G.nv v ∧ IsClosed (N : Set E) ∧ IsUnramifiedGaloisExtension j' κ' (Γ.subgroupOf N) ∧ (∀ e y, κ e.1 (ι y) = ι (κ' e y)) ∧ (∀ e, ∃ τ, M.RaisesMarksToPower (κ' e) (u e) τ) ∧
    (∀ᶠ e in nhds 1, ∃ q, j q * e ∈ N) ∧ ∀ y ≠ 1, ∀ e f, f * ι y * f⁻¹ ∈ Cyc (G.c e) → y ∈ Cusp M.x
def GraphPreservingTwists : Prop := SurfaceGraphMultiplier.ForallMarkedGraphs fun p _ F _ _ _ _ _ G => ForallExtensionsWithAction F fun _ _ _ _ κ Γ => (∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (1 : ℤ_[p]ˣ) G ∧ (e ∈ Γ → ∀ v, ∃ f, ∀ d ∈ G.D v, κ e d = f * d * f⁻¹)) → ¬ HasInfiniteOuterImage κ Γ
def CurveHasNoInvariantForm : Prop := ForallSurfaceGroups fun p _ Y => ∀ (K Ω E : Type) [Field K] [CharZero K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] (j : Y.Q →* E) (π : E →* (Ω ≃ₐ[K] Ω)) κ,
  IR.SingleIrreducibleLayer.IsFiniteOverPurelyTranscendental₂ K → TowerLevels₃.IsGaloisExtensionBy j π κ → SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π → ∀ f : Y.Q →* Multiplicative ℤ_[p], Continuous f → (∀ᶠ e in nhds 1, ∀ y, f (κ e y) = f y) → f = 1
def NodeGivesGraph : Prop := ForallSurfaceGroups fun p _ Y => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (α : E →* MulAut Y.Q) (u : E →* ℤ_[p]ˣ) (S : Set Y.Q), (Continuous fun z : E × Y.Q => α z.1 z.2) → In Y ≤ α.range → (∀ e, HasMultiplier₂ (α e) (u e)) →
  S.Nonempty → 1 ∉ S → (∀ a ∈ S, ∀ b ∈ S, U.Og a b) → (∀ e, ∀ a ∈ S, α e a ∈ S) → ∃ (k : ℕ) (G : CuspidalGraphOfGroups Y.Q k 0), 0 < k ∧ G.Good p (AbsoluteGrothendieck.NodalSurfaceGroup.nl _) Y.g ∧ G.Rig ∧ (∀ e i, ∃ i', ConjCyc (G.c i') (α e (G.c i))) ∧
    (∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (α e) (u e) G) ∧ ∀ a ∈ S, ∃ i f, f * a * f⁻¹ ∈ Cyc (G.c i)
def ForallMarkedActionsWithCharacter (T : ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (E : Type) [Group E] [TopologicalSpace E], (E →* MulAut M.Q) → (E →* ℤ_[p]ˣ) → Prop) : Prop :=
  M.ForallMarkedCurves fun p _ M => ForallExtensionsWithAction M.Q fun E _ _ _ κ Γ => ∀ u : E →* ℤ_[p]ˣ, Continuous u → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (u e) τ) → HasInfiniteOuterImage κ Γ → T p M E κ u
def CutOrCurve : Prop := ForallMarkedActionsWithCharacter fun p _ M _ _ _ κ u => (∃ G : CuspidalGraphOfGroups M.Q 1 (M.n + 1), G.Good p M.x M.g ∧ G.Rig ∧ G.c 0 ∉ Cusp M.x ∧ ∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (u e) G) ∨
  (∃ e, ¬ IsOfFinOrder (u e)) ∧ ∀ (O : Subgroup M.Q) (f : M.Q → ℤ_[p]), IsOpen (O : Set M.Q) → SurfaceGroupOuterActions.C.IsZeroExtendedHom O f → (∀ᶠ e in nhds 1, f ∘ κ e = f) → f = 0
def MM : Prop := ForallMarkedActionsWithCharacter fun _ _ _ _ _ _ _ u => ∃ e, ¬ IsOfFinOrder (u e)
def GraphMultiplierStatement : Prop := SurfaceGraphMultiplier.ForallMarkedGraphs fun p _ F _ _ _ _ _ G => ForallExtensionsWithAction F fun E _ _ _ κ Γ => ∀ u : E →* ℤ_[p]ˣ, Continuous u → (∀ᶠ e in nhds 1, SurfaceGraphMultiplier.KeepsFlagsWithExponent (κ e) (u e) G) → (∀ e, κ e ∈ (conj : F →* _).range → u e = 1) → HasInfiniteOuterImage κ Γ → ∃ e, ¬ IsOfFinOrder (u e)
def FormOfEdge : Prop := ForallSurfaceGroups fun p _ Y => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (α : E →* MulAut Y.Q) (u : E →* ℤ_[p]ˣ), (Continuous fun z : E × Y.Q => α z.1 z.2) → (∀ e, HasMultiplier₂ (α e) (u e)) →
  ∀ a ≠ 1, (∀ᶠ e in nhds 1, ∃ g, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p a (u e : ℤ_[p]ˣ) (g⁻¹ * α e a * g)) → ∃ (O : _) (f : Y.Q → ℤ_[p]), IsOpenCharacteristicSubgroup O ∧ SurfaceGroupOuterActions.C.IsZeroExtendedHom O f ∧ f ≠ 0 ∧ ∀ᶠ e in nhds 1, f ∘ α e = f
def OfN : Prop := (SurfaceGraphMultiplier.GraphCentralizerStatement → StableComplement.FV → GraphPreservingTwists) ∧ (IR.SingleIrreducibleLayer.CharacterFiniteOrderOverAlgebraic → CurveHasNoInvariantForm) ∧ (A.L0 → IR.SingleIrreducibleLayer.CharacterFiniteOrderOverAlgebraic → CurveHasNoInvariantForm → CutOrCurve) ∧ (VertexFrameStatement → GraphPreservingTwists → CutOrCurve → MM ∧ GraphMultiplierStatement)
end ProPGrothendieck.SO.W
