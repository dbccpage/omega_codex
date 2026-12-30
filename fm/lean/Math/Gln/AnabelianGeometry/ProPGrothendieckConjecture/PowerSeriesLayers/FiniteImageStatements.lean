import Gln.AnabelianGeometry.ProPGrothendieckConjecture.PowerSeriesLayers.Statements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.HyperbolicCurves.Reductions.SubnormalChain
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedExtensions.UnipotentPartStatements

noncomputable section
namespace ProPGrothendieck.PowerSeriesLayers
open Matrix MvPowerSeries
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.IR (SurfacePowerSeriesRing IsUniversalSurfaceCharacter IsSurfaceFoxVector ContinuousTwistedCocycles ActsIrreduciblyOnLayer IrreducibleOnCofinalLayers cs)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] (G : Subgroup (MulAut Q)) (O : Subgroup Q)
abbrev In (Q : Type) [Group Q] : Subgroup (MulAut Q) := MulAut.conj.range
def HomologyTrivialAutomorphisms : Subgroup (MulAut Q) := .closure {k | Continuous k ∧ ∀ l : Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l}
def HasFiniteOrderOnHomology (k : MulAut Q) : Prop := ∃ n : ℕ, n ≠ 0 ∧ k ^ n ∈ HomologyTrivialAutomorphisms p O
def InnerModuloSubgroup : Subgroup (MulAut Q) := .closure {k | ∀ y, (k y)⁻¹ * y ∈ O} ⊔ In Q
def IsScalarOnTwistedCohomology (k : MulAut Q) : Prop := ∀ ψ : O →* ℂ_[p], Continuous ψ → ∃ s, ∀ z ∈ ContinuousTwistedCocycles ψ, ∀ y y' : O, y' = k y → ψ y = 1 → z y' = s * z y
def HomologyTrivialActsByScalars : Prop := ∀ k ∈ G ⊓ HomologyTrivialAutomorphisms p O, IsScalarOnTwistedCohomology p O k
def IsContinuousActionWithInner {E : Type} [Group E] [TopologicalSpace E] (κ : E →* MulAut Q) : Prop := (Continuous fun z : E × Q => κ z.1 z.2) ∧ In Q ≤ κ.range
def IsClosedOuterAutomorphismGroup : Prop := ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (κ : E →* MulAut Q), IsContinuousActionWithInner κ ∧ G = κ.range
structure LayerMatrixData where
  h : ℕ
  x : Fin h ⊕ Fin h → O
  χ : O →* SurfacePowerSeriesRing p h
  Φ : OrderValuationLatticeBasis p h
  ρ : HomologyTrivialAutomorphisms p O →* GL (Fin (2 * h - 2)) (LayerCoefficientField p h)
  uv : IsUniversalSurfaceCharacter x χ
  mat : ∀ (k : HomologyTrivialAutomorphisms p O) (y : _ → O) (J : Matrix _ _ (SurfacePowerSeriesRing p h)), (∀ i, (y i : Q) = k.1 (x i) ∧ IsSurfaceFoxVector x χ (y i) (J i)) → (ρ k⁻¹).1 = Φ.π * J.map (ge p h) * Φ.s
variable {p O} in
abbrev LayerMatrixData.im (L : LayerMatrixData p O) : Subgroup (GL (Fin (2 * L.h - 2)) (LayerCoefficientField p L.h)) := (G.subgroupOf (HomologyTrivialAutomorphisms p O)).map L.ρ
def HasBigLayerImage : Prop := ∃ L : LayerMatrixData p O, LinearSubgroupCondition L.Φ.R L.Φ.Ω (L.im G)
def ForSmallCharacteristicOpens (T : Subgroup Q → Prop) : Prop := ∃ U, IsOpenCharacteristicSubgroup U ∧ ∀ O ≤ U, IsOpenCharacteristicSubgroup O → T O
def Big : Prop := ForSmallCharacteristicOpens (HasBigLayerImage p G)
def HasOneWeightOnAllLayers (σ : MulAut Q) : Prop := ∃ (ν : ℂ_[p] →* ℝ) (q : ℝ), 0 < q ∧ q ≠ 1 ∧ ∀ O (l : Q → ℂ_[p]) α, IsOpenCharacteristicSubgroup O → IsZeroExtendedHom O l → l ≠ 0 → l ∘ σ = α • l → ν α = q
def HasStableComplements₃ : Prop := ∀ V : Submodule ℚ_[p] (Q → ℚ_[p]), (∀ l ∈ V, IsZeroExtendedHom O l ∧ ∀ k ∈ G, l ∘ k ∈ V) → ∃ V' : Submodule ℚ_[p] (Q → ℚ_[p]), (∀ l ∈ V', ∀ k ∈ G, l ∘ k ∈ V') ∧ V ⊓ V' = ⊥ ∧ ∀ l, l ∈ V ⊔ V' ↔ IsZeroExtendedHom O l
def IsCountableModuloInner : Prop := ∃ S : Set (MulAut Q), S.Countable ∧ ∀ c, IR.CentralizesModuloInner G c → ∃ s ∈ S, s⁻¹ * c ∈ In Q
def IsFiniteModuloInner : Prop := ∃ S : Finset (MulAut Q), ∀ c, IR.CentralizesModuloInner G c → ∃ s ∈ S, s⁻¹ * c ∈ In Q
def FixesNoClassOfProcyclicSubgroups [IsTopologicalGroup Q] : Prop := ∀ x : Q, x ≠ 1 → ∃ k ∈ G, ∀ q, k x ∉ (Subgroup.zpowers (q * x * q⁻¹)).topologicalClosure
def IsClosedInfiniteLocallyNormalised (N : Subgroup (MulAut Q)) : Prop := IsClosedOuterAutomorphismGroup N ∧ (In Q).relIndex N = 0 ∧ ∃ U, IsOpenCharacteristicSubgroup U ∧ ∀ g ∈ G ⊓ InnerModuloSubgroup U, ∀ n ∈ N, g * n * g⁻¹ ∈ N
variable {E : Type} [Group E] [TopologicalSpace E]
variable (E) in
def OpenSubgroupsPadicRankLeOne : Prop := ∀ (W : OpenSubgroup E) (θ θ' : W →* Multiplicative ℤ_[p]), Continuous θ → Continuous θ' → θ ≠ 1 → θ.ker ≤ θ'.ker
def Ax (κ : E →* MulAut Q) : Prop := (∃ e, HasOneWeightOnAllLayers p (κ e)) ∧ (∀ (W : OpenSubgroup E) O, IsOpenCharacteristicSubgroup O → HasStableComplements₃ p (W.toSubgroup.map κ) O) ∧ OpenSubgroupsPadicRankLeOne p E ∧ ∀ W : OpenSubgroup E, IsCountableModuloInner (W.toSubgroup.map κ)
end
def ForAllSurfaceGroups (T : ∀ (p : ℕ) [Fact p.Prime], ClosedProPSurfaceGroup p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] Y, T p Y
def ForallClosedOuterAutomorphismGroups (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p), Subgroup (MulAut Y.Q) → Prop) : Prop := ForAllSurfaceGroups fun p _ Y => ∀ G, IsClosedOuterAutomorphismGroup G → T p Y G
def ForAllSurfaceGroupActions (T : ∀ (p : ℕ) [Fact p.Prime] (Y : ClosedProPSurfaceGroup p) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E], (E →* MulAut Y.Q) → Prop) : Prop :=
  ForAllSurfaceGroups fun p _ Y => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] κ, IsContinuousActionWithInner κ → T p Y E κ
def CharacteristicOpenBasis : Prop := ForAllSurfaceGroups fun p _ Y => (∀ U : OpenSubgroup Y.Q, ∃ O ≤ U.toSubgroup, IsOpenCharacteristicSubgroup O) ∧ (∀ G, IsClosedOuterAutomorphismGroup G → ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (_ : T2Space E)
  (_ : TotallyDisconnectedSpace E) (κ : E →* MulAut Y.Q), IsContinuousActionWithInner κ ∧ G = κ.range ∧ Function.Injective κ ∧ ∀ W : OpenSubgroup E, ∃ O, IsOpenCharacteristicSubgroup O ∧ G ⊓ InnerModuloSubgroup O ≤ W.toSubgroup.map κ ⊔ In Y.Q) ∧ ∀ O : Subgroup Y.Q, IsOpenCharacteristicSubgroup O →
  (∀ k, k ∈ HomologyTrivialAutomorphisms p O ↔ Continuous k ∧ ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l → l ∘ k = l) ∧ (∀ k, k ∈ InnerModuloSubgroup O ↔ ∃ q, ∀ y, (k y)⁻¹ * (q * y * q⁻¹) ∈ O) ∧ (∀ O' ≤ O, IsOpenCharacteristicSubgroup O' → HomologyTrivialAutomorphisms p O' ≤ HomologyTrivialAutomorphisms p O) ∧
  ∀ G, IsClosedOuterAutomorphismGroup G → IsClosedOuterAutomorphismGroup (G ⊓ InnerModuloSubgroup O) ∧ (G ⊓ InnerModuloSubgroup O).relIndex G ≠ 0 ∧ IsClosedOuterAutomorphismGroup (G ⊓ HomologyTrivialAutomorphisms p O ⊔ In Y.Q)
def LayerMatrixDataExists : Prop := ForAllSurfaceGroups fun p _ Y => ∀ O : Subgroup Y.Q, IsOpenCharacteristicSubgroup O → Nonempty (LayerMatrixData p O)
def LayerMatrixScalarCriterion : Prop := ForAllSurfaceGroups fun p _ Y => ∀ (O : Subgroup Y.Q) (L : LayerMatrixData p O), IsOpenCharacteristicSubgroup O → ∀ k, MatrixEntryCondition L.Φ.R ((L.ρ k).1 - 1) ∧ (SquareMatrixCondition (L.ρ k).1 ↔ IsScalarOnTwistedCohomology p O k.1) ∧ (IsScalarOnTwistedCohomology p O k.1 → ∃ s : SurfacePowerSeriesRing p L.h, constantCoeff s = 1 ∧
  ∀ ev : SurfacePowerSeriesRing p L.h →+* ℂ_[p], @Continuous _ _ (WithPiTopology.instTopologicalSpace _) _ ev → ∀ z ∈ ContinuousTwistedCocycles (ev.toMonoidHom.comp L.χ), ∀ y y' : O, y' = k.1 y → ev (L.χ y) = 1 → z y' = ev s * z y)
def IrreducibleOfSpanningImage : Prop := ForallClosedOuterAutomorphismGroups fun p _ Y G => ∀ (O : Subgroup Y.Q) (L : LayerMatrixData p O), IsOpenCharacteristicSubgroup O → sp (L.im G) = ⊤ → ActsIrreduciblyOnLayer p (cs G) O
def SL : Prop := ForAllSurfaceGroups fun p _ Y => ∀ (O : Subgroup Y.Q) (L : LayerMatrixData p O) (σ : MulAut Y.Q), IsOpenCharacteristicSubgroup O → Continuous σ → HasOneWeightOnAllLayers p σ → ∃ (m : ℤ) (γ : RingAut (SurfacePowerSeriesRing p L.h)) (γ' : RingAut (LayerCoefficientField p L.h)) (J J' : _) (S : GL _ (LayerCoefficientField p L.h)),
  SecondLayerCondition γ J J' ∧ (∀ a, γ' (ge p _ a) = ge p _ (γ a)) ∧ S.1 = L.Φ.π * J.map (ge p _) * L.Φ.s.map γ' ∧ ∀ k k' : HomologyTrivialAutomorphisms p O, k'.1 = σ ^ m * k.1 * (σ ^ m)⁻¹ → S.1 * (L.ρ k).1.map γ' * (S⁻¹).1 = (L.ρ k').1
def N0 : Prop := ∀ (k K Γ : Type) [Field k] [CharZero k] [Field K] [Algebra k K] [Group Γ] r (ρ : Γ →* Matrix (Fin r) (Fin r) k) (N : Subgroup Γ), N.Normal →
  (∀ V : Submodule k (Fin r → k), (∀ g, ∀ v ∈ V, ρ g *ᵥ v ∈ V) → ∃ V', IsCompl V V' ∧ ∀ g, ∀ v ∈ V', ρ g *ᵥ v ∈ V') → MatrixSubmoduleCondition (.span K ((fun g => (ρ g).map (algebraMap k K)) '' N))
def LayerSpanOfComplements : Prop := ForallClosedOuterAutomorphismGroups fun p _ Y G => ∀ (O : Subgroup Y.Q) (L : LayerMatrixData p O), IsOpenCharacteristicSubgroup O → (∀ U, IsOpenCharacteristicSubgroup U → HasStableComplements₃ p G U) → MatrixSubmoduleCondition (sp (L.im G))
def B1 : Prop := ForAllSurfaceGroupActions fun p _ _ _ _ _ _ κ => Ax p κ → ∀ O, IsOpenCharacteristicSubgroup O → HomologyTrivialActsByScalars p κ.range O ∨ HasBigLayerImage p κ.range O
def NonscalarBelowIrreducibleLayer : Prop := ForallClosedOuterAutomorphismGroups fun p _ _ G => ∀ O O', IsOpenCharacteristicSubgroup O → IsOpenCharacteristicSubgroup O' → O' ≤ O → ActsIrreduciblyOnLayer p (cs G) O → ¬ HomologyTrivialActsByScalars p G O'
def FiniteOrderScalarsAreInner : Prop := ForallClosedOuterAutomorphismGroups fun p _ Y G => ∀ U, IsOpenCharacteristicSubgroup U → (∀ O ≤ U, IsOpenCharacteristicSubgroup O → HomologyTrivialActsByScalars p G O ∧ ∀ k ∈ G ⊓ HomologyTrivialAutomorphisms p O, ∀ O' ≤ O, IsOpenCharacteristicSubgroup O' → ⁅O, O⁆ ≤ O' → HasFiniteOrderOnHomology p O' k) → G ⊓ HomologyTrivialAutomorphisms p U ≤ In Y.Q
def CompactGroupAuxiliaryStatement : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (L : IntermediateField ℚ_[p] ℂ_[p]) (θ : E →* ℂ_[p]) e, FiniteDimensional ℚ_[p] L → Continuous θ →
  (∀ g, θ g ∈ L) → (IsOfFinOrder (θ e) ↔ ∀ l : E →* Multiplicative ℤ_[p], Continuous l → (∀ g, θ g = 1 → l g = 1) → l e = 1)
def HomologyTrivialOnAbelianLayer : Prop := ForAllSurfaceGroupActions fun p _ _ E _ _ _ κ => (∃ e, HasOneWeightOnAllLayers p (κ e)) → OpenSubgroupsPadicRankLeOne p E → ∀ O O', IsOpenCharacteristicSubgroup O → IsOpenCharacteristicSubgroup O' → O' ≤ O → ⁅O, O⁆ ≤ O' → ∀ k ∈ κ.range ⊓ HomologyTrivialAutomorphisms p O, IsScalarOnTwistedCohomology p O k → HasFiniteOrderOnHomology p O' k
def C0 : Prop := ∀ (k : Type) [Field k] [CharZero k] r (L : Submodule k (Matrix (Fin r) (Fin r) k)), (∀ a ∈ L, ∀ b ∈ L, a * b - b * a ∈ L) → (∃ a ∈ L, a.trace ≠ 0) →
  (∀ V : Submodule k (Fin r → k), (∀ a ∈ L, ∀ v ∈ V, a *ᵥ v ∈ V) → ∃ V', IsCompl V V' ∧ ∀ a ∈ L, ∀ v ∈ V', a *ᵥ v ∈ V') → ∃ z ∈ L, z ≠ 0 ∧ ∀ a ∈ L, z * a = a * z
def C1 : Prop := ∀ (p : ℕ) [Fact p.Prime] (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] r (ρ : E →* Matrix (Fin r) (Fin r) ℚ_[p]), p ≠ 2 → Continuous ρ →
  ((∀ e, IsOfFinOrder (ρ e)) → (Set.range ρ).Finite) ∧ ((∃ e, ¬ IsOfFinOrder (ρ e).det) → (∀ (W : OpenSubgroup E) (V : Submodule ℚ_[p] (Fin r → ℚ_[p])), (∀ g ∈ W, ∀ v ∈ V, ρ g *ᵥ v ∈ V) →
    ∃ V', IsCompl V V' ∧ ∀ g ∈ W, ∀ v ∈ V', ρ g *ᵥ v ∈ V') → ∃ (z : E) (W : OpenSubgroup E), ¬ IsOfFinOrder (ρ z) ∧ ∀ g ∈ W, Commute (ρ z) (ρ g))
def HomologyMatrixRepresentation : Prop := ForAllSurfaceGroupActions fun p _ Y E _ _ _ κ => ∀ O : Subgroup Y.Q, IsOpenCharacteristicSubgroup O → ∃ (r : ℕ) (b : Fin (r + 1) → Y.Q → ℚ_[p]) (ρ : E →* Matrix (Fin (r + 1)) (Fin (r + 1)) ℚ_[p]), Continuous ρ ∧ LinearIndependent ℚ_[p] b ∧
  (∀ l, IsZeroExtendedHom O l ↔ l ∈ Submodule.span ℚ_[p] (Set.range b)) ∧ (∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom O l ↔ l ∈ Submodule.span ℂ_[p] (Set.range fun i => algebraMap ℚ_[p] ℂ_[p] ∘ b i)) ∧ (∀ e j, b j ∘ κ e⁻¹ = ∑ i, ρ e i j • b i) ∧
  ∀ e, (κ e ∈ HomologyTrivialAutomorphisms p O ↔ ρ e = 1) ∧ (HasOneWeightOnAllLayers p (κ e) → ¬ IsOfFinOrder (ρ e).det)
def CountableImpliesFiniteModuloInner : Prop := ForallClosedOuterAutomorphismGroups fun _ _ Y G => ∀ N : Subgroup (MulAut Y.Q), (∀ n ∈ N, Continuous n) → IsCountableModuloInner N → ∃ S : Finset (MulAut Y.Q), ∀ c ∈ G, IR.CentralizesModuloInner N c → ∃ s ∈ S, s⁻¹ * c ∈ In Y.Q
def HomologyTrivialNotInner : Prop := ForAllSurfaceGroupActions fun p _ Y _ _ _ _ κ => Ax p κ → ∀ O, IsOpenCharacteristicSubgroup O → ¬ κ.range ⊓ HomologyTrivialAutomorphisms p O ≤ In Y.Q
def FT : Prop := ForallClosedOuterAutomorphismGroups fun p _ Y G => ∀ O (n : MulAut Y.Q), IsOpenCharacteristicSubgroup O → IR.LiesInFrattiniSubgroup p O → ActsIrreduciblyOnLayer p (cs G) O → Continuous n → (∀ g ∈ G ⊓ HomologyTrivialAutomorphisms p O, IsScalarOnTwistedCohomology p O (n * g * n⁻¹ * g⁻¹)) → HasFiniteOrderOnHomology p O n
def D1 : Prop := ForallClosedOuterAutomorphismGroups fun p _ _ G => ∀ O, IsOpenCharacteristicSubgroup O → HasBigLayerImage p G O → ActsIrreduciblyOnLayer p (cs G) O ∧ (∀ U, IsOpenCharacteristicSubgroup U → HasBigLayerImage p (G ⊓ InnerModuloSubgroup U) O) ∧ ∀ N, (∀ g ∈ G, ∀ n ∈ N, g * n * g⁻¹ ∈ N) → HomologyTrivialActsByScalars p N O ∨ HasBigLayerImage p N O
def GB : Prop := ForAllSurfaceGroupActions fun p _ _ _ _ _ _ κ => Ax p κ → Big p κ.range
def BigGroupDescends : Prop := ForallClosedOuterAutomorphismGroups fun p _ _ G => Big p G → ∀ N, IsClosedInfiniteLocallyNormalised G N → Big p N
def CentralisersAndLinesOfBig : Prop := ForallClosedOuterAutomorphismGroups fun p _ Y G => Big p G → (In Y.Q).relIndex G = 0 ∧ ∀ U, IsOpenCharacteristicSubgroup U → IsFiniteModuloInner (G ⊓ InnerModuloSubgroup U) ∧ FixesNoClassOfProcyclicSubgroups (G ⊓ InnerModuloSubgroup U)
def BigGroupAlongChains : Prop := ForallClosedOuterAutomorphismGroups fun p _ _ G => Big p G → ∀ N, Relation.ReflTransGen IsClosedInfiniteLocallyNormalised G N → Big p N ∧ ∀ c U, IsOpenCharacteristicSubgroup U → IR.CentralizesModuloInner (N ⊓ InnerModuloSubgroup U) c → ∃ U', IsOpenCharacteristicSubgroup U' ∧ IR.CentralizesModuloInner (G ⊓ InnerModuloSubgroup U') c
def ActionsAgreeingOnSubnormal : Prop := ForAllSurfaceGroupActions fun p _ Y E _ _ _ κ => Big p κ.range → ∀ (N : Subgroup E) (μ : E →* MulAut Y.Q), HyperbolicCurves.IsClosedSubnormal N → (In Y.Q).relIndex (N.map κ) = 0 → (Continuous fun z : E × Y.Q => μ z.1 z.2) →
  Big p (N.map κ ⊔ In Y.Q) ∧ ((∀ n ∈ N, (μ n)⁻¹ * κ n ∈ In Y.Q) → ∃ W : OpenSubgroup E, ∀ g ∈ W, (μ g)⁻¹ * κ g ∈ In Y.Q)
def FiniteImageAbelianSteps : Prop := ForAllSurfaceGroupActions fun p _ Y E _ _ _ κ => Big p κ.range → ∀ N : Subgroup E, (HyperbolicCurves.IsClosedSubnormal N → (In Y.Q).relIndex (N.map κ) ≠ 0 → ¬ IsCountableModuloInner (N.map κ)) ∧ (IsClosed (N : Set E) → commutator E ≤ N → (In Y.Q).relIndex (N.map κ) = 0)
def OfB : Prop := CharacteristicOpenBasis → (FourthLayerStatement → LayerMatrixDataExists) ∧ (N0 → HomologyMatrixRepresentation → LayerSpanOfComplements) ∧ (BaseCaseMatrixStatement → ProjectorStatement → LayerMatrixDataExists → LayerMatrixScalarCriterion → SL → LayerSpanOfComplements → B1) ∧ (LayerMatrixDataExists → LayerMatrixScalarCriterion → FiniteOrderScalarsAreInner ∧ FT) ∧ (CompactGroupAuxiliaryStatement → HomologyMatrixRepresentation → HomologyTrivialOnAbelianLayer) ∧ (MarkedExtensions₂.B.LA → C0 → C1) ∧ (C1 → HomologyMatrixRepresentation → CountableImpliesFiniteModuloInner → HomologyTrivialNotInner) ∧ (FirstLayerStatement → LayerDescentStatement → LayerMatrixScalarCriterion → IrreducibleOfSpanningImage → D1) ∧
  (B1 → NonscalarBelowIrreducibleLayer → FiniteOrderScalarsAreInner → HomologyTrivialOnAbelianLayer → HomologyTrivialNotInner → D1 → GB) ∧ (NonscalarBelowIrreducibleLayer → FiniteOrderScalarsAreInner → C1 → HomologyMatrixRepresentation → FT → D1 → BigGroupDescends) ∧ (D1 → CentralisersAndLinesOfBig) ∧ (BigGroupDescends → CentralisersAndLinesOfBig → BigGroupAlongChains ∧ ActionsAgreeingOnSubnormal) ∧ (CountableImpliesFiniteModuloInner → CentralisersAndLinesOfBig → FiniteImageAbelianSteps)
end ProPGrothendieck.PowerSeriesLayers
