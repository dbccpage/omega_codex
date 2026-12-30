import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.FiniteOrbits.Statements.FiniteOrbit

noncomputable section
namespace ProPGrothendieck.SO.CurveTowers₂
def PadicHomsKillFibre (p : ℕ) [Fact p.Prime] {Q E : Type} [Group Q] [Group E] [TopologicalSpace E] (j : Q →* E) : Prop := ∀ (U : OpenSubgroup E) (f : U →* Multiplicative ℤ_[p]), Continuous f → ∀ u : U, u.1 ∈ j.range → f u = 1
def ForallImageCurveKillFibre (T : Prop → Prop → Prop → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharZero K], p ≠ 2 → (⊤ : IntermediateField ℚ K).FG → MarkedSurfaceGroups.ForallProfiniteExtension K fun _ Q E _ _ F _ _ _ _ _ _ j π => ∀ g (a b : Fin g → Q), IsProPSurfaceGroup p a b →
  (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → T ((j.range ⊔ Subgroup.centralizer (j.range : Set E)).relIndex ((Ge F).comap π) = 0) (SurfaceActionLimitTower.IsCompleteCurveGroup₂ p π) (PadicHomsKillFibre p j)
def CurveIffPadicHomsKillFibre : Prop := ForallImageCurveKillFibre fun i c k => i → (c ↔ k)
def CurveImpliesPadicHomsKillFibre : Prop := ForallImageCurveKillFibre fun _ c k => c → k
def NodeGivesPadicHom : Prop := ForallSurfaceGroups fun p _ Y => ∀ (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (j : Y.Q →* E), Continuous j → Function.Injective j → j.range.Normal →
  (j.range ⊔ Subgroup.centralizer (j.range : Set E)).index = 0 → PadicHomsKillFibre p j → SurfaceActionLimitTower.HasNoFiniteCyclicOrbit j
def HasSurfaceGroupTower (p : ℕ) [Fact p.Prime] {H : Type} [Group H] [TopologicalSpace H] (M : Subgroup H) : Prop := ∃ (n : ℕ) (N : ℕ → Subgroup H), IsOpen (N 0 : Set H) ∧ N n = M ∧ ∀ i < n, ((N (i + 1)).subgroupOf (N 0)).Normal ∧
  ∃ (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p) (f : N i →* Y.Q), Continuous f ∧ Function.Surjective f ∧ f.ker.map (N i).subtype = N (i + 1)
def NearIdentityPreservesKernel : Prop := ∀ (p : ℕ) [Fact p.Prime] (H : Type) [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H] [TotallyDisconnectedSpace H] (M : Subgroup H) (S : Finset H), M.Normal → M = (Subgroup.closure S).topologicalClosure → HasSurfaceGroupTower p M →
  ∃ W : OpenSubgroup H, ∀ k : MulAut H, Continuous k → (∀ h, k h * h⁻¹ ∈ W) → M.map k.toMonoidHom = M
def NormalSubgroupsFewGenerators : Prop := ForallSurfaceGroups fun _ _ Y => ∀ r : ℕ, ∃ O : OpenSubgroup Y.Q, ∀ (S : Finset Y.Q) (A : Subgroup Y.Q), S.card ≤ r → A = (Subgroup.closure S).topologicalClosure → A.Normal → A ≤ O → A = ⊥
def CurveTowerImplications₂ : Prop := (FiniteOrbits₃.FiniteOrbitGraph → NodeGivesPadicHom) ∧ (A.L0 → NodeGivesPadicHom → CurveImpliesPadicHomsKillFibre → CurveIffPadicHomsKillFibre) ∧ (NormalSubgroupsFewGenerators → NearIdentityPreservesKernel)
end ProPGrothendieck.SO.CurveTowers₂
