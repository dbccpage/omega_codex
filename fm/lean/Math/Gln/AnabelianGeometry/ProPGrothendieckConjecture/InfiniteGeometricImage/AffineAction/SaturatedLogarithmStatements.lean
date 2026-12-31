import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.AffineAction.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.TriangularFlatStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.OrthogonalPairStatements

noncomputable section
namespace ProPGrothendieck.SO.A
open Multiplicative ProPGrothendieck.IR
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
open ProPGrothendieck.HyperbolicCurves (lg)
open ProPGrothendieck.SO.U (Kb)
open ProPGrothendieck.SO.F (HasGeneralizedWeight lm)
section
variable {p : ℕ} [Fact p.Prime] {Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p} (D : Subgroup (MulAut Y.Q)) (U : Subgroup Y.Q)
def SaturatedLogarithmImage : Subgroup Y.Q := .closure {y ∈ U | ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → (∀ t ∈ D, lg t l = 0) → l y = 0}
def IsRootDifference (y : Y.Q) : Prop := ∃ t ∈ D, ∃ (r : ℕ) (c : Fin r → U) (i j : Fin r), (∃ N, IsUnipotentLogarithm U t N) ∧ Kb U t (SaturatedLogarithmImage D U) ∧ SO.U.HasRootsOnCharacters U t (SaturatedLogarithmImage D U) c ∧ y = c i * (c j)⁻¹
def IsPairingWith (y : Y.Q) (l : Y.Q → ℂ_[p]) : Prop := IsZeroExtendedHom U l ∧ ∃ m, SO.U.IsPairingDual U y m ∧ ∀ z : U, l z = zC p (m z).toAdd
def Mx (k : ℕ) : Prop := ∀ n, n ≤ k ↔ ∃ U, IsOpenCharacteristicSubgroup U ∧ ∃ (w : List D) (l : Y.Q → ℂ_[p]), w.length = n ∧ IsZeroExtendedHom U l ∧ w.foldr (lg ·.1) l ≠ 0
def LogWordsPairRootsToZero (k : ℕ) : Prop := ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ (w : List D) (l : Y.Q → ℂ_[p]) y y', w.length = k → IsRootDifference D U y → IsRootDifference D U y' → IsPairingWith U y l → w.foldr (lg ·.1) l y' = 0
end
def CommonNodeExists : Prop := ForallSurfaceGroups fun p _ Y => ∀ (D : Subgroup (MulAut Y.Q)) k, (∀ t ∈ D, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ t ∧ HasMultiplier₂ t 1) → IsVirtuallyUnipotentOnLayers D → k ≠ 0 → Mx D k → LogWordsPairRootsToZero D k → ∃ x, ∀ t ∈ D, HoldsForPowersOnAllLayers p (.zpowers t) x
def ForallAutomorphismPairWithLogs (T : ∀ (p : ℕ) [Fact p.Prime] (Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p), (_ _ : MulAut Y.Q) → (_ _ : ℂ_[p]) → Prop) : Prop := ForallSurfaceGroups fun p _ Y => ∀ τ (s : MulAut Y.Q) q u, IsInfiniteTwistedPairMultiplier τ s q u → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ (τ (ofAdd 1)) → ‖(q : ℤ_[p]) - 1‖ < 1 →
  T p Y (τ (ofAdd 1)) s (lm p (zC p q)) (lm p (zC p u))
def AffineActionFrame : Prop := ForallAutomorphismPairWithLogs fun p _ Y t s L _ => L ≠ 0 ∧ HasMultiplier₂ t 1 ∧ IsVirtuallyUnipotentOnLayers (.zpowers t) ∧ ∀ U : Subgroup Y.Q, IsOpen (U : Set Y.Q) → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom U l → lg t (lg s l) - lg s (lg t l) = L • lg t l ∧
  ∀ y, IsRootDifference (.zpowers t) U y → lg t l = 0 → lg s l y = L * l y
def JordanBlockBottomWeights : Prop := ForallAutomorphismPairWithLogs fun p _ Y t s L _ => ∀ U, IsOpenCharacteristicSubgroup U → ∀ (l : Y.Q → ℂ_[p]) β, IsZeroExtendedHom U l → lg t l ≠ 0 → lg t (lg t l) = 0 → HasGeneralizedWeight s β (lg t l) → ∃ α : ℚ, (α = -1 ∨ 0 ≤ α) ∧ β = α * L
def LogNilpotencyIndexExists : Prop := ForallAutomorphismPairWithLogs fun _ _ _ t _ _ _ => ∃ k ≠ 0, Mx (.zpowers t) k
def NoPositiveBottomWithOneRoot : Prop := ForallAutomorphismPairWithLogs fun p _ Y t s L _ => ∀ U, IsOpenCharacteristicSubgroup U → ∀ (l : Y.Q → ℂ_[p]) (α : ℚ), IsZeroExtendedHom U l → 0 < α → lg t (lg t l) = 0 → HasGeneralizedWeight s (α * L) (lg t l) → (∀ y, IsRootDifference (.zpowers t) U y → lg t l y = 0) → lg t l = 0
def CyclicLogWordsPairRootsToZero : Prop := ForallAutomorphismPairWithLogs fun _ _ _ t _ _ _ => ∀ k ≠ 0, Mx (.zpowers t) k → LogWordsPairRootsToZero (.zpowers t) k
def RootsMapOntoRoots : Prop := ForallSurfaceGroups fun _ _ Y => ∀ (k : MulAut Y.Q) (U U' B B' : Subgroup Y.Q), U' ≤ U → B' ≤ B → IsOpen (U' : Set Y.Q) → SO.U.IsSaturatedLatticePreimage U B → SO.U.IsSaturatedLatticePreimage U' B' → SO.U.PrimePowerUnipotentOnLayers k → ∀ N r r' (c : Fin r → U) (c' : Fin r' → U'), IsUnipotentLogarithm U' k N → Kb U k B → Kb U' k B' →
  SO.U.HasRootsOnCharacters U k B c → SO.U.HasRootsOnCharacters U' k B' c' → B ≠ U → (∀ i, ∃ j, (c i : Y.Q)⁻¹ * c' j ∈ B) ∧ ∀ j, ∃ i, (c i : Y.Q)⁻¹ * c' j ∈ B
def FixingNormalSubgroupKillsImage : Prop := ForallSurfaceGroups fun p _ Y => ∀ (A : List (MulAut Y.Q) →₀ ℂ_[p]) (f : (Y.Q → ℂ_[p]) → Y.Q → ℂ_[p]) (N : Subgroup Y.Q), (∀ w ∈ A.support, ∀ k ∈ w, HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ k) → (∀ l, f l = A.sum fun w a => a • w.foldr lg l) → N.Normal → N ≠ ⊥ →
  (∀ V : Subgroup Y.Q, V.Normal → IsOpen (V : Set Y.Q) → ∀ l, IsZeroExtendedHom V l → ∀ g ∈ N, f l ∘ MulAut.conj g = f l) → ∀ V : Subgroup Y.Q, IsOpen (V : Set Y.Q) → ∀ l, IsZeroExtendedHom V l → f l = 0
def WeightCountingStatement : Prop := ForallSurfaceGroups fun p _ Y => ∀ s u (S : List ℂ_[p]), HyperbolicCurves.ActsTriviallyOnFrattiniQuotient p ⊤ s → HasMultiplier₂ s u → (∀ V, IsOpenCharacteristicSubgroup V → ∀ l : Y.Q → ℂ_[p], IsZeroExtendedHom V l → S.foldr (fun β f => lg s f - β • f) l = 0) → 0 ∈ S
def SaturatedLogarithmImplications : Prop := (LF → AffineActionFrame → JordanBlockBottomWeights → LogNilpotencyIndexExists) ∧ (AffineActionFrame → RootsMapOntoRoots → NoPositiveBottomWithOneRoot) ∧ (AffineActionFrame → JordanBlockBottomWeights → RootsMapOntoRoots → FixingNormalSubgroupKillsImage → WeightCountingStatement → NoPositiveBottomWithOneRoot → CyclicLogWordsPairRootsToZero) ∧ (RootsMapOntoRoots → FixingNormalSubgroupKillsImage → CommonNodeExists) ∧ (AffineActionFrame → LogNilpotencyIndexExists → CyclicLogWordsPairRootsToZero → CommonNodeExists → NormalSubgroupNodeGivesNode → VirtuallySolubleAction.FiniteOrbitOfAllLayers → CyclicClassFiniteOrbit)
end ProPGrothendieck.SO.A
