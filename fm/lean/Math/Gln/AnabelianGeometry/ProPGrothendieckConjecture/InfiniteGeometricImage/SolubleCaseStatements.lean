import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.Statement
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.Statements.FiniteOrderCharacters
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.InertiaCharacterStatements

noncomputable section
namespace ProPGrothendieck.SO
open ProPGrothendieck.VirtuallySolubleAction (HoldsForPowersOnAllLayers)
open ProPGrothendieck.SurfaceActionWeightCriterion (ClosedProPSurfaceGroup)
open ProPGrothendieck.SurfaceGroupOuterActions.C (IsZeroExtendedHom)
open ProPGrothendieck.MarkedSurfaceGroups (IsOpenCharacteristicSubgroup)
section
variable {p : ℕ} [Fact p.Prime] (Y : ClosedProPSurfaceGroup p)
abbrev In : Subgroup (MulAut Y.Q) := MulAut.conj.range
variable {Y}
def HasMultiplier₂ (c : MulAut Y.Q) (u : ℤ_[p]ˣ) : Prop := Continuous c ∧ ∀ l l' : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous l' → om p (c ∘ Y.a) (c ∘ Y.b) l l' = u * om p Y.a Y.b l l'
def IsCompactOverInner (G : Subgroup (MulAut Y.Q)) : Prop := In Y ≤ G ∧ ∃ (E : Type) (_ : Group E) (_ : TopologicalSpace E) (_ : IsTopologicalGroup E) (_ : CompactSpace E) (κ : E →* MulAut Y.Q), (Continuous fun z : E × Y.Q => κ z.1 z.2) ∧ G = κ.range
abbrev pb (k : MulAut Y.Q) : Module.End ℂ_[p] (Y.Q → ℂ_[p]) := LinearMap.funLeft _ _ k
variable (O : Subgroup Y.Q)
def EqOnHomology (A B : Module.End ℂ_[p] (Y.Q → ℂ_[p])) : Prop := ∀ l, IsZeroExtendedHom O l → A l = B l
def IsUnipotentLogarithm (k : MulAut Y.Q) (N : Module.End ℂ_[p] (Y.Q → ℂ_[p])) : Prop := ∃ m, EqOnHomology O ((pb k - 1) ^ m) 0 ∧ N = ∑ i ∈ Finset.range m, ((-1) ^ i / (i + 1) : ℂ_[p]) • (pb k - 1) ^ (i + 1)
def uu (D : Subgroup (MulAut Y.Q)) : Submodule ℂ_[p] (Module.End ℂ_[p] (Y.Q → ℂ_[p])) := .span _ {N | ∃ k ∈ D, IsUnipotentLogarithm O k N}
def IsVirtuallyUnipotentOnLayers (D : Subgroup (MulAut Y.Q)) : Prop := ∀ k ∈ D, ∀ O, IsOpenCharacteristicSubgroup O → ∃ n ≠ 0, ∃ N, IsUnipotentLogarithm O (k ^ n) N
def IsVirtuallySolubleOnLayers (G : Subgroup (MulAut Y.Q)) : Prop := ∀ O, IsOpenCharacteristicSubgroup O → ∃ (P : Subgroup G) (d : ℕ), P.index ≠ 0 ∧ ∀ e ∈ derivedSeries P d, EqOnHomology O (pb e.1.1) 1
def HasRationalWeight (q : ℤ_[p]ˣ) (β : ℂ_[p]) (w : ℚ) : Prop := ∃ n : ℕ, n ≠ 0 ∧ β ^ (n * w.den) = zC p q ^ (n * w.num)
def PowerKeptOnFlags (G : Subgroup (MulAut Y.Q)) (s : MulAut Y.Q) : Prop := ∀ O, IsOpenCharacteristicSubgroup O → ∃ n ≠ 0, ∃ (r : ℕ) (W : ℕ → Submodule ℂ_[p] (Y.Q → ℂ_[p])), W 0 = ⊥ ∧ (∀ l, l ∈ W r ↔ IsZeroExtendedHom O l) ∧ ∀ i, W i ≤ W (i + 1) ∧ ∀ l ∈ W (i + 1),
  pb (s ^ (n : ℕ)) l ∈ W (i + 1) ∧ (∀ k ∈ In Y, pb k l ∈ W (i + 1)) ∧ ∀ g ∈ G, pb (g * s ^ n * g⁻¹) l - pb (s ^ n) l ∈ W i
def IsInfiniteNodeFree (G : Subgroup (MulAut Y.Q)) : Prop := IsCompactOverInner G ∧ (In Y).relIndex G = 0 ∧ (∀ k ∈ G, ∀ u, HasMultiplier₂ k u → IsOfFinOrder u) ∧ ∀ x, ¬ HoldsForPowersOnAllLayers p G x
end
def ForallSurfaceGroups (T : ∀ (p : ℕ) [Fact p.Prime], ClosedProPSurfaceGroup p → Prop) : Prop := ∀ (p : ℕ) [Fact p.Prime] Y, T p Y
def NormalSubgroupNodeGivesNode : Prop := ForallSurfaceGroups fun p _ Y => ∀ G P : Subgroup (MulAut Y.Q), IsCompactOverInner G → IsCompactOverInner P → G ≤ P → P ≤ Subgroup.normalizer (G : Set _) → (In Y).relIndex G = 0 → (∀ k ∈ G, ∀ u, HasMultiplier₂ k u → IsOfFinOrder u) → ∀ x, HoldsForPowersOnAllLayers p G x → ∃ x, HoldsForPowersOnAllLayers p P x
def LF : Prop := ForallSurfaceGroups fun _ _ Y => ∀ k : MulAut Y.Q, Continuous k → (∀ O, IsOpenCharacteristicSubgroup O → ∃ n ≠ 0, EqOnHomology O (pb (k ^ n)) 1) → ∃ n ≠ 0, k ^ (n : ℕ) ∈ In Y
def OuterCentraliserStatement : Prop := ForallSurfaceGroups fun _ _ Y => ∀ (s t : MulAut Y.Q) q, HasMultiplier₂ s q → ¬ IsOfFinOrder q → HasMultiplier₂ t 1 → s * t * s⁻¹ * t⁻¹ ∈ In Y → ∃ n ≠ 0, t ^ (n : ℕ) ∈ In Y
def UnipotentSubgroupWeights : Prop := ForallSurfaceGroups fun _ _ Y => ∀ (G D : Subgroup (MulAut Y.Q)) s q, IsInfiniteNodeFree G → IsCompactOverInner D → D ≤ G → IsVirtuallyUnipotentOnLayers D → HasMultiplier₂ s q → ¬ IsOfFinOrder q → s ∈ Subgroup.normalizer (D : Set _) →
  PowerKeptOnFlags G s → ∀ O, IsOpenCharacteristicSubgroup O → ∀ N ∈ uu O D, ∀ α, EqOnHomology O (N * pb s) (α • (pb s * N)) → ¬ EqOnHomology O N 0 →
    (∃ w ≠ 0, HasRationalWeight q α w) ∧ (HasRationalWeight q α 1 → ∀ l β (m : ℕ), IsZeroExtendedHom O l → ((pb s - β • 1) ^ m) l = 0 → N l ≠ 0 → HasRationalWeight q β 0 ∨ HasRationalWeight q β 1 ∨ HasRationalWeight q β 2)
def LC : Prop := SurfaceActionLimitTower.M.ForAllHigherBases fun _ _ _ Z W => W.d = 1 → (∀ e, Z.H2 e) → IsVirtuallySolubleOnLayers Z.κ.range → ¬ IsInfiniteNodeFree (Z.pr.ker.map Z.κ)
def SolubleCase : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → VirtuallySolubleAction.ForAllSurfaceGroupActions₂ p K fun _ _ f s _ i => i → f → s
def OfS : Prop := (VirtuallySolubleAction.FiniteOrbitOfAllLayers → NormalSubgroupNodeGivesNode → LC → SolubleCase) ∧ (VirtuallySolubleAction.SubPadicCurveCriterion → SolubleCase → CurveIffNoFiniteOrbit) ∧ (VirtuallySolubleAction.MM → FunctionFieldQuotientCounterexample)
theorem lp_of (mv : VirtuallySolubleAction.SubPadicCurveCriterion) (sc : SolubleCase) : CurveIffNoFiniteOrbit := fun p _ K _ o s Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 h3 h4 h5 h6 h7 h8 g a b u v w i =>
  (mv p K o s Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b u v w i).trans (and_iff_left_of_imp (sc p K o s Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g a b u v w i))
theorem lm_of (m : VirtuallySolubleAction.MM) : FunctionFieldQuotientCounterexample := fun p _ r d o a b H => m p r d o a b fun Ω Q E _ _ _ F _ A R _ _ _ _ _ _ _ _ _ _ j π h1 h2 h3 h4 h5 h6 h7 h8 g x y u v w e f i n =>
  (H Ω Q E F A R j π h1 h2 h3 h4 h5 h6 h7 h8 g x y u v w e f i n).elim
end ProPGrothendieck.SO
