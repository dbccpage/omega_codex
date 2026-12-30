import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.ConverseDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.DoubleDefs

noncomputable section
namespace ProPGrothendieck.MarkedSurfaceGroups
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc)
open AbsoluteGrothendieck.CuspedSurfaceGroupWeights (MarkSys)
section
variable (p : ℕ) [Fact p.Prime] {Q : Type} [Group Q] [TopologicalSpace Q] {g n : ℕ} (a b : Fin g → Q) (x : Fin (n + 1) → Q) (G : Set (Q → Q))
def HasZariskiDenseSymplecticImage₂ : Prop := ∃ l : Fin g ⊕ Fin g → Q →* Multiplicative ℤ_[p], (∀ k, l k ∈ ClosedSurfaceCharacters p x ∧ ∀ i, (l k (Sum.elim a b i)).toAdd = if i = k then 1 else 0) ∧ ∀ f : MvPolynomial ((Fin g ⊕ Fin g) × (Fin g ⊕ Fin g)) ℚ_[p],
  (∀ c ∈ G, f.eval (fun z => ((l z.2 (c (Sum.elim a b z.1))).toAdd : ℚ_[p])) = 0) → ∀ A ∈ Matrix.symplecticGroup (Fin g) ℚ_[p], f.eval (fun z => A z.1 z.2) = 0
def D2 : Prop := ∀ c c', c ≠ c' → ∀ (s : ℤ_[p]) (v : Q), s ≠ 0 → ∃ k ∈ G, ∃ t t', k (x c) = t * x c * t⁻¹ ∧ k (x c') = t' * x c' * t'⁻¹ ∧ ∃ l ∈ ClosedSurfaceCharacters p x, s * (l (t / t')).toAdd ≠ (l (k v / v)).toAdd
end
def ForallPuncturedSubPadicExtension (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (T : ℕ → ℕ → Cardinal → (_ _ _ _ : Prop) → Prop) : Prop := ForallProfiniteExtension K fun Ω Q _ _ _ F _ _ _ _ _ R j π => ∀ g n (a b : Fin g → Q) (x : Fin (n + 1) → Q) G,
  MarkSys p a b x → (∀ U : OpenSubgroup Q, ∃ e, U.toSubgroup.index = p ^ e) → (∀ e c, ∃ q, e * j (x c) * e⁻¹ ∈ (Cyc (q * x c * q⁻¹)).map j) → G = {k | ∃ e, π e ∈ Ge F ∧ ∀ y, j (k y) = e * j y * e⁻¹} →
    T g n (Algebra.trdeg K F) (∀ e c, ∃ q w, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (x c) (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) w ∧ e * j (x c) * e⁻¹ = j (q * w * q⁻¹))
      (∃ (ι : algebraicClosure K Ω →+* PadicAlgCl p) (m : Ideal (integralClosure R Ω)) (C : Finset (algebraicClosure K Ω)), m.IsMaximal ∧
        FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (Set.range fun c : K => ι (algebraMap _ _ c))) ∧ ∀ e, (∀ y z : integralClosure R Ω, z.1 = π e y → (z ∈ m ↔ y ∈ m)) → (∀ y ∈ C, π e y = y) →
          (∀ y z : algebraicClosure K Ω, (z : Ω) = π e y → ‖ι y‖ ≤ 1 → ‖ι z - ι y‖ < 1) → ∃ q w, AbsoluteGrothendieck.MarkedGraphOfGroups.IsPadicPower₄ p (x 0) (cyclotomicCharacter Ω p (π e).toRingEquiv : ℤ_[p]ˣ) w ∧ e * j (x 0) * e⁻¹ = j (q * w * q⁻¹))
      (HasZariskiDenseSymplecticImage₂ p a b x {k ∈ G | IsConj (x 0) (k (x 0))} ∧ D2 p x G) (SurfaceActionLimitTower.IsHyperbolicCurveArithmeticGroup p {p} (In x) j π)
def PositiveGenusSubPadicCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → IsSubPadic p K → ForallPuncturedSubPadicExtension p K fun g _ _ h _ s c => 1 ≤ g → h → s → c
def GenusTwoInertiaCriterion : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K], p ≠ 2 → ForallPuncturedSubPadicExtension p K fun g _ _ _ i s c => 2 ≤ g → i → s → c
def MarkedZariskiDenseMembers : Prop := ∀ (p : ℕ) [Fact p.Prime] (r k d : ℕ), p ≠ 2 → 1 ≤ r → 1 ≤ d → ¬ ForallPuncturedSubPadicExtension p ℚ_[p] fun g n t h i s _ => g = r → n = k → t = d → h → i → ¬ s
def DenseImpliesOpenScalarSplits : Prop := ∀ (p : ℕ) [Fact p.Prime] (M : MarkedGroupWithDouble p) (E : Type) [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] (κ : E →* MulAut M.Q) (η : E → ℤ_[p]ˣ) (G : Subgroup E),
  (Continuous fun z : E × M.Q => κ z.1 z.2) → (∀ e, ∃ τ, M.RaisesMarksToPower (κ e) (η e) τ) → IsClosed (G : Set E) → (∀ e ∈ G, η e = 1) → (HasZariskiDenseSymplecticImage₂ p M.a M.b M.x ((κ ·) '' G) ↔ HasOpenSymplecticImage₂ p M.a M.b M.x ((κ ·) '' G)) ∧
    (G.Normal → (Set.range η).Infinite → HasOpenSymplecticImage₂ p M.a M.b M.x ((κ ·) '' G) → (D2 p M.x ((κ ·) '' G) ↔ D1 p M.x ((κ ·) '' G)))
def OfU : Prop := (DenseImpliesOpenScalarSplits → AllTypesOverSubPadicField → PositiveGenusSubPadicCriterion) ∧ (DenseImpliesOpenScalarSplits → CurveOfOpenImageAndInertia → PositiveGenusSubPadicCriterion → GenusTwoInertiaCriterion) ∧ (DenseImpliesOpenScalarSplits → ExistsMemberAllMovingTypes → MarkedZariskiDenseMembers)
end ProPGrothendieck.MarkedSurfaceGroups
