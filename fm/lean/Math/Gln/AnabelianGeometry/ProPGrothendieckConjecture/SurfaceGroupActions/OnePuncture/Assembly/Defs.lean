import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.LeadingTermStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.CupProduct.StableLevelsDefs

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Matrix
open ProPGrothendieck.SurfaceGroupOuterActions.B (ad RelationDerivative vl)
def OnePunctureFrame.TwoMinorsCondition₂ {p : ℕ} [Fact p.Prime] {X : Fr p} (M : OnePunctureFrame X) {σ n : Type} [Fintype n] [DecidableEq n] (b : Prop) (ρ : X.Q →* Matrix n n (PS p σ)) (i : ℕ) : Prop := HasScalarCommutant₃ ρ ∧
  (∃ (D : Fin ((2 * M.C.g - 1) * Fintype.card n ^ 2 + 1) → X.Q → Matrix n n (PS p σ)) (w w' : _ → WordCombination X),
    (∀ j, IsFamilyDerivation ρ (D j) ∧ (b → ∃ (m : M.C.I) (k l : n), D j ∘ M.z = Pi.single (M := fun _ => Matrix n n (PS p σ)) m (single k l 1))) ∧ (of fun k j => M.dF ρ (w k) (w' k) (D j)).det ≠ 0) ∧
  ∃ (v : Fin ((2 * M.C.g - 1) * Fintype.card n ^ 2 + 1) → M.C.I → Matrix n n (PS p σ)) (s : _ → M.C.I × n × n), (of fun k j => v j (s k).1 (s k).2.1 (s k).2.2).det ≠ 0 ∧
    ∀ j, (∃ k, v j = Pi.single k (ρ (M.z k))) ∨ ∃ w, HasOrderWithLeadingTerm w i 0 ∧ v j = cw (ev w) ρ ∘ M.z
def CornerMatrixIdentities : Prop := ∀ (A n : Type) [CommRing A] [Fintype n] [DecidableEq n] (g : ℕ), (∀ x y : Fin g ⊕ Fin g → Matrix n n A, ck 1 x y = (mu x y).trace) ∧
  ∀ r x y : Fin g ⊕ Fin g → Matrix n n A, (∀ i, IsUnit (r i)) → IsLinearMap A (ck r x) ∧ IsLinearMap A (ck r · y) ∧
    (∀ (B : Type) [CommRing B] (f : A →+* B), ck (fun i => (r i).map f) (fun i => (x i).map f) (fun i => (y i).map f) = f (ck r x y)) ∧
    (∀ P : GL n A, ck (ad P ∘ r) (ad P ∘ x) (ad P ∘ y) = ck r x y) ∧ (∀ i D, IsUnit (du r D i)) ∧
    (IsLinearMap A fun t : Fin 3 → Fin g ⊕ Fin g → Matrix n n A => (ck (du r (t 0)) (du x (t 1)) (du y (t 2))).snd) ∧
    (∀ x' y', (ck (du r 0) (du x x') (du y y')).snd = ck r x' y + ck r x y') ∧
    ∀ Z, (ck (du r fun i => Z * r i - r i * Z) (du x fun i => Z * x i - x i * Z) (du y fun i => Z * y i - y i * Z)).snd = 0
def ExistsDerivationAtLoop : Prop := ∀ (A n G : Type) [CommRing A] [Fintype n] [DecidableEq n] [Group G] (g : ℕ) (a b : Fin g → G) (r : G →* Matrix n n A) (D : G → Matrix n n A),
  (∀ x y, D (x * y) = D x * r y + r x * D y) → D (rel a b) = RelationDerivative (r.toHomUnits ∘ a) (r.toHomUnits ∘ b) (D ∘ Sum.elim a b) * r (rel a b)
def GoodIffTwoMinors : Prop := ForAllMatrixFamilies fun _ _ _ _ _ _ _ ρ => ∀ (M : OnePunctureFrame _) i, (M.Gd ρ i → M.TwoMinorsCondition₂ True ρ i) ∧ (M.TwoMinorsCondition₂ False ρ i → M.Gd ρ i)
def ClosedWordsLiftUpToInner : Prop := ForAllOnePunctureFrames fun p _ X M => ∀ (w : SurfaceGroupOuterActions.GeometricWordSpace M.C) c, ∃ (w' : WordCombination X) (l : X.Q →₀ ℚ_[p]),
  (∀ f h : X.F, IsKilledByIteratedDifferences ⊤ c f → IsKilledByIteratedDifferences ⊤ c h → (l.sum fun v r => r • (f v * h v)) = (l.sum fun v r => r • f v) * h 1 + f 1 * l.sum fun v r => r • h v) ∧
  ∀ f, SurfaceGroupOuterActions.IsKilledByAugmentationPower ⊤ c f → ∀ y, SurfaceGroupOuterActions.ev w f (M.q y) = ev w' (f ∘ M.q) y + l.sum fun v r => r • (f (M.q (v * y)) - f (M.q (y * v)))
end ProPGrothendieck.SurfaceGroupOuterActions.K
