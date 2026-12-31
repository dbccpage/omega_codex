import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SmoothFibreTowers.CanonicalFormsSeparatePoints
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.LemmasPart03.Statement


noncomputable section

namespace ProPGrothendieck.MonodromyTensorLemmas.E
open Filter Topology Module AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal ProPGrothendieck.CurveTowers ProPGrothendieck.MotivicMarkedExtensions ProPGrothendieck.MotivicMarkedExtensions.T1 ProPGrothendieck.MotivicMarkedExtensions.T1.K
open AbsoluteGrothendieck.L0 (Qb)
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open ProPGrothendieck.MarkedExtensions₂.M (IsInertiaMap)

section
variable (p : ℕ) [Fact p.Prime] {K κ P E : Type} [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Group E] [TopologicalSpace E] (j : P →* E) (π : E →* (κ ≃ₐ[K] κ))

def HasRelatedCurveActionAtEveryPrime (R : ∀ (_ : OpenSubgroup P) (_ : E) (V : Type) [AddCommGroup V] [Module ℂ_[p] V], End ℂ_[p] V → Prop) : Prop :=
  ∀ O : OpenSubgroup P, ∃ (Δ F : Type) (_ : Group Δ) (_ : TopologicalSpace Δ) (_ : Pf Δ) (_ : Field F) (_ : Algebra κ F) (_ : IsAlgClosed F) (f : Δ →* E) (r : ℕ) (C : Fin r → IntermediateField κ F) (σ : Δ →* Equiv.Perm (Fin r))
    (a : Δ → Fin r → RingAut F) (ρ : Δ → End ℂ_[p] (AbsoluteGenusZero.CurveHomProduct p C)), Continuous f ∧ IsOpen (f.range : Set E) ∧ (∀ i, Cv (C i) ∅ ∧ ∀ z ∈ C i, IsOpen {e | σ e i = i ∧ a e i z = z} ∧ ∀ e e', a (e' * e) i z = a e' (σ e i) (a e i z)) ∧
      ∀ e, AbsoluteGenusZero.IsCurvePermutingAction C (π (f e)) (σ e) (a e) (ρ e) ∧ (∀ x : O, ∃ y : O, j y = f e * j x * (f e)⁻¹) ∧ R O (f e) _ (ρ e)

end

def AAAtEveryPrime (R : ∀ (p : ℕ) [Fact p.Prime] (K κ P E : Type) [Field K] [Field κ] [Algebra K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E], (P →* E) → (E →* (κ ≃ₐ[K] κ)) → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (K κ P E : Type) [Field K] [NumberField K] [Field κ] [Algebra K κ] [IsAlgClosure K κ] [Group P] [TopologicalSpace P] [Pf P] [Group E] [TopologicalSpace E] [Pf E] j π, 2 ≤ p → IsGaloisExtensionByGroup j π → R p K κ P E j π

end ProPGrothendieck.MonodromyTensorLemmas.E
