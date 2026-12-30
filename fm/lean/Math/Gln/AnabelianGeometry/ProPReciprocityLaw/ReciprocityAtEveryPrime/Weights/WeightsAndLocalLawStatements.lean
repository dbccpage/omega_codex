import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.WeightOneDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part10
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Monodromy.StatementPart02

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Dyadic.Weights

open Filter Topology ProPGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal

structure Surface (p : ℕ) where
  Q : Type
  [group : Group Q]
  [topology : TopologicalSpace Q]
  [profinite : MeasureValuedCocycles.Pf Q]
  g : ℕ
  a : Fin g → Q
  b : Fin g → Q
  pro : ∀ O : OpenSubgroup Q, ∃ e, O.toSubgroup.index = p ^ e
  presentation : IsProPSurfaceGroup p a b

attribute [instance] Surface.group Surface.topology Surface.profinite

variable {p : ℕ} [Fact p.Prime]

def HasMultiplier {Y : Surface p} (s : MulAut Y.Q) (u : ℤ_[p]ˣ) : Prop :=
  Continuous s ∧ ∀ l m : Y.Q →* Multiplicative ℤ_[p], Continuous l → Continuous m →
    om p (s ∘ Y.a) (s ∘ Y.b) l m = u * om p Y.a Y.b l m

structure IsHodgeTate {Q E : Type} [Group Q] [TopologicalSpace Q] [Group E] [TopologicalSpace E] (j : Q →* E)
    (κ : E →* MulAut Q) (r : E →* padicAbsGaloisGroup p) : Prop where
  continuous_inclusion : Continuous j
  injective : Function.Injective j
  continuous : Continuous r
  isOpen : IsOpen (r.range : Set (padicAbsGaloisGroup p))
  ker : r.ker = j.range
  conj : ∀ e q, j (κ e q) = e * j q * e⁻¹
  weights : SurfaceGroupOuterActions.K.HasWeightsZeroOneAlong p (κ ·) r Set.univ

variable (p)

structure WeightTheorems₂ : Prop where
  multiplier : ∀ (Y : Surface p) (s : MulAut Y.Q), Continuous s → ∃ u, HasMultiplier s u
  inertia : ∀ (Y : Surface p) (E : Type) [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (j : Y.Q →* E) κ
    (r : E →* padicAbsGaloisGroup p) (μ : E → ℤ_[p]ˣ), IsHodgeTate j κ r → (∀ e, HasMultiplier (κ e) (μ e)) →
    ∃ m ≤ 1, ∀ᶠ e in 𝓝 1, r e ∈ padicInertiaSubgroup p → μ e = padicCyclotomicChar (r e) ^ m
  cyclotomic : ∀ (K Ω : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    (μ : Gal(Ω/K) →* ℤ_[p]ˣ), Continuous μ → MotivicMarkedExtensions.X.IsTrivialOrChiOnInertia μ → MotivicMarkedExtensions.X.DominatesAtConjugates μ → ∀ᶠ σ in 𝓝 1, μ σ = MeasureValuedCocycles.cy p K Ω σ
  layers : ∀ (K Ω Q E : Type) [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω] [Group Q]
    [TopologicalSpace Q] [MeasureValuedCocycles.Pf Q] [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (j : Q →* E) (π : E →* Gal(Ω/K)),
    MotivicMarkedExtensions.T1.IsGaloisExtensionByGroup j π → MonodromyTensorLemmas.E.IsProPSurfaceGroup₃ p Q → MonodromyTensorLemmas.E.B.LayerTraceIsCurveCoefficient p j π → MonodromyTensorLemmas.E.AuxiliaryRootCondition p j π ∧ MonodromyTensorLemmas.E.HasWeightsZeroOne₃ p j π ∧
      ∀ κ : E →* MulAut Q, (∀ e q, j (κ e q) = e * j q * e⁻¹) → MonodromyTensorLemmas.Kw p κ

def LocalLaw : Prop :=
  ∀ (Y : Surface p) (E : Type) [Group E] [TopologicalSpace E] [MeasureValuedCocycles.Pf E] (j : Y.Q →* E) κ (r : E →* padicAbsGaloisGroup p),
    IsHodgeTate j κ r → (∃ U : OpenSubgroup E, ∀ e ∈ U, HasMultiplier (κ e) (padicCyclotomicChar (r e))) →
    (∀ y ≠ 1, ¬MarkedSurfaceGroups.HasFiniteOrbitUnder κ Set.univ y) → MarkedSurfaceGroups.ActsAsOnCurve p κ r Set.univ {p} {{1}}

end MainClauses.AnabelianReciprocity.ProP.Dyadic.Weights
