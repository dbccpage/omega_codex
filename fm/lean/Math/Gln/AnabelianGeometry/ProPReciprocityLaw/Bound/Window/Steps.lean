import Gln.AnabelianGeometry.ProPReciprocityLaw.Bound.Presentation
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Heights.SmallIndexReductions.Statement
import Gln.AbelianVarieties.PadicPeriodBound.TranscendenceDegreeOne.Families.DegreeOnePoint.GradedSumOfCopies

set_option autoImplicit false

open Filter Fintype NumberField
open scoped NNReal

namespace MainClauses.AnabelianReciprocity.ProP.Bound

open AbcFoundations HCone HeightLimitLattices HeightLimitLattices.Gr HeightLimitLattices.WF FiniteLengthSystem PeriodBoundConeSystems JetModuleSystems TranscendenceDegreeOne TranscendenceDegreeOne.E

section

variable {b : PeriodBoundConeSystems.Base} {A : Arith} {dg : Degree A} {K : Type} [Field K] [NumberField K] {p : ℕ}
  [Fact p.Prime] {W : BoundedHeightWordSystem dg b (cF K)} {io : K →+* ℂ_[p]} {r : ℕ → ℕ} {m : LevelwiseModuleStructure W.L} {o : Pw io r}

structure KeepsDistances (w : FixedPlaceWindow m o) (H : ℕ → ℝ) {κ : ExponentialSizeIndexSets b}
    (R : w.S.X κ → w.S.X κ → Prop) : Prop where
  gr : ∀ d (ρ : RenamingFamily κ) y y', IsConstantOnFibres (G := CoverAuxTypeFamily) d ρ → R y y' → R (w.S.gr d ρ y) (w.S.gr d ρ y')
  box : ∀ (a : ℝ≥0) x x' y y', R x x' → R y y' → R (a • (x ⊞₂ y)) (a • (x' ⊞₂ y'))
  dist_eq : ∀ x x' y y', R x x' → R y y' → dist x y = dist x' y'
  dist_red_eq : ∀ x x' y y', R x x' → R y y' → ∀ ch : Chain,
    (∀ᶠ j in (b.U : Filter ℕ), ch.n j * b.H₀ j ≤ H j) →
    dist ((w.g ch).D.red x) ((w.g ch).D.red y) = dist ((w.g ch).D.red x') ((w.g ch).D.red y')

def SameImages (w : FixedPlaceWindow m o) (H : ℕ → ℝ) {ι κ : ExponentialSizeIndexSets b} (t t' : Mat o.O κ ι) : Prop :=
  ∃ R : w.S.X κ → w.S.X κ → Prop, KeepsDistances w H R ∧
    ∀ u ∈ W.K H ι, ∀ y y', Img w.S t (w.D.red u) y → Img w.S t' (w.D.red u) y' → R y y'

end

def SameImagesOfPresentation : Prop :=
  ∀ (A : Arith) (dg : Degree A) (b : PeriodBoundConeSystems.Base) (K : Type) [Field K] [NumberField K]
    (W : BoundedHeightWordSystem dg b (cF K)) (m : LevelwiseModuleStructure W.L), W.Laws →
    ∀ (p : ℕ) [Fact p.Prime] (io : K →+* ℂ_[p]) (r : ℕ → ℕ) (o : Pw io r) (w : FixedPlaceWindow m o), WindowLaws₂ w →
    ∀ (ι κ : ExponentialSizeIndexSets b) (t : Bool → Mat o.O κ ι) (H₁ : ℕ → ℝ) (C : ℕ), Bud b H₁ →
      Tendsto H₁ b.U atTop →
      (∀ᶠ j in (b.U : Filter ℕ), card (ι.ι j) ≤ C * card (κ.ι j) ∧
        card (κ.ι j) ≤ C * card (ι.ι j) ∧ Real.log (r j) ≤ C * b.H₀ j ∧
        Real.log (Module.finrank ℚ_[p] (o.k j)) ≤ H₁ j ∧
        ∃ (H N ρ : ℕ) (ψ : Bool → κ.ι j × ι.ι j → PadicFieldIntegerSubring (o.k j)), H₁ j ≤ H ∧
          H ^ 10 * (N + ρ) ≤ r j ∧ (∀ i y x, t i j y x = o.π j (ψ i (y, x))) ∧
          Nonempty (Presentation io (PadicFieldIntegerSubring (o.k j)) H N ρ fun i x => (ψ i x).1)) →
      SameImages w H₁ (t false) (t true)

end MainClauses.AnabelianReciprocity.ProP.Bound
