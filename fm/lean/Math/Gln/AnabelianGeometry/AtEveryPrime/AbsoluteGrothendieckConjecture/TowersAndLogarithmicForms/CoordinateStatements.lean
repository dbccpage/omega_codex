import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.CoordinateStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.TowerDefs

namespace AbsoluteGrothendieck.CrossedProductTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0

noncomputable section
variable {p : ℕ} [Fact p.Prime]

def HasInvariantCoordinateAtEveryPrime {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X} (T : PreAtEveryPrime A) : Prop :=
  ∃ (τ : T.KK) (d : Fin X.n → Option (Qb p)) (O : Fin X.n → Place (Qb p) T.KK) (ν : Fin X.n → X.F) (h : ℤ_[p]ˣ),
    Transcendental (Qb p) τ ∧ (∀ z, z ∈ T.M ⊤ ↔ z ∈ IntermediateField.adjoin (Qb p) {τ}) ∧
    (∀ e : T.E, T.act e τ = τ) ∧
    (∀ (σ : A.G1) (c : Fin X.n) (a : Qb p), d c = some a → (σ : padicAbsGaloisGroup p) a = a) ∧
    Function.Injective d ∧ (∃ c, d c = none) ∧ (∃ c, d c = some 0) ∧
    ∀ c, (∀ g, T.MapsPlaceTo₃ g (O c) (O c) ↔ g ∈ Cyc (X.x c)) ∧ T.Gen ⊤ (O c) (ν c) ∧ IsPadicPower₃ p (X.x c) h (ν c) ∧
      T.Par ⊤ (O c) (unK τ (d c))
variable (p)

def Crd_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    X.g = 0 → 3 ≤ X.n → T.Full → DegFAtEveryPrime T → HasInvariantCoordinateAtEveryPrime T

def Line_Cut_atEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : PreAtEveryPrime A), X.g = 0 → T.Full → HasInvariantCoordinateAtEveryPrime T → IsLine1 p A.ρ1 X.x

theorem towerGenusZero_of_coordinate_of_line_atEveryPrime (h1 : Crd_Cut_atEveryPrime p) (h2 : Line_Cut_atEveryPrime p) : TowerGenusZeroAtEveryPrime p :=
  fun X A T _ hg hn hF hd => h2 X A T hg hF (h1 X A T hg hn hF hd)

end

end AbsoluteGrothendieck.CrossedProductTowers
