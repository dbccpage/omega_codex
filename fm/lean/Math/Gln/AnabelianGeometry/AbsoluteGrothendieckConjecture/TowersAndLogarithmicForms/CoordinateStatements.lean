import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersAndLogarithmicForms.LogarithmicFormStatements

namespace AbsoluteGrothendieck.CrossedProductTowers
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.L0
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def unK {KK : Type} [Field KK] [Algebra (Qb p) KK] (τ : KK) : Option (Qb p) → KK
  | some a => τ - algebraMap (Qb p) KK a
  | none => τ⁻¹
def HasInvariantCoordinate {X : Ctx p} {A : Arith X} (T : Pre A) : Prop :=
  ∃ (τ : T.KK) (d : Fin X.n → Option (Qb p)) (O : Fin X.n → Place (Qb p) T.KK) (ν : Fin X.n → X.F) (h : ℤ_[p]ˣ),
    Transcendental (Qb p) τ ∧ (∀ z, z ∈ T.M ⊤ ↔ z ∈ IntermediateField.adjoin (Qb p) {τ}) ∧
    (∀ e : T.E, T.act e τ = τ) ∧
    (∀ (σ : A.G1) (c : Fin X.n) (a : Qb p), d c = some a → (σ : padicAbsGaloisGroup p) a = a) ∧
    Function.Injective d ∧ (∃ c, d c = none) ∧ (∃ c, d c = some 0) ∧
    ∀ c, (∀ g, T.MapsPlaceTo₃ g (O c) (O c) ↔ g ∈ Cyc (X.x c)) ∧ T.Gen ⊤ (O c) (ν c) ∧ IsPadicPower₃ p (X.x c) h (ν c) ∧
      T.Par ⊤ (O c) (unK τ (d c))
variable (p)
def Crd_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A) [FiniteDimensional (RatFunc (Qb p)) (T.M ⊤)],
    X.g = 0 → 3 ≤ X.n → T.Full → DegF T → HasInvariantCoordinate T
def Line_Cut : Prop := ∀ (X : Ctx p) (A : Arith X) (T : Pre A), X.g = 0 → T.Full → HasInvariantCoordinate T → IsLine1 p A.ρ1 X.x

theorem towerGenusZero_of_coordinate_of_line (h1 : Crd_Cut p) (h2 : Line_Cut p) : TowerGenusZero p :=
  fun X A T _ hg hn hF hd => h2 X A T hg hF (h1 X A T hg hn hF hd)

end
end AbsoluteGrothendieck.CrossedProductTowers
