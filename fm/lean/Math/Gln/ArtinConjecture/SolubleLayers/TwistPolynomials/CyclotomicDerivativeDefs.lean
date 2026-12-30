import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Setting
namespace ArtinSoluble.G.Ctx
variable {p : ℕ} [Fact p.Prime] {D : R.Setting p} (C : Ctx D) (L L' : LimitField p) {ι : Type}

noncomputable def tilt (χ : C.UnitValuedFunctions) (e : Bool) (q z : Place p) : C.O := br (C.A L χ ![q, z, D.c • z] e) 0 1 - br (C.A L χ ![q, z, D.c • z] e) 0 2

def Sees (Z : Set (Place p)) (q : Place p) : Prop :=
  ∀ e, ∃ z ∈ Z, ∃ χ, D.Good z ∧ C.Passes L χ ![q, z, D.c • z] ∧ C.Anti L χ ∧ C.tilt L (χ * C.cyc) e q z - C.tilt L χ e q z ∣ C.ζ - 1

def Steep (q : Place p) : Prop :=
  ∀ e, ∃ χ, C.IsTwist L χ ∧ C.Anti L χ ∧ C.Reg L χ ∧ C.Reg L' χ ∧ C.coef L' (χ * C.cyc) e {q} ∣ C.ζ - 1

structure SeesAll (Z : Set (Place p)) (w : ι → Place p) : Prop where
  cSet : IsCStablePrimeSet D L Z
  nonempty : Z.Nonempty
  line : ∀ z ∈ Z, Line D z ∧ D.Good z ∧ z.I ≤ L
  sees : ∀ i, Inert D L (w i) → C.Sees L Z (w i)

structure Suitable (Z : Set (Place p)) (w : ι → Place p) (k : ℕ) (ψ : C.UnitValuedFunctions) : Prop where
  twist : C.IsTwist L ψ
  real : C.IsReal L ψ
  pos : 0 < k
  pow : ψ ^ p ^ k = 1
  triv : ∀ i, ∀ g ∈ (w i).D, g ∈ L → ψ g = 1
  hub : ∀ z ∈ Z, C.Unr L ψ z ∧ orderOf (ψ (C.mark L z).φ) = p ^ k

end ArtinSoluble.G.Ctx
