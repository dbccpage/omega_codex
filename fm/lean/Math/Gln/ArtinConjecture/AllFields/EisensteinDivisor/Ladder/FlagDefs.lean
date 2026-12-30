import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
namespace ArtinAllFields.EisensteinLadder
variable {n : ℕ} {R B D M : Type} [CommRing R] [Ring B] [Algebra R B] [AddCommGroup M] [Module R M]

def HasFlag (ρ : D → B) (δ : Fin (n + 1) → D → R) : Prop :=
  ∀ g : Fin (n + 1) → D, (List.ofFn fun i => ρ (g i) - algebraMap R B (δ i (g i))).prod = 0

def side (up : Bool) : Equiv.Perm (Fin (n + 1)) := if up then 1 else Fin.revPerm

variable (R) in
def IsCoeff (ρ : D → B) (b : D → M) : Prop :=
  ∀ z : D →₀ R, (z.sum fun g c => c • ρ g) = 0 → (z.sum fun g c => c • b g) = 0

def IsExt [Mul D] (χ χ' b : D → R) : Prop := ∀ g h, b (g * h) = χ g * b h + b g * χ' h

end ArtinAllFields.EisensteinLadder
