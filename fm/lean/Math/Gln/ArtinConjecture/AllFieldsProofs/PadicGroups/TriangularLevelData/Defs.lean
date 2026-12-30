import Gln.ArtinConjecture.AllFieldsProofs.HeckeAlgebras.SchwartzLifting.Defs
set_option autoImplicit false
open scoped Pointwise Topology
open NumberField
noncomputable section
namespace ArtinAllFieldsProofs.P3_11

variable {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ}

def GLIwahoriLevelData.IsInCongruenceLevel (p b : ℕ) (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))) (g : ArithmeticGroupCohomology.GLa E N) : Prop :=
  ∀ w : AdelicSymplecticBasics.Pl E, ((p : 𝓞 E) ∈ w.asIdeal → ∀ i j, ∃ y ∈ w.adicCompletionIntegers E,
      (ArithmeticGroupCohomology.localComponentGL w g).val i j = (if i = j then 1 else 0) + (p : AdelicSymplecticBasics.Fv E w) ^ b * y) ∧
    ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g ∈ Kt w)

def GLIwahoriLevelData.IsLowerUnipotentCongruence (p b : ℕ) (g : ArithmeticGroupCohomology.GLa E N) : Prop :=
  ∀ w : AdelicSymplecticBasics.Pl E, ((p : 𝓞 E) ∈ w.asIdeal → (∀ i j : Fin N, i < j → (ArithmeticGroupCohomology.localComponentGL w g).val i j = 0) ∧
      (∀ j, (ArithmeticGroupCohomology.localComponentGL w g).val j j = 1) ∧ ∀ i j, ∃ y ∈ w.adicCompletionIntegers E,
      (ArithmeticGroupCohomology.localComponentGL w g).val i j = (if i = j then 1 else 0) + (p : AdelicSymplecticBasics.Fv E w) ^ b * y) ∧
    ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w g = 1)

def GLIwahoriLevelData.IsDiagPowersAtP (p : ℕ) (t : ArithmeticGroupCohomology.GLa E N) : Prop :=
  ∀ w : AdelicSymplecticBasics.Pl E, ((p : 𝓞 E) ∈ w.asIdeal →
      (ArithmeticGroupCohomology.localComponentGL w t).val = Matrix.diagonal (fun j : Fin N => (p : AdelicSymplecticBasics.Fv E w) ^ ((j : ℕ) + 1))) ∧
    ((p : 𝓞 E) ∉ w.asIdeal → ArithmeticGroupCohomology.localComponentGL w t = 1)

def P2DataH : Prop :=
  ∀ (E : CharactersWithLocalConditions.Fld) [NumberField E] (N : ℕ), 0 < N →
  ∀ (p b : ℕ) [Fact p.Prime], 0 < b → ∀ (Kt : ∀ w : AdelicSymplecticBasics.Pl E, Subgroup (GL (Fin N) (AdelicSymplecticBasics.Fv E w))), ArithmeticGroupCohomology.IsLev Kt →
  ∀ (Np T₁ J Jm : Subgroup (ArithmeticGroupCohomology.GLa E N)) (t : ArithmeticGroupCohomology.GLa E N),
    (∀ g, g ∈ Np ↔ BorelWeilSchwartzMatch.IsUnipotentAboveP p g) → (∀ g, g ∈ T₁ ↔ BorelWeilSchwartzMatch.IsLevelDiagonalTorus p b Kt g) → (∀ g, g ∈ J ↔ GLIwahoriLevelData.IsInCongruenceLevel p b Kt g) →
    (∀ g, g ∈ Jm ↔ GLIwahoriLevelData.IsLowerUnipotentCongruence p b g) → GLIwahoriLevelData.IsDiagPowersAtP p t →
    T₁ ≤ J ∧ Jm ≤ J ∧ SchwartzLifting.IwahoriGroupHypotheses Np J Jm T₁ t

end ArtinAllFieldsProofs.P3_11
