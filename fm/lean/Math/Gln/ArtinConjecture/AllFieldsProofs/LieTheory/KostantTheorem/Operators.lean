import Gln.ArtinConjecture.AllFieldsProofs.LieTheory.KostantTheorem.SingleBlockDefs
set_option autoImplicit false
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
namespace KosA

variable {V : Type} [AddCommGroup V] [Module ℂ V]

def pw {d : ℕ} (A : Module.End ℂ V) (φ : Finset (Fin d) → V) : Finset (Fin d) → V := fun S => A (φ S)

def hK {a b : ℕ} (E : Fin (a + b) → Fin (a + b) → Module.End ℂ V) (φ : Finset (Fin (a * b)) → V) :
    Finset (Fin (a * b)) → V :=
  ∑ x : Fin a, ∑ y : Fin b, iota (ix x y) (pw (E (Fin.natAdd a y) (Fin.castAdd b x)) φ)

def cas {n : ℕ} (E : Fin n → Fin n → Module.End ℂ V) : Module.End ℂ V := ∑ k, ∑ l, E k l * E l k

def cval {n : ℕ} (lam : Fin n → ℤ) : ℤ :=
  ∑ k, lam k ^ 2 + ∑ k, ∑ l, if k < l then lam k - lam l else 0

def leviCasimir {a b : ℕ} (E : Fin (a + b) → Fin (a + b) → Module.End ℂ V) (φ : Finset (Fin (a * b)) → V) :
    Finset (Fin (a * b)) → V :=
  (∑ x : Fin a, ∑ x' : Fin a, FirstLeviOperator E x x' (FirstLeviOperator E x' x φ)) + (∑ y : Fin b, ∑ y' : Fin b, SecondLeviOperator E y y' (SecondLeviOperator E y' y φ)) +
    ∑ x : Fin a, ∑ y : Fin b, (FirstLeviOperator E x x φ - SecondLeviOperator E y y φ)

def homotopyAnticommutator {a b : ℕ} (E : Fin (a + b) → Fin (a + b) → Module.End ℂ V) (φ : Finset (Fin (a * b)) → V) :
    Finset (Fin (a * b)) → V :=
  (∑ x : Fin a, ∑ y : Fin b,
      pw (E (Fin.natAdd a y) (Fin.castAdd b x) * E (Fin.castAdd b x) (Fin.natAdd a y)) φ) +
    ∑ x : Fin a, ∑ y : Fin b, ∑ x' : Fin a, ∑ y' : Fin b,
      eps (ix x y) (iota (ix x' y')
        (pw (E (Fin.castAdd b x) (Fin.natAdd a y) * E (Fin.natAdd a y') (Fin.castAdd b x') -
          E (Fin.natAdd a y') (Fin.castAdd b x') * E (Fin.castAdd b x) (Fin.natAdd a y)) φ))

end KosA
end ArtinAllFieldsProofs.P3_11
