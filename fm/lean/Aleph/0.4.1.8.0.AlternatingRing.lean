/-!
# Square cycle, ±1 signs, and the rational ring prefactor

Source: PO-000 §6.6.1. The square has vertices `Fin 4` and edges between
consecutive residues. It is bipartite, so it has no 3-cycle. The face is a
4-cycle. Signs are `±1`. Flipping one sign negates the cycle product.

The rational prefactor `(-1)^{ℓ/2} 2^{1-ℓ}` equals `1/8` at `ℓ = 4` and
`-1/32` at `ℓ = 6`. Those are the rational coefficients in the alternating-ring
formula. The factor `sin(4θ)^ℓ` is not a function in this Init target.

AuthorityEffect: None.

Terms: the square adjacency, the sign list, and the even length `ℓ` are supplied.
-/

namespace Aleph.AlternatingRing

def adj (i j : Fin 4) : Bool :=
  decide ((j.val + 4 - i.val) % 4 = 1) || decide ((i.val + 4 - j.val) % 4 = 1)

def parity (i : Fin 4) : Bool :=
  decide (i.val % 2 = 1)

theorem adj_flips : ∀ i j : Fin 4, adj i j = true → parity i ≠ parity j
  | ⟨0, _⟩, ⟨0, _⟩, h => by simp [adj] at h
  | ⟨0, _⟩, ⟨1, _⟩, _ => by simp [parity]
  | ⟨0, _⟩, ⟨2, _⟩, h => by simp [adj] at h
  | ⟨0, _⟩, ⟨3, _⟩, _ => by simp [parity]
  | ⟨1, _⟩, ⟨0, _⟩, _ => by simp [parity]
  | ⟨1, _⟩, ⟨1, _⟩, h => by simp [adj] at h
  | ⟨1, _⟩, ⟨2, _⟩, _ => by simp [parity]
  | ⟨1, _⟩, ⟨3, _⟩, h => by simp [adj] at h
  | ⟨2, _⟩, ⟨0, _⟩, h => by simp [adj] at h
  | ⟨2, _⟩, ⟨1, _⟩, _ => by simp [parity]
  | ⟨2, _⟩, ⟨2, _⟩, h => by simp [adj] at h
  | ⟨2, _⟩, ⟨3, _⟩, _ => by simp [parity]
  | ⟨3, _⟩, ⟨0, _⟩, _ => by simp [parity]
  | ⟨3, _⟩, ⟨1, _⟩, h => by simp [adj] at h
  | ⟨3, _⟩, ⟨2, _⟩, _ => by simp [parity]
  | ⟨3, _⟩, ⟨3, _⟩, h => by simp [adj] at h

theorem no_3_cycle (a b c : Fin 4) (hab : adj a b = true) (hbc : adj b c = true)
    (hca : adj c a = true) : False := by
  have h1 := adj_flips a b hab
  have h2 := adj_flips b c hbc
  have h3 := adj_flips c a hca
  cases hpa : parity a <;> cases hpb : parity b <;> cases hpc : parity c <;>
    simp [hpa, hpb, hpc] at h1 h2 h3

def pm : Bool → Int
  | false => 1
  | true => -1

def prodSigns : List Bool → Int
  | [] => 1
  | b :: bs => pm b * prodSigns bs

theorem pm_square (b : Bool) : pm b * pm b = 1 := by
  cases b <;> rfl

theorem flip_head_negates (b : Bool) (bs : List Bool) :
    prodSigns (b :: bs) = - prodSigns ((!b) :: bs) := by
  cases b <;> simp [prodSigns, pm, Bool.not]

theorem positive_face : prodSigns [false, false, false, false] = 1 := by
  decide

theorem one_negative_face : prodSigns [true, false, false, false] = -1 := by
  decide

def prefactorNum (ell : Nat) : Int :=
  if ell / 2 % 2 = 0 then 1 else -1

def prefactorDen (ell : Nat) : Nat :=
  2 ^ (ell - 1)

theorem square_prefactor : prefactorNum 4 = 1 ∧ prefactorDen 4 = 8 := by
  decide

theorem hexagon_prefactor : prefactorNum 6 = -1 ∧ prefactorDen 6 = 32 := by
  decide

theorem square_prefactor_rat :
    ((prefactorNum 4 : Rat) / (prefactorDen 4 : Rat)) = ((1 : Int) : Rat) / ((8 : Nat) : Rat) := by
  rw [square_prefactor.1, square_prefactor.2]

theorem hexagon_prefactor_rat :
    ((prefactorNum 6 : Rat) / (prefactorDen 6 : Rat)) = (((-1 : Int) : Rat) / ((32 : Nat) : Rat)) := by
  rw [hexagon_prefactor.1, hexagon_prefactor.2]

#print axioms no_3_cycle
#print axioms flip_head_negates
#print axioms square_prefactor_rat
#print axioms hexagon_prefactor_rat

end Aleph.AlternatingRing
