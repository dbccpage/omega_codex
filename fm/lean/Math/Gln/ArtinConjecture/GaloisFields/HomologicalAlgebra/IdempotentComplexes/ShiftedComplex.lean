import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.IdempotentComplexes.Contraction
set_option autoImplicit false
open Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.IdempotentComplexCone
open ArtinGalois.Fam

@[reducible] def rkm (rk : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => rk n

section cone
variable {R : Type} [CommRing R] {rankAtPoint rkZ : ℕ → ℕ}

def dm (d : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) R) :
    ∀ n, Matrix (Fin (rkm rkZ (n + 1))) (Fin (rkm rkZ n)) R
  | 0 => 0
  | n + 1 => d n

def ShiftedEndomorphism (E : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) R) : ∀ n, Matrix (Fin (rkm rkZ n)) (Fin (rkm rkZ n)) R
  | 0 => 1
  | n + 1 => E n

def ShiftedChainMap (G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R) (n : ℕ) : Matrix (Fin (rkm rkZ (n + 1))) (Fin (rankAtPoint n)) R := G n

variable (dY : ∀ i, Matrix (Fin (rankAtPoint (i + 1))) (Fin (rankAtPoint i)) R) (dZ : ∀ i, Matrix (Fin (rkZ (i + 1))) (Fin (rkZ i)) R)
  (G : ∀ i, Matrix (Fin (rkZ i)) (Fin (rankAtPoint i)) R) (E : ∀ i, Matrix (Fin (rkZ i)) (Fin (rkZ i)) R)

def cd (n : ℕ) : Matrix (Fin (rankAtPoint (n + 1)) ⊕ Fin (rkm rkZ (n + 1))) (Fin (rankAtPoint n) ⊕ Fin (rkm rkZ n)) R :=
  Matrix.fromBlocks (dY n) 0 (ShiftedChainMap G n) (-(dm dZ n))

def shiftedBlockMatrix (n : ℕ) : Matrix (Fin (rankAtPoint n) ⊕ Fin (rkm rkZ n)) (Fin (rankAtPoint n) ⊕ Fin (rkm rkZ n)) R :=
  Matrix.fromBlocks 1 0 0 (ShiftedEndomorphism E n)


theorem shiftedDifferential_mul_shiftedDifferential (hdZ : ∀ i, dZ (i + 1) * dZ i = 0) (n : ℕ) : dm dZ (n + 1) * dm dZ n = 0 := by
  cases n with
  | zero => exact Matrix.mul_zero _
  | succ n => exact hdZ n

theorem dm_mul_Em (hE : IsCM dZ dZ E) (n : ℕ) : dm dZ n * ShiftedEndomorphism E n = ShiftedEndomorphism E (n + 1) * dm dZ n := by
  cases n with
  | zero => ext a b; exact (b : Fin 0).elim0
  | succ n => exact hE n

theorem dm_succ_mul_Gm (hG : IsCM dY dZ G) (n : ℕ) : dm dZ (n + 1) * ShiftedChainMap G n = ShiftedChainMap G (n + 1) * dY n := hG n

theorem Em_Gm (hEG : ∀ i, E i * G i = G i) (n : ℕ) : ShiftedEndomorphism E (n + 1) * ShiftedChainMap G n = ShiftedChainMap G n := hEG n

theorem Em_Em (hEE : ∀ i, E i * E i = E i) (n : ℕ) : ShiftedEndomorphism E n * ShiftedEndomorphism E n = ShiftedEndomorphism E n := by
  cases n with
  | zero => exact Matrix.mul_one _
  | succ n => exact hEE n

omit [CommRing R] in
theorem sum_ext {a b : Type} {S : Type} (u v : a ⊕ b → S) (h1 : ∀ i, u (Sum.inl i) = v (Sum.inl i))
    (h2 : ∀ j, u (Sum.inr j) = v (Sum.inr j)) : u = v := by
  funext x
  cases x with
  | inl i => exact h1 i
  | inr j => exact h2 j

end cone
end ArtinGaloisProofs.IdempotentComplexCone
