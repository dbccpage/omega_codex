import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.ResidualConjugacy

theorem reindex (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] :
    ∃ (Pe : Matrix (Fin p) (ZMod p) R) (Pt : Matrix (ZMod p) (Fin p) R), Pe * Pt = 1 ∧ Pt * Pe = 1 ∧
      ∀ S : Matrix (ZMod p) (ZMod p) R, Matrix.of (fun a b : Fin p => S (a : ℕ) (b : ℕ)) = Pe * S * Pt := by
  classical
  have inj : ∀ a b : Fin p, (((a : ℕ) : ZMod p) = ((b : ℕ) : ZMod p)) ↔ a = b := fun a b => by
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.2, Nat.mod_eq_of_lt b.2, Fin.val_inj]
  have h1 : (Matrix.of fun (a : Fin p) (z : ZMod p) => if ((a : ℕ) : ZMod p) = z then (1 : R) else 0) *
      (Matrix.of fun (z : ZMod p) (b : Fin p) => if z = ((b : ℕ) : ZMod p) then (1 : R) else 0) = 1 := by
    ext a b
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true, inj]
  refine ⟨_, _, h1, (Matrix.mul_eq_one_comm_of_equiv (ZMod.finEquiv p).toEquiv).1 h1, fun S => ?_⟩
  ext a b
  simp [Matrix.mul_apply]

theorem mat_conj {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] {R : Type} [CommRing R]
    (Pe : Matrix n m R) (Pt : Matrix m n R) (h2 : Pt * Pe = 1)
    (P : Matrix n m R) (Q : Matrix m n R)
    (P' P'i : Matrix n n R) (h4 : P'i * P' = 1)
    (X Xi : Matrix n n R) (S : Matrix m m R) (xr : Matrix n n R)
    (hx : xr = P' * (Pe * S * Pt) * P'i) :
    X * (P * S * Q) * Xi = (X * (P * Pt * P'i)) * xr * ((P' * Pe * Q) * Xi) := by
  rw [hx]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc P'i P' (Pe * (S * (Pt * (P'i * (P' * (Pe * (Q * Xi))))))), h4, Matrix.one_mul,
    ← Matrix.mul_assoc P'i P' (Pe * (Q * Xi)), h4, Matrix.one_mul,
    ← Matrix.mul_assoc Pt Pe (S * (Pt * (Pe * (Q * Xi)))), h2, Matrix.one_mul,
    ← Matrix.mul_assoc Pt Pe (Q * Xi), h2, Matrix.one_mul]

end ArtinGaloisProofs.ResidualConjugacy
