import Mathlib
namespace ArtinAllFields.EF.Sh.Meta
open Matrix
variable {N : ℕ} {R R' : Type} [CommRing R] [CommRing R'] (t : Fin N → Rˣ)

def dg : (Fin N → Rˣ) →* GL (Fin N) R := (Units.map (diagonalRingHom _ _).toMonoidHom).comp MulEquiv.piUnits.symm.toMonoidHom

@[simp] theorem val_diagonalGL : (dg t).val = diagonal fun i => (t i).val := rfl
theorem det_diagonalGL₄ : (dg t).det = ∏ i, t i := by ext; simp
theorem map_diagonalGL₅ (f : R →+* R') : (dg t).map f = dg fun i => Units.map f (t i) := by
  ext i j; simp [diagonal_apply, apply_ite f]

end ArtinAllFields.EF.Sh.Meta
