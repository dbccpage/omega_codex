import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ThetaSetProper.ThetaNonzero
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesMatrices.ExtendToInvertible
import Gln.AnabelianGeometry.Foundations.Algebra.PowerSeriesMatrices.Nakayama

namespace PadicSections
namespace G

theorem det_eq_det_mul_det_inv_block {R ι κ : Type*} [CommRing R] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (Mf Y : Matrix (ι ⊕ κ) (ι ⊕ κ) R) (hU : IsUnit Mf.det)
    (hcol : ∀ b r, Y b (Sum.inl r) = Mf b (Sum.inl r))
    (hone : ∀ b j, Y b (Sum.inr j) = (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) R) b (Sum.inr j)) :
    Y.det = Mf.det * (Matrix.of fun i j => Mf⁻¹ (Sum.inr i) (Sum.inr j) : Matrix κ κ R).det := by
  have hYZ : Y = Mf * (Mf⁻¹ * Y) := (Matrix.mul_nonsing_inv_cancel_left (A := Mf) Y hU).symm
  have h1 : ∀ a r, (Mf⁻¹ * Y) a (Sum.inl r) = (1 : Matrix (ι ⊕ κ) (ι ⊕ κ) R) a (Sum.inl r) := by
    intro a r
    rw [Matrix.mul_apply]
    simp_rw [hcol]
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ hU]
  have h2 : ∀ a j, (Mf⁻¹ * Y) a (Sum.inr j) = Mf⁻¹ a (Sum.inr j) := by
    intro a j
    rw [Matrix.mul_apply]
    simp_rw [hone]
    rw [← Matrix.mul_apply, Matrix.mul_one]
  have hZ : Mf⁻¹ * Y = Matrix.fromBlocks 1 (Matrix.of fun i j => Mf⁻¹ (Sum.inl i) (Sum.inr j)) 0
      (Matrix.of fun i j => Mf⁻¹ (Sum.inr i) (Sum.inr j)) := by
    ext a b
    rcases a with a | a <;> rcases b with b | b <;> simp [h1, h2, Matrix.one_apply]
  rw [hYZ, Matrix.det_mul, hZ, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

end G
end PadicSections
