import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.FrobeniusCycleProduct.ValueAtZeroDefs
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.Left
open PadicHodge ArtinAllFieldsProofs.PotentialDiagonalisability
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime]

theorem charpoly_phi {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] {n : ℕ} (M : Matrix (Fin n) (Fin n) (IntegersTensorAinf E))
    (At : Matrix (Fin n) (Fin n) (OE E)) (f : ℕ)
    (h : (ThetaMeasures.Left.cyc (M.map (tensorAinfValueAtZero E)) (tensorAinfFrobenius E) f).charpoly = (At.map (algebraMap (OE E) (IntegersTensorAinf E))).charpoly) :
    (ThetaMeasures.Left.cyc (M.map (phiPi E)) (tensorAinfFrobenius E) f).charpoly = (At.map (algebraMap (OE E) (IntegersTensorAinf E))).charpoly := by
  have hcomp : ∀ x : IntegersTensorAinf E, phiPi E x = tensorAinfFrobenius E (tensorAinfValueAtZero E x) := by
    intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simp [phiPi, tensorAinfFrobenius, tensorAinfValueAtZero]
    | add x y hx hy => simp only [map_add, hx, hy]
  have hmap : M.map (phiPi E) = (M.map (tensorAinfValueAtZero E)).map (tensorAinfFrobenius E) := by
    ext i j
    exact hcomp (M i j)
  have hcyc : ∀ (N : Matrix (Fin n) (Fin n) (IntegersTensorAinf E)) (k : ℕ),
      ThetaMeasures.Left.cyc (N.map (tensorAinfFrobenius E)) (tensorAinfFrobenius E) k = (ThetaMeasures.Left.cyc N (tensorAinfFrobenius E) k).map (tensorAinfFrobenius E) := by
    intro N k
    induction k with
    | zero => simp [ThetaMeasures.Left.cyc]
    | succ k ih => simp only [ThetaMeasures.Left.cyc, ih, Matrix.map_mul]
  have hfix : (tensorAinfFrobenius E).comp (algebraMap (OE E) (IntegersTensorAinf E)) = algebraMap (OE E) (IntegersTensorAinf E) := by
    ext a
    simp [tensorAinfFrobenius, Algebra.TensorProduct.algebraMap_apply]
  rw [hmap, hcyc, Matrix.charpoly_map, h, ← Matrix.charpoly_map, Matrix.map_map, ← RingHom.coe_comp, hfix]
end ThetaMeasures.Left
