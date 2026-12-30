import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CrystallineBound.RestrictionOfScalars
set_option autoImplicit false
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing ArtinGalois.Loc ArtinGalois.Lift ArtinGalois.Newton ArtinGalois.Data ArtinGalois.B8 ArtinGalois.BImp ArtinGalois.BNodes
noncomputable section
namespace ArtinGaloisProofs.CrystallineCocycleBound

section reg
variable {R S : Type} [CommRing R] [Ring S] [Algebra R S] {m : ℕ} (n : ℕ)

def flat : Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) R) →+* Matrix (Fin (n * m)) (Fin (n * m)) R :=
  (Matrix.reindexAlgEquiv R R finProdFinEquiv).toRingEquiv.toRingHom.comp
    (Matrix.compRingEquiv (Fin n) (Fin m) R).toRingHom

theorem flat_apply (X : Matrix (Fin n) (Fin n) (Matrix (Fin m) (Fin m) R)) (i j : Fin n) (a c : Fin m) :
    flat n X (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) = X i j a c := by
  simp [flat, Matrix.compRingEquiv_apply, Matrix.comp_apply]

def regularRepBlock (b : Module.Basis (Fin m) R S) : Matrix (Fin n) (Fin n) S →+* Matrix (Fin (n * m)) (Fin (n * m)) R :=
  (flat n).comp (Algebra.leftMulMatrix b).toRingHom.mapMatrix

theorem regularRepBlock_apply (b : Module.Basis (Fin m) R S) (X : Matrix (Fin n) (Fin n) S) (i j : Fin n) (a c : Fin m) :
    regularRepBlock n b X (finProdFinEquiv (i, a)) (finProdFinEquiv (j, c)) = Algebra.leftMulMatrix b (X i j) a c := by
  simp [regularRepBlock, flat_apply]

def constBlockDiagonal (C : Matrix (Fin m) (Fin m) R) : Matrix (Fin (n * m)) (Fin (n * m)) R :=
  flat n (Matrix.diagonal fun _ => C)

theorem constBlockDiagonal_mul (C C' : Matrix (Fin m) (Fin m) R) : constBlockDiagonal n C * constBlockDiagonal n C' = constBlockDiagonal n (C * C') := by
  rw [constBlockDiagonal, constBlockDiagonal, constBlockDiagonal, ← map_mul, Matrix.diagonal_mul_diagonal]

theorem constBlockDiagonal_one : constBlockDiagonal n (1 : Matrix (Fin m) (Fin m) R) = 1 := by
  rw [constBlockDiagonal, ← map_one (flat (R := R) (m := m) n)]
  congr 1

theorem regularRepBlock_basis_change (b b' : Module.Basis (Fin m) R S) (X : Matrix (Fin n) (Fin n) S) :
    regularRepBlock n b' X = constBlockDiagonal n (b'.toMatrix b) * regularRepBlock n b X * constBlockDiagonal n (b.toMatrix b') := by
  rw [constBlockDiagonal, constBlockDiagonal, regularRepBlock, regularRepBlock, RingHom.comp_apply, RingHom.comp_apply, ← map_mul, ← map_mul]
  congr 1
  ext i j : 1
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    Algebra.leftMulMatrix_apply]
  exact (basis_toMatrix_mul_linearMap_toMatrix_mul_basis_toMatrix b' b b' b _).symm
end reg

section dual
variable (A : Type) [CommRing A]
def dE : DualNumber A ≃ₗ[A] (Fin 2 → A) where
  toFun x := ![x.snd, x.fst]
  invFun v := (v 1, v 0)
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp
  left_inv x := rfl
  right_inv v := by ext i; fin_cases i <;> rfl

theorem dualNumberCoords_apply (x : DualNumber A) : dE A x = ![x.snd, x.fst] := rfl
theorem dE_symm_apply_eq_swap (v : Fin 2 → A) : (dE A).symm v = (v 1, v 0) := rfl

def dB : Module.Basis (Fin 2) A (DualNumber A) := Module.Basis.ofEquivFun (dE A)

theorem dB_repr_eq_snd_fst (x : DualNumber A) (a : Fin 2) : (dB A).repr x a = ![x.snd, x.fst] a := by
  rw [dB, Module.Basis.ofEquivFun_repr_apply, dualNumberCoords_apply]
theorem dualNumberBasis_zero : dB A 0 = DualNumber.eps := by
  rw [dB, Module.Basis.coe_ofEquivFun]
  show (dE A).symm (Pi.single 0 1) = _
  rw [dE_symm_apply_eq_swap]
  ext <;> simp
theorem dualNumberBasis_one : dB A 1 = 1 := by
  rw [dB, Module.Basis.coe_ofEquivFun]
  show (dE A).symm (Pi.single 1 1) = _
  rw [dE_symm_apply_eq_swap]
  ext <;> simp

theorem leftMulMatrix_dB (x : DualNumber A) (a c : Fin 2) :
    Algebra.leftMulMatrix (dB A) x a c = !![x.fst, x.snd; 0, x.fst] a c := by
  rw [Algebra.leftMulMatrix_eq_repr_mul, dB_repr_eq_snd_fst]
  fin_cases a <;> fin_cases c <;> simp [dualNumberBasis_zero, dualNumberBasis_one]
end dual

end ArtinGaloisProofs.CrystallineCocycleBound
