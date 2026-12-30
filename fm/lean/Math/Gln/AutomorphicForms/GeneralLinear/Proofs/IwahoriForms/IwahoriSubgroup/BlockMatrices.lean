import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ResidueField

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.IwahoriBlockMatrices
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory

variable {R : Type} [CommRing R] {m : ℕ}

def mk (A : Matrix (Fin m) (Fin m) R) (c r : Fin m → R) (u : R) : Matrix (Fin (m + 1)) (Fin (m + 1)) R :=
  Matrix.of fun i j => Fin.lastCases (motive := fun _ => R) (Fin.lastCases (motive := fun _ => R) u r j)
    (fun a => Fin.lastCases (motive := fun _ => R) (c a) (A a) j) i

variable (A A' : Matrix (Fin m) (Fin m) R) (c c' r r' : Fin m → R) (u u' : R)

@[simp] theorem mk_cc (a b : Fin m) : mk A c r u a.castSucc b.castSucc = A a b := by simp [mk]
@[simp] theorem mk_cl (a : Fin m) : mk A c r u a.castSucc (Fin.last m) = c a := by simp [mk]
@[simp] theorem mk_lc (b : Fin m) : mk A c r u (Fin.last m) b.castSucc = r b := by simp [mk]
@[simp] theorem blockMatrix_last_last : mk A c r u (Fin.last m) (Fin.last m) = u := by simp [mk]

theorem ext2 {X Y : Matrix (Fin (m + 1)) (Fin (m + 1)) R} (h1 : ∀ a b : Fin m, X a.castSucc b.castSucc = Y a.castSucc b.castSucc)
    (h2 : ∀ a : Fin m, X a.castSucc (Fin.last m) = Y a.castSucc (Fin.last m)) (h3 : ∀ b : Fin m, X (Fin.last m) b.castSucc = Y (Fin.last m) b.castSucc)
    (h4 : X (Fin.last m) (Fin.last m) = Y (Fin.last m) (Fin.last m)) : X = Y := by
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j
  · exact h4
  · exact h3 b
  · exact h2 a
  · exact h1 a b

theorem mk_mul : mk A c r u * mk A' c' r' u' =
    mk (A * A' + vecMulVec c r') (A *ᵥ c' + u' • c) (r ᵥ* A' + u • r') (r ⬝ᵥ c' + u * u') := by
  refine ext2 (fun a b => ?_) (fun a => ?_) (fun b => ?_) ?_ <;>
    simp [Matrix.mul_apply, Fin.sum_univ_castSucc, mulVec, vecMul, dotProduct, vecMulVec_apply, mul_comm]

theorem mk_one : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) R) = mk 1 0 0 1 := by
  refine ext2 (fun a b => ?_) (fun a => ?_) (fun b => ?_) ?_
  · simp [Matrix.one_apply]
  · simp [Matrix.one_apply, Fin.ext_iff, (a.2).ne]
  · simp [Matrix.one_apply, Fin.ext_iff, (b.2).ne']
  · simp

theorem eta (X : Matrix (Fin (m + 1)) (Fin (m + 1)) R) : X = mk (Matrix.of fun a b => X a.castSucc b.castSucc) (fun a => X a.castSucc (Fin.last m))
    (fun b => X (Fin.last m) b.castSucc) (X (Fin.last m) (Fin.last m)) :=
  ext2 (fun a b => by rw [mk_cc]; rfl) (fun a => by rw [mk_cl]) (fun b => by rw [mk_lc]) (by rw [blockMatrix_last_last])

theorem col_val (b : Fin m → R) : (RankinSelbergDefinitions.col m b : GL (Fin (m + 1)) R).val = mk 1 b 0 1 := by
  rw [← add_zero (mk 1 b 0 1)]
  refine ext2 (fun a b => ?_) (fun a => ?_) (fun b => ?_) ?_
  · simp [RankinSelbergDefinitions.col, uni, blk, Matrix.one_apply]
  · simp [RankinSelbergDefinitions.col, uni, blk, Matrix.one_apply, Fin.ext_iff, (a.2).ne]
  · simp [RankinSelbergDefinitions.col, uni, blk, Matrix.one_apply, Fin.ext_iff, (b.2).ne']
  · simp [RankinSelbergDefinitions.col, uni, blk]

theorem up_val (hm : MatApi R (m + 1)) (a : GL (Fin m) R) : (up m.le_succ a).val = mk a.val 0 0 1 := by
  have h := (hm.up m m.le_succ a).2.2.2.2
  refine ext2 (fun a b => ?_) (fun a => ?_) (fun b => ?_) ?_
  · rw [h]; simp
  · rw [h]; simp [Fin.ext_iff, (a.2).ne]
  · rw [h]; simp [Fin.ext_iff, (b.2).ne']
  · rw [h]; simp

def low (r : Fin m → R) (u : Rˣ) : GL (Fin (m + 1)) R :=
  ⟨mk 1 0 r u, mk 1 0 (-(u⁻¹ : Rˣ).val • r) (u⁻¹ : Rˣ).val, by
    rw [mk_mul, mk_one]; congr 1 <;> simp [smul_smul], by
    rw [mk_mul, mk_one]; congr 1 <;> simp⟩

end GeneralLinearForms.Proofs₂.IwahoriBlockMatrices
