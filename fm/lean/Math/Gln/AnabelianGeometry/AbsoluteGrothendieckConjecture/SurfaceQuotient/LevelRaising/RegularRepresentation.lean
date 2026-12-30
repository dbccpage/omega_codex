import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.MvPowerSeries.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Algebra

namespace AbsoluteGrothendieck.SurfaceGroupFreeCover
open MvPowerSeries
noncomputable section
variable {Q : Type} [AddCommGroup Q] [Fintype Q] [DecidableEq Q] (k : Type) [CommRing k]

def groupRingRegularRep : AddMonoidAlgebra k Q →ₐ[k] Matrix Q Q k :=
  AddMonoidAlgebra.lift k _ Q
    { toFun := fun q => Matrix.of fun i j => if i - j = q.toAdd then 1 else 0
      map_one' := by
        ext i j
        simp [Matrix.one_apply, sub_eq_zero]
      map_mul' := fun q q' => by
        ext i j
        rw [Matrix.mul_apply, Finset.sum_eq_single (i - q.toAdd)]
        · simp only [Matrix.of_apply, sub_sub_cancel, if_true, one_mul, toAdd_mul]
          refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
          · rw [sub_right_comm, h]; abel
          · rw [← h]; abel
        · intro l _ hl
          have : i - l ≠ q.toAdd := fun h => hl (by rw [← h]; abel)
          simp [this]
        · simp }

theorem groupRingRegularRep_apply (x : AddMonoidAlgebra k Q) (i j : Q) : groupRingRegularRep k x i j = x.coeff (i - j) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single q r =>
    rw [groupRingRegularRep, AddMonoidAlgebra.lift_single]
    simp [Finsupp.single_apply, eq_comm]

theorem ci_det (p : ℕ) [Fact p.Prime] [IsDomain k] [CharP k p] (hQ : ∀ q : Q, p • q = 0) (c : Q → k)
    (hc : ∑ q, c q ≠ 0) : (Matrix.of fun i j : Q => c (i - j)).det ≠ 0 := by
  let x : AddMonoidAlgebra k Q := ∑ q, AddMonoidAlgebra.single q (c q)
  have e : (Matrix.of fun i j : Q => c (i - j)) = groupRingRegularRep k x := by
    ext i j
    rw [groupRingRegularRep_apply]
    simp [x, Finsupp.single_apply]
  have : CharP (AddMonoidAlgebra k Q) p := charP_of_injective_algebraMap
    (R := k) (fun a b h => by simpa using congrArg (fun y : AddMonoidAlgebra k Q => y.coeff 0) h) p
  have hx : x ^ p = algebraMap k _ ((∑ q, c q) ^ p) := by
    rw [sum_pow_char, sum_pow_char, map_sum]
    exact Finset.sum_congr rfl fun q _ => by rw [AddMonoidAlgebra.single_pow, hQ]; rfl
  intro h0
  have h1 : (groupRingRegularRep k (x ^ p)).det = 0 := by
    rw [map_pow, Matrix.det_pow, ← e, h0, zero_pow (Fact.out : p.Prime).ne_zero]
  rw [hx, AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one, mul_one] at h1
  exact hc (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 (pow_eq_zero_iff Fintype.card_ne_zero |>.1 h1))

variable {σ : Type}
def ci_c (q : Q) (b : MvPowerSeries σ (AddMonoidAlgebra k Q)) : MvPowerSeries σ k := fun I => (coeff I b).coeff q

omit [Fintype Q] [DecidableEq Q] in
theorem ci_c_coeff (q : Q) (b : MvPowerSeries σ (AddMonoidAlgebra k Q)) (I : σ →₀ ℕ) :
    coeff I (ci_c k q b) = (coeff I b).coeff q := rfl

def ci_reg : MvPowerSeries σ (AddMonoidAlgebra k Q) →+* Matrix Q Q (MvPowerSeries σ k) where
  toFun b := Matrix.of fun i j => ci_c k (i - j) b
  map_one' := by
    classical
    ext i j I
    rw [Matrix.of_apply, ci_c_coeff, ← groupRingRegularRep_apply, coeff_one, Matrix.one_apply]
    by_cases h1 : I = 0 <;> by_cases h2 : i = j <;> simp [h1, h2, coeff_one, Matrix.one_apply]
  map_mul' a b := by
    classical
    ext i j I
    rw [Matrix.of_apply, ci_c_coeff, ← groupRingRegularRep_apply, coeff_mul, map_sum, Matrix.sum_apply, Matrix.mul_apply, map_sum]
    simp only [Matrix.of_apply, coeff_mul, ci_c_coeff]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Matrix.mul_apply]
    simp only [groupRingRegularRep_apply]
  map_zero' := by
    ext i j I
    simp [ci_c_coeff]
  map_add' a b := by
    ext i j I
    simp [ci_c_coeff]

def ci_aug : MvPowerSeries σ (AddMonoidAlgebra k Q) →+* MvPowerSeries σ k :=
  MvPowerSeries.map (AddMonoidAlgebra.lift k k Q 1).toRingHom

omit [DecidableEq Q] in
theorem ci_aug_eq (b : MvPowerSeries σ (AddMonoidAlgebra k Q)) : ci_aug k b = ∑ q, ci_c k q b := by
  classical
  ext I
  rw [ci_aug, coeff_map, map_sum]
  simp only [ci_c_coeff]
  generalize coeff I b = x
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, ha, hb]; simp [Finset.sum_add_distrib]
  | single q r => simp [Finsupp.single_apply]

omit [Fintype Q] in
theorem ci_c_T (q q0 : Q) (x : MvPowerSeries σ k) :
    ci_c k q (C (AddMonoidAlgebra.single q0 1) * MvPowerSeries.map AddMonoidAlgebra.singleZeroRingHom x) =
      if q0 = q then x else 0 := by
  ext I
  rw [ci_c_coeff, coeff_C_mul, coeff_map]
  show (AddMonoidAlgebra.single q0 1 * AddMonoidAlgebra.single 0 (coeff I x)).coeff q = _
  rw [AddMonoidAlgebra.single_mul_single]
  split_ifs with h <;> simp [h]

end
end AbsoluteGrothendieck.SurfaceGroupFreeCover
