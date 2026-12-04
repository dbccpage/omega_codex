import MUBFullBridge.WitnessStages
import MUBFullBridge.TraceAndMeasurementTransport

/-! The unrounded trace and measurement products are formed over Gaussian
integers. An independent test compares their full squared Frobenius residual
with the proposed table, so the bound applies to all input vectors at once. -/
namespace MUBFullBridge.SingleRoundWitness

open MatrixEvidence CompactCover WitnessMatrixBounds ExteriorPerturbation
open scoped Matrix.Norms.L2Operator BigOperators

variable {I J K : Type*}

noncomputable def atScale (d : Nat) (z : Gauss) : ℂ := point z / d

noncomputable def decoded (d : Nat) (a : Matrix I J Gauss) : Matrix I J ℂ :=
  fun i j => atScale d (a i j)

def times (d : Nat) (a : Matrix I J Gauss) : Matrix I J Gauss :=
  fun i j => Gauss.times d (a i j)

def matmul [Fintype J] (a : Matrix I J Gauss) (b : Matrix J K Gauss) : Matrix I K Gauss :=
  fun i j => ∑ k, Gauss.mul (a i k) (b k j)

def sqCost [Fintype I] [Fintype J] (a : Matrix I J Gauss) : Int :=
  ∑ i, ∑ j, ((a i j).1^2 + (a i j).2^2)

/-- `num/2` is the allowed Frobenius error in units of the last rounding grid.
The residual is measured against each actual signed entry on both sides. -/
def checked [Fintype I] [Fintype J] (d num : Nat) (raw out : Matrix I J Gauss) : Bool :=
  decide (4 * sqCost (raw - times d out) ≤ ((num:Int)*d)^2)

noncomputable section

theorem point_mul (a b : Gauss) : point (Gauss.mul a b) = point a * point b := by
  apply Complex.ext <;> simp [point,Gauss.mul,Complex.mul_re,Complex.mul_im]

theorem point_sub (a b : Gauss) : point (a-b) = point a - point b := by
  apply Complex.ext <;> simp [point]

theorem point_times (d : Nat) (z : Gauss) : point (Gauss.times d z) = (d:ℂ)*point z := by
  apply Complex.ext <;> simp [point,Gauss.times,Complex.mul_re,Complex.mul_im]

theorem point_sum [Fintype I] (x : I → Gauss) : point (∑ i,x i) = ∑ i, point (x i) := by
  have ha : (∑ i, x i).1 = ∑ i,(x i).1 := map_sum (AddMonoidHom.fst ℤ ℤ) x Finset.univ
  have hb : (∑ i, x i).2 = ∑ i,(x i).2 := map_sum (AddMonoidHom.snd ℤ ℤ) x Finset.univ
  apply Complex.ext <;> simp [point,Complex.re_sum,Complex.im_sum,ha,hb]

theorem decoded_mul [Fintype J] (d e : Nat) (a : Matrix I J Gauss) (b : Matrix J K Gauss) :
    decoded (d*e) (matmul a b) = decoded d a * decoded e b := by
  ext i j
  simp only [decoded, atScale, matmul, point_sum, point_mul, Matrix.mul_apply, Nat.cast_mul,
    Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x _
  exact (div_mul_div_comm ..).symm

private theorem residual_decode (s d : Nat) (hd : 0 < d) (a b : Matrix I J Gauss) :
    decoded (s*d) (a-times d b) = decoded (s*d) a - decoded s b := by
  ext i j
  change point (a i j-Gauss.times d (b i j)) / ↑(s*d) = _-_
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  simp only [point_sub, point_times, Nat.cast_mul, decoded, atScale]
  field_simp

theorem checked_energy [Fintype I] [Fintype J] {s d num : Nat} (hs : 0 < s) (hd : 0 < d)
    {a b : Matrix I J Gauss} (h : checked d num a b = true) :
    (∑ i, ∑ j, ‖(decoded (s*d) a - decoded s b) i j‖^2) ≤ ((num:ℝ)/(2*s))^2 := by
  let r := a-times d b
  rw [← residual_decode _ _ hd]
  have hentry (i : I) (j : J) : ‖decoded (s*d) r i j‖^2 =
      (((r i j).1:ℝ)^2 + ((r i j).2:ℝ)^2) / ((s:ℝ)*d)^2 := by
    rw [decoded,atScale,norm_div,div_pow,Complex.norm_natCast,Complex.sq_norm,Complex.normSq_apply]
    simp only [Nat.cast_mul,point]; ring
  change (∑ i, ∑ j, ‖decoded (s*d) r i j‖^2) ≤ _
  simp_rw [hentry]
  simp only [← Finset.sum_div]
  have he : 4*sqCost r ≤ ((num:Int)*d)^2 := of_decide_eq_true h
  have hcast : (4:ℝ)*(sqCost r:ℝ) ≤ ((num:ℝ)*d)^2 := by exact_mod_cast he
  simp only [sqCost, Int.cast_sum, Int.cast_add, Int.cast_pow] at hcast
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right hcast (sq_nonneg (s:ℝ))]

theorem checked_operator [Fintype I] [Fintype J] [DecidableEq J]
    {s d num : Nat} (hs : 0 < s) (hd : 0 < d) {a b : Matrix I J Gauss}
    (h : checked d num a b = true) :
    ‖decoded (s*d) a - decoded s b‖ ≤ (num:ℝ)/(2*s) :=
  op_le_of_energy _ (by positivity) (checked_energy hs hd h)

end

def pairIndex (p : Pair 8) : Nat := wedgeIndex p.val.1.val p.val.2.val

def gridW (w : Dense) : Matrix (Fin 12) (Fin 8) Gauss := fun i j => w.get i.val j.val
def gridV (v : Dense) : Matrix (Pair 8) (Fin 12) Gauss := fun i j => v.get (pairIndex i) j.val
def gridH (h : Dense) : Matrix (Fin 20) (Pair 8) Gauss := fun i j => h.get i.val (pairIndex j)
def gridT (t : Dense) : Matrix (Fin 1) (Fin 12) Gauss := fun _ j => t.get 0 j.val

def minor (a b c d : Gauss) : Gauss := Gauss.sub (Gauss.mul a d) (Gauss.mul b c)

def wedgeW (w : Dense) : Matrix (Pair 12) (Pair 8) Gauss := fun p q =>
  minor (gridW w p.val.1 q.val.1) (gridW w p.val.1 q.val.2)
    (gridW w p.val.2 q.val.1) (gridW w p.val.2 q.val.2)

def traceMask : Matrix (Fin 1) (Pair 12) Gauss := fun _ p =>
  if p.val.1.val < 6 ∧ p.val.2.val = p.val.1.val+6 then (1,0) else (0,0)

def traceRaw (w v : Dense) : Matrix (Fin 1) (Fin 12) Gauss :=
  matmul (matmul traceMask (wedgeW w)) (gridV v)

/-- Exact residual of the unrounded physical trace contraction, against all
twelve deposited trace entries from the cell. -/
def traceRoundCheck (p : Payload) : Bool := checked (scale^2) 5 (traceRaw p.w p.v) (gridT p.t)

noncomputable section

theorem decoded_wedge (w : Dense) : decoded (scale^2) (wedgeW w) =
    exteriorMatrix (decoded scale (gridW w)) := by
  ext p q
  let a := gridW w p.val.1 q.val.1
  let b := gridW w p.val.1 q.val.2
  let c := gridW w p.val.2 q.val.1
  let d := gridW w p.val.2 q.val.2
  change point (Gauss.sub (Gauss.mul a d) (Gauss.mul b c))/↑(scale^2) =
    (point a/scale)*(point d/scale) - (point b/scale)*(point c/scale)
  change point (Gauss.mul a d - Gauss.mul b c) / _ = _
  rw [point_sub,point_mul,point_mul,Nat.cast_pow]
  ring

theorem decoded_traceMask : decoded 1 traceMask = traceMatrix := by
  ext i p
  by_cases h : p.val.1.val < 6 ∧ p.val.2.val = p.val.1.val + 6 <;>
    simp [decoded,atScale,traceMask,traceMatrix,h,point,Complex.ext_iff]

theorem traceRoundCheck_sound (p : Payload) (h : traceRoundCheck p = true) :
    ‖traceMatrix * (exteriorMatrix (decoded scale (gridW p.w)) * decoded scale (gridV p.v)) -
      decoded scale (gridT p.t)‖ ≤ 5/(2*100000000000000) := by
  have hR := checked_operator (s := scale) (by decide) (d := scale^2) (by decide)
    (a := traceRaw p.w p.v) (b := gridT p.t) h
  have hprod : decoded (scale*scale^2) (traceRaw p.w p.v) =
      traceMatrix * (exteriorMatrix (decoded scale (gridW p.w)) * decoded scale (gridV p.v)) := by
    unfold traceRaw
    rw [show scale*scale^2 = (1*scale^2)*scale by ring, decoded_mul, decoded_mul,
      decoded_traceMask, decoded_wedge, Matrix.mul_assoc]
  rw [hprod] at hR
  exact hR

end
end MUBFullBridge.SingleRoundWitness
