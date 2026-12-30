import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.AlmostPurity.ExampleStatement

open scoped NNReal
open Polynomial

namespace AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity

noncomputable section

abbrev ratFuncZModTwo : Type := RatFunc (ZMod 2)

abbrev perfectClosureRatFuncZModTwo : Type := PerfectClosure ratFuncZModTwo 2

open Classical in
def wv0 : Valuation ratFuncZModTwo ℝ≥0 :=
  (RatFunc.inftyValuation (ZMod 2)).map (WithZeroMulInt.toNNReal (e := 2) two_ne_zero)
    (WithZeroMulInt.toNNReal_strictMono one_lt_two).monotone

def rootValuationFun (q : ℕ × ratFuncZModTwo) : ℝ≥0 := wv0 q.2 ^ (((2 : ℝ) ^ q.1)⁻¹)

theorem two_pow_mul_inv_two_pow_add (a b : ℕ) :
    ((2 ^ a : ℕ) : ℝ) * ((2 : ℝ) ^ (b + a))⁻¹ = ((2 : ℝ) ^ b)⁻¹ := by
  push_cast
  rw [pow_add]
  field_simp

theorem rootValuationFun_R : ∀ a b : ℕ × ratFuncZModTwo, PerfectClosure.R ratFuncZModTwo 2 a b → rootValuationFun a = rootValuationFun b := by
  rintro - - ⟨n, x⟩
  simp only [rootValuationFun, frobenius_def, map_pow]
  rw [← NNReal.rpow_natCast, ← NNReal.rpow_mul]
  congr 1
  have := two_pow_mul_inv_two_pow_add 1 n
  push_cast at this ⊢
  linarith [this]

def perfectClosureValuationFun (y : perfectClosureRatFuncZModTwo) : ℝ≥0 := PerfectClosure.liftOn y rootValuationFun rootValuationFun_R

theorem perfectClosureValuationFun_mk (q : ℕ × ratFuncZModTwo) : perfectClosureValuationFun (PerfectClosure.mk ratFuncZModTwo 2 q) = rootValuationFun q :=
  PerfectClosure.liftOn_mk _ _ _

theorem rootValuationFun_iter (n m : ℕ) (x : ratFuncZModTwo) :
    wv0 ((frobenius ratFuncZModTwo 2)^[m] x) ^ (((2 : ℝ) ^ (n + m))⁻¹) = rootValuationFun (n, x) := by
  rw [iterate_frobenius, map_pow, ← NNReal.rpow_natCast, ← NNReal.rpow_mul, two_pow_mul_inv_two_pow_add]
  rfl

def perfectClosureValuation : Valuation perfectClosureRatFuncZModTwo ℝ≥0 where
  toFun := perfectClosureValuationFun
  map_zero' := by
    rw [PerfectClosure.zero_def, perfectClosureValuationFun_mk]; simp [rootValuationFun]
  map_one' := by
    rw [PerfectClosure.one_def, perfectClosureValuationFun_mk]; simp [rootValuationFun]
  map_mul' := by
    intro a b
    induction a using PerfectClosure.induction_on with
    | _ x =>
    induction b using PerfectClosure.induction_on with
    | _ y =>
    rw [PerfectClosure.mk_mul_mk, perfectClosureValuationFun_mk, perfectClosureValuationFun_mk, perfectClosureValuationFun_mk]
    show wv0 (_ * _) ^ _ = _
    rw [map_mul, NNReal.mul_rpow, rootValuationFun_iter x.1 y.1 x.2,
      show x.1 + y.1 = y.1 + x.1 from add_comm _ _, rootValuationFun_iter y.1 x.1 y.2]
  map_add_le_max' := by
    intro a b
    induction a using PerfectClosure.induction_on with
    | _ x =>
    induction b using PerfectClosure.induction_on with
    | _ y =>
    rw [PerfectClosure.mk_add_mk, perfectClosureValuationFun_mk, perfectClosureValuationFun_mk, perfectClosureValuationFun_mk]
    simp only [rootValuationFun]
    have hr : (0 : ℝ) ≤ ((2 : ℝ) ^ (x.1 + y.1))⁻¹ := by positivity
    calc wv0 ((frobenius ratFuncZModTwo 2)^[y.1] x.2 + (frobenius ratFuncZModTwo 2)^[x.1] y.2) ^ (((2 : ℝ) ^ (x.1 + y.1))⁻¹)
        ≤ (max (wv0 ((frobenius ratFuncZModTwo 2)^[y.1] x.2)) (wv0 ((frobenius ratFuncZModTwo 2)^[x.1] y.2))) ^
            (((2 : ℝ) ^ (x.1 + y.1))⁻¹) := NNReal.rpow_le_rpow (wv0.map_add _ _) hr
      _ = max (wv0 ((frobenius ratFuncZModTwo 2)^[y.1] x.2) ^ (((2 : ℝ) ^ (x.1 + y.1))⁻¹))
            (wv0 ((frobenius ratFuncZModTwo 2)^[x.1] y.2) ^ (((2 : ℝ) ^ (x.1 + y.1))⁻¹)) :=
          (NNReal.monotone_rpow_of_nonneg hr).map_max
      _ = max (rootValuationFun x) (rootValuationFun y) := by
          rw [rootValuationFun_iter x.1 y.1 x.2, show x.1 + y.1 = y.1 + x.1 from add_comm _ _,
            rootValuationFun_iter y.1 x.1 y.2]

theorem perfectClosureValuation_apply (y : perfectClosureRatFuncZModTwo) : perfectClosureValuation y = perfectClosureValuationFun y := rfl

theorem perfectClosureValuation_of (x : ratFuncZModTwo) : perfectClosureValuation (PerfectClosure.of ratFuncZModTwo 2 x) = wv0 x := by
  rw [perfectClosureValuation_apply, PerfectClosure.of_apply, perfectClosureValuationFun_mk]; simp [rootValuationFun]

end

end AbsoluteGrothendieck.ResiduesAndForms.C.AlmostPurity
