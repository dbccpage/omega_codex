import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.HolomorphicFunctions.GaussNormMultiplicative

namespace AbsoluteGrothendieck.W71.Fn
open AbsoluteGrothendieck.L0 Filter Topology
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] {r : ℝ}

local notation "D" => PowerSeries.derivative (R := CC)

theorem discGaussNorm_neg (f : PowerSeries CC) : discGaussNorm₂ r (-f) = discGaussNorm₂ r f := by simp [discGaussNorm₂]

def fn_A (μ : CC) (F : PowerSeries CC) (k : ℕ) : PowerSeries CC :=
  (fun x => D x - PowerSeries.C μ * x)^[k] F

theorem fn_A_succ (μ : CC) (F : PowerSeries CC) (k : ℕ) :
    fn_A μ F (k + 1) = D (fn_A μ F k) - PowerSeries.C μ * fn_A μ F k := by
  simp only [fn_A]; rw [Function.iterate_succ_apply']

theorem fn_A_id {μ : CC} {F g : PowerSeries CC} (hg0 : g ≠ 0)
    (hW : g * D F - F * D g = PowerSeries.C μ * (F * g)) (k : ℕ) :
    g * fn_A μ F k = F * (D^[k] g) := by
  induction k with
  | zero => simp [fn_A, mul_comm]
  | succ k ih =>
    rw [fn_A_succ, Function.iterate_succ_apply']
    set A := fn_A μ F k
    set B := D^[k] g
    have e1 := congrArg D ih
    rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul] at e1
    have h0 : g * (g * (D A - PowerSeries.C μ * A) - F * D B) = 0 := by
      linear_combination g * e1 - (PowerSeries.C μ * g + D g) * ih + B * hW
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hg0)

theorem fn_A_exp (μ : CC) (F : PowerSeries CC) (k : ℕ) :
    fn_A μ F k = ∑ m ∈ Finset.range (k + 1),
      PowerSeries.C (((k.choose m : ℕ) : CC) * (-μ) ^ (k - m)) * D^[m] F := by
  let L : Module.End CC (PowerSeries CC) := (PowerSeries.derivative (R := CC)).toLinearMap
  let Y : Module.End CC (PowerSeries CC) := (-μ) • 1
  have hA : ∀ k, fn_A μ F k = ((L + Y) ^ k) F := by
    intro k
    induction k with
    | zero => simp [fn_A]
    | succ k ih =>
      rw [fn_A_succ, pow_succ', Module.End.mul_apply, ← ih]
      simp [L, Y, PowerSeries.smul_eq_C_mul, sub_eq_add_neg]
  have hc : Commute L Y := (Commute.one_right L).smul_right (-μ)
  rw [hA, hc.add_pow, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [Module.End.mul_apply, Y, smul_pow, one_pow, Module.End.natCast_apply, LinearMap.smul_apply,
    Module.End.one_apply, map_smul, map_nsmul, L, Module.End.pow_apply]
  rw [PowerSeries.smul_eq_C_mul, nsmul_eq_mul, map_mul, map_natCast, Derivation.coeFn_coe, mul_assoc]
end
end AbsoluteGrothendieck.W71.Fn
