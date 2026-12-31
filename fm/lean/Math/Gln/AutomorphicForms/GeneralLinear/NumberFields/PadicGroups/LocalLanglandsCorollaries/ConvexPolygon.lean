import Gln.AutomorphicForms.GeneralLinear.NumberFields.PadicGroups.LocalLanglandsCorollaries.SlopeMoments

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open QuaternionForms (WeilGroup spinChar)
open scoped Classical TensorProduct

noncomputable section
namespace GeneralLinearForms.LocalBijection
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.GodementJacquetLocalFactors
open GeneralLinearForms.RankinSelbergDefinitions (AdeleTopologyProperties)
open GeneralLinearForms.GodementJacquet (Mx TsF muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.Cuspidal (Eff Irred)
open GeneralLinearForms.Deligne (Weil IsArtinMap Constants IsDeligneLanglands)

variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {v : Pl K} {p : Nat.Primes} {t : K →+* PadicAlgCl p} {L : Pairs.Place v} {R : Family} {a : Weil t →ₜ* (kv v)ˣ} {ε : Constants} {par : Map v t} {n m m' : ℕ}
namespace PolygonLc
omit [AdeleTopologyProperties K]
variable {φ : CompletionLanglandsSubgroup t → ℂ} {θ θ' : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)} {x y : ℝ}
def slopeSum (θ : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)) (F : ℝ → ℝ) : ℝ := θ.sum fun x f => F x * (f 1).re
def low (θ : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)) (y : ℝ) : ℝ := slopeSum θ fun x => min (x - y) 0
theorem mom_add_left₂ (F) : slopeSum (θ + θ') F = slopeSum θ F + slopeSum θ' F := Finsupp.sum_add_index' (by simp) (by simp [mul_add])
theorem low_add : low (θ + θ') y = low θ y + low θ' y := mom_add_left₂ _
theorem slopeSum_one (h : Graded φ θ) : slopeSum θ 1 = (φ 1).re := by simp [h.2, slopeSum, Finsupp.sum, BoundedParameterInverseRoots.nu_one]
theorem slopeSum_of_support_subset_singleton (h : ↑θ.support ⊆ ({x} : Set ℝ)) (F) : slopeSum θ F = slopeSum θ 1 * F x := by
  rw [slopeSum, slopeSum, Finsupp.sum_mul]
  exact Finset.sum_congr rfl fun z m => by simp [show z = x from h m, mul_comm]
theorem low_zero (h : ∀ x ∈ θ.support, y ≤ x) : low θ y = 0 := Finset.sum_eq_zero fun x m => by simp [h x m]
theorem integral_min {a b : ℝ} (h : a ≤ x) (h' : x ≤ b) : ∫ y in a..b, min (x - y) 0 = -(b - x) ^ 2 / 2 := by
  have c : Continuous fun y => min (x - y) 0 := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := x) (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),
    intervalIntegral.integral_congr (a := a) (g := fun _ => 0) fun y m => min_eq_right (sub_nonneg.2 (Set.uIcc_of_le h ▸ m).2),
    intervalIntegral.integral_congr (a := x) (g := fun y => x - y) fun y m => min_eq_left (sub_nonpos.2 (Set.uIcc_of_le h' ▸ m).1),
    intervalIntegral.integral_sub (by simp) (by simp)]
  simp
  ring
theorem integral_low {a b : ℝ} (h : ∀ x ∈ θ.support, a ≤ x ∧ x ≤ b) : ∫ y in a..b, low θ y = -(b ^ 2 * slopeSum θ 1 - 2 * b * slopeSum θ id + spread θ) / 2 := by
  simp only [low, slopeSum, spread, Finsupp.sum]
  rw [intervalIntegral.integral_finsetSum fun x _ => Continuous.intervalIntegrable (by fun_prop) _ _, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib, Finset.sum_div]
  refine Finset.sum_congr rfl fun x m => ?_
  rw [intervalIntegral.integral_mul_const, integral_min (h x m).1 (h x m).2, Pi.one_apply, id]
  ring
theorem spread_lt (d : slopeSum θ 1 = slopeSum θ' 1) (e : slopeSum θ id = slopeSum θ' id) (le : ∀ y, low θ' y ≤ low θ y) (lt : low θ' y < low θ y) : spread θ < spread θ' := by
  obtain ⟨a, ha⟩ := (insert y (θ.support ∪ θ'.support)).bddBelow
  obtain ⟨b, hb⟩ := (insert y (θ.support ∪ θ'.support)).bddAbove
  have k x (m : x ∈ insert y (θ.support ∪ θ'.support)) : a ≤ x ∧ x ≤ b + 1 := ⟨ha m, (hb m).trans (by simp)⟩
  have c (θ : ℝ →₀ (CompletionLanglandsSubgroup t → ℂ)) : Continuous (low θ) := continuous_finsetSum _ fun _ _ => by fun_prop
  have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (a := a) (b := b + 1)
    (by linarith [ha (Finset.mem_insert_self _ _), hb (Finset.mem_insert_self _ _)]) (c θ').continuousOn (c θ).continuousOn (fun y _ => le y) ⟨y, k y (Finset.mem_insert_self _ _), lt⟩
  rw [integral_low fun x m => k x (Finset.mem_insert_of_mem (Finset.mem_union_right _ m)), integral_low fun x m => k x (Finset.mem_insert_of_mem (Finset.mem_union_left _ m)), d, e] at this
  linarith
theorem exists_gap (h : ↑θ.support ⊆ Set.Ioi x) : ∃ y > x, ∀ z ∈ θ.support, y ≤ z :=
  have ⟨y, a, b⟩ := (insert (x + 1) θ.support).exists_min_image id (Finset.insert_nonempty _ _)
  ⟨y, (Finset.mem_insert.1 a).elim (fun e => by simp [e]) (h ·), fun z m => b z (Finset.mem_insert_of_mem m)⟩
end PolygonLc
end GeneralLinearForms.LocalBijection
