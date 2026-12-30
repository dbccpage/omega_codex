import Gln.AutomorphicForms.GeneralLinear.PrimePowerSums.Statement

open NumberField IsDedekindDomain RamanujanSelberg Set
open scoped Classical NNReal ENNReal

noncomputable section
namespace GeneralLinearForms.Proofs₂.PrimePowerSumUniformBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.LargePlaceSets GeneralLinearForms.PrimePowerMeans GeneralLinearForms.PrimePowerSums

lemma bound (Q τ a : ℝ) (n j : ℕ) (hQ : 2 ≤ Q) (hτ : 0 < τ) (ha : a ≤ n * τ) (hj : n ≤ j) :
    (Q ^ j) ^ (-τ) ≤ Q ^ (-a) * (2 ^ (n * τ) * (2 ^ (-τ)) ^ j) := by
  have hQ0 : 0 < Q := by linarith
  have hjn : (0 : ℝ) ≤ (j : ℝ) - n := sub_nonneg.2 (by exact_mod_cast hj)
  have e1 : (Q ^ j) ^ (-τ) = Q ^ (-(n * τ)) * Q ^ (-(((j : ℝ) - n) * τ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le, ← Real.rpow_add hQ0]
    congr 1
    ring
  have e2 : (2 : ℝ) ^ (n * τ) * (2 ^ (-τ)) ^ j = 2 ^ (-(((j : ℝ) - n) * τ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [e1, e2]
  refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
  · exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
  · exact Real.rpow_le_rpow_of_nonpos (by norm_num) hQ (by nlinarith [mul_nonneg hjn hτ.le])

lemma summable_log_mul_rpow_neg {ι : Type} (Q : ι → ℝ) (hQ : ∀ v, 2 ≤ Q v) (hs : ∀ s : ℝ, 1 < s → Summable fun v => Q v ^ (-s)) (a : ℝ) (ha : 1 < a) :
    Summable fun v => Real.log (Q v) * Q v ^ (-a) := by
  have hε : 0 < (a - 1) / 2 := by linarith
  refine Summable.of_nonneg_of_le (fun v => ?_) (fun v => ?_) ((hs ((a + 1) / 2) (by linarith)).mul_left (1 / ((a - 1) / 2)))
  · have := hQ v
    exact mul_nonneg (Real.log_nonneg (by linarith)) (by positivity)
  · have h0 : 0 < Q v := by linarith [hQ v]
    have h1 := Real.log_le_rpow_div h0.le hε
    have e : Q v ^ (-((a + 1) / 2)) = Q v ^ ((a - 1) / 2) * Q v ^ (-a) := by
      rw [← Real.rpow_add h0]
      congr 1
      ring
    rw [e]
    calc Real.log (Q v) * Q v ^ (-a) ≤ (Q v ^ ((a - 1) / 2) / ((a - 1) / 2)) * Q v ^ (-a) := by gcongr
      _ = _ := by ring

lemma uni {ι : Type} (Q : ι → ℝ) (hQ : ∀ v, 2 ≤ Q v) (hs : ∀ s : ℝ, 1 < s → Summable fun v => Q v ^ (-s)) (τ a : ℝ) (n : ℕ)
    (hτ : 0 < τ) (ha : 1 < a) (han : a ≤ n * τ) :
    Summable fun p : ι × ℕ+ => if n ≤ (p.2 : ℕ) then Real.log (Q p.1) * (Q p.1 ^ (p.2 : ℕ)) ^ (-τ) else 0 := by
  have hl : ∀ v, 0 ≤ Real.log (Q v) := fun v => Real.log_nonneg (by linarith [hQ v])
  have hp : ∀ v, 0 < Q v := fun v => by linarith [hQ v]
  have hr : (2 : ℝ) ^ (-τ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hg : Summable fun j : ℕ+ => (2 : ℝ) ^ (n * τ) * (2 ^ (-τ)) ^ (j : ℕ) :=
    ((summable_geometric_of_lt_one (by positivity) hr).comp_injective PNat.coe_injective).mul_left _
  have hf0 : ∀ v, 0 ≤ Real.log (Q v) * Q v ^ (-a) := fun v => mul_nonneg (hl v) (by have := hp v; positivity)
  have hprod := (summable_log_mul_rpow_neg Q hQ hs a ha).mul_of_nonneg hg hf0 (fun j => by positivity)
  refine Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_) hprod
  · have := hp p.1
    split_ifs
    · exact mul_nonneg (hl _) (by positivity)
    · exact le_rfl
  · split_ifs with h
    · rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (bound _ τ a n _ (hQ _) hτ han h) (hl _)
    · exact mul_nonneg (hf0 _) (by positivity)

theorem main : NumberFieldPlaces.St_q1 → NumberFieldPlaces.St_q2 → PrimePowerLogSumsConverge := by
  intro h1 h2 F _ _
  refine ⟨fun t ht => ?_, fun σ n hσ hn => ?_⟩
  · refine (uni (fun v : Pl F => q v) (h1 F).1 (h2 F) t t 1 (by linarith) ht (by simp)).congr fun p => ?_
    rw [if_pos (show 1 ≤ (p.2 : ℕ) from p.2.pos)]
    rfl
  · exact uni (fun v : Pl F => q v) (h1 F).1 (h2 F) σ 2 n hσ (by norm_num) hn

end GeneralLinearForms.Proofs₂.PrimePowerSumUniformBound
