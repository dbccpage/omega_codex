import Gln.AutomorphicForms.GeneralLinear.EulerProductPoles.ClosedFamilyPoleOrders

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Set Metric
open scoped ComplexConjugate Classical NNReal ENNReal Pointwise

noncomputable section
namespace GeneralLinearForms.Proofs₂.HeightBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.DirichletAnalysis GeneralLinearForms.EulerProductPoles

lemma le_of_pow_le (x y Y : ℝ) (hy : 0 < y) (h : ∀ k : ℕ, x ^ k ≤ Y * y ^ k) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  have hr : 1 < x / y := (one_lt_div hy).2 hlt
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt Y hr
  rw [div_pow, lt_div_iff₀ (pow_pos hy k)] at hk
  linarith [h k]

section
variable {F : Type} [Field F] [NumberField F]

def hgt (v : Pl F) (z : ℂ) : ℝ := Real.log ‖z‖ / Real.log (q v)
def NN (Y : ℝ) (v : Pl F) (a : Multiset ℂ) : ℝ := (a.map fun z => Y ^ hgt v z).sum

lemma localHeight_mul (v : Pl F) (z w : ℂ) (hz : z ≠ 0) (hw : w ≠ 0) : hgt v (z * w) = hgt v z + hgt v w := by
  unfold hgt
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hz) (norm_ne_zero_iff.2 hw), add_div]

lemma hgt_mul_rpow_eq_add (v : Pl F) (hq : 1 < q v) (w : ℂ) (hw : w ≠ 0) (y : ℝ) :
    hgt v (w * ((q v ^ y : ℝ) : ℂ)) = hgt v w + y := by
  have hq0 : 0 < q v := by linarith
  have hr : 0 < q v ^ y := Real.rpow_pos_of_pos hq0 y
  unfold hgt
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
    Real.log_mul (norm_ne_zero_iff.2 hw) hr.ne', Real.log_rpow hq0, add_div, mul_div_assoc,
    div_self (Real.log_pos hq).ne', mul_one]

lemma NN_one (Y : ℝ) (v : Pl F) : NN Y v {1} = 1 := by
  simp [NN, hgt]

lemma NN_tensor_eq_mul (Y : ℝ) (hY : 0 < Y) (v : Pl F) (a b : Multiset ℂ) (ha : ∀ z ∈ a, z ≠ 0) (hb : ∀ w ∈ b, w ≠ 0) :
    NN Y v (SatakeSystemBackground.ten a b) = NN Y v a * NN Y v b := by
  unfold NN SatakeSystemBackground.ten
  rw [Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  congr 1
  apply Multiset.map_congr rfl
  intro z hz
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro w hw
  simp only [Function.comp]
  rw [localHeight_mul v z w (ha z hz) (hb w hw), Real.rpow_add hY]

lemma NN_terms (Y : ℝ) (hY : 0 < Y) (v : Pl F) (hq : 1 < q v) (a b : Multiset ℂ) (mm : Multiset (ℝ × Sys F))
    (ht : SatakeSystemBackground.ten a b = mm.bind fun x => (x.2 v).map (· * ((q v ^ x.1 : ℝ) : ℂ)))
    (hnz : ∀ x ∈ mm, ∀ w ∈ x.2 v, w ≠ 0) :
    NN Y v (SatakeSystemBackground.ten a b) = (mm.map fun x => Y ^ x.1 * NN Y v (x.2 v)).sum := by
  rw [ht]
  unfold NN
  rw [Multiset.map_bind, Multiset.sum_bind]
  congr 1
  apply Multiset.map_congr rfl
  intro x hx
  rw [Multiset.map_map, ← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro w hw
  simp only [Function.comp]
  rw [hgt_mul_rpow_eq_add v hq w (hnz x hx w hw), Real.rpow_add hY, mul_comm]

lemma NN_bounds (Y : ℝ) (hY : 1 ≤ Y) (v : Pl F) (a : Multiset ℂ) (hh : ∀ z ∈ a, |hgt v z| < 1 / 2) :
    (a.card : ℝ) * Y ^ (-(1 / 2) : ℝ) ≤ NN Y v a ∧ NN Y v a ≤ (a.card : ℝ) * Y ^ (1 / 2 : ℝ) := by
  unfold NN
  constructor
  · have := Multiset.card_nsmul_le_sum (s := a.map fun z => Y ^ hgt v z) (a := Y ^ (-(1 / 2) : ℝ)) (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      exact Real.rpow_le_rpow_of_exponent_le hY (by linarith [(abs_lt.1 (hh z hz)).1]))
    simpa [nsmul_eq_mul] using this
  · have := Multiset.sum_le_card_nsmul (a.map fun z => Y ^ hgt v z) (Y ^ (1 / 2 : ℝ)) (by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hx
      exact Real.rpow_le_rpow_of_exponent_le hY (by linarith [(abs_lt.1 (hh z hz)).2]))
    simpa [nsmul_eq_mul] using this

end

end GeneralLinearForms.Proofs₂.HeightBounds
