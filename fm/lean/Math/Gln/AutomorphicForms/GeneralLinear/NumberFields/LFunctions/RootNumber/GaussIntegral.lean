import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RootNumber.Steps

open Filter Complex Matrix MeasureTheory Metric
open scoped Classical

noncomputable section
namespace GeneralLinearForms.EpsilonFactors₂.GodementJacquetTwist
open GeneralLinearForms.GodementJacquet
variable {K : Type} [NormedField K] [IsUltrametricDist K] [ProperSpace K] [MeasurableSpace K] [BorelSpace K] {n : ℕ}

def GaussIntegrand₂ (ψ χ : K → ℂ) (r : ℝ) (x : Mx n K) : ℂ := if ∀ a b, ‖x a b - (1 : Matrix (Fin n) (Fin n) K) a b‖ ≤ r then ψ (∑ a, x a a) * χ (of x).det else 0
def G1 (ψ χ : K → ℂ) (r : ℝ) (u : K) : ℂ := if ‖u - 1‖ ≤ r then ψ u * χ u else 0

def blk (n : ℕ) : Mx (n + 1) K ≃+ ((K × (Fin n → K)) × (Fin n → K)) × Mx n K where
  toFun x := (((x 0 0, fun i => x i.succ 0), fun j => x 0 j.succ), fun i j => x i.succ j.succ)
  invFun p := Fin.cons (Fin.cons p.1.1.1 p.1.2) fun i => Fin.cons (p.1.1.2 i) (p.2 i)
  left_inv x := by funext a b; cases a using Fin.cases <;> cases b using Fin.cases <;> rfl
  right_inv p := rfl
  map_add' _ _ := rfl

theorem blk_s (p) : (blk (K := K) n).symm p = Fin.cons (Fin.cons p.1.1.1 p.1.2) fun i => Fin.cons (p.1.1.2 i) (p.2 i) := rfl

theorem blk_cont : Continuous (blk (K := K) n) ∧ Continuous (blk (K := K) n).symm := by
  refine ⟨(by fun_prop : Continuous fun x : Mx (n + 1) K => (((x 0 0, fun i : Fin n => x i.succ 0), fun j : Fin n => x 0 j.succ), fun i j : Fin n => x i.succ j.succ)), continuous_pi fun a => continuous_pi fun b => ?_⟩
  cases a using Fin.cases <;> cases b using Fin.cases <;> simp only [blk_s, Fin.cons_zero, Fin.cons_succ] <;> fun_prop

instance (μ : Measure K) [μ.IsAddHaarMeasure] : (muM μ n n).IsAddHaarMeasure := by
  have : (Measure.pi fun _ : Fin n => μ).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  exact Measure.pi.isAddHaarMeasure _

theorem ult {x w : K} {r : ℝ} (hw : ‖w‖ ≤ r) : ‖x + w‖ ≤ r ↔ ‖x‖ ≤ r :=
  ⟨fun h => by simpa using (IsUltrametricDist.norm_add_le_max (x + w) (-w)).trans (max_le h (by simpa using hw)),
    fun h => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h hw)⟩

theorem gi_blk {ψ χ : K → ℂ} {r : ℝ} (r0 : 0 ≤ r) (r1 : r < 1) (ha : ∀ x y, ψ (x + y) = ψ x * ψ y) (hm : ∀ x y, χ (x * y) = χ x * χ y) (u : K) (z y : Fin n → K) (B : Mx n K) :
    GaussIntegrand₂ ψ χ r ((blk n).symm (((u, z), y), B + fun i j => z i / u * y j)) =
      G1 ψ χ r u * (if ‖z‖ ≤ r then 1 else 0) * (if ‖y‖ ≤ r then ψ (∑ i, z i / u * y i) else 0) * GaussIntegrand₂ ψ χ r B := by
  have hd : u ≠ 0 → (of ((blk n).symm (((u, z), y), B + fun i j => z i / u * y j))).det = u * (of B).det := fun h => by
    rw [det_eq_of_forall_row_eq_smul_add_const (B := of ((blk n).symm (((u, 0), y), B))) (Fin.cons 0 fun i => z i / u) 0 rfl, det_succ_column_zero, Fin.sum_univ_succ]
    · simp [blk_s]; left; rfl
    · intro a b
      cases a using Fin.cases <;> cases b using Fin.cases <;> simp [blk_s, h]
  unfold GaussIntegrand₂ G1
  simp only [Fin.forall_fin_succ, pi_norm_le_iff_of_nonneg r0, forall_and]
  by_cases hu : ‖u - 1‖ ≤ r
  swap
  · rw [if_neg fun h => hu (by simpa [blk_s] using h.1.1), if_neg hu]; simp
  by_cases hz : ∀ i, ‖z i‖ ≤ r
  swap
  · rw [if_neg fun h => hz (by simpa [blk_s] using h.1.2), if_neg hz]; simp
  by_cases hy : ∀ i, ‖y i‖ ≤ r
  swap
  · rw [if_neg fun h => hy (by simpa [blk_s, (Fin.succ_ne_zero _).symm] using h.2.1), if_neg hy]; simp
  have u1 := GeneralLinearForms.Proofs₂.DeepTwistGaussSums.nrm_one u (hu.trans_lt r1)
  have hB : ∀ a b, ‖B a b + z a / u * y b - (1 : Matrix (Fin n) (Fin n) K) a b‖ ≤ r ↔ ‖B a b - (1 : Matrix (Fin n) (Fin n) K) a b‖ ≤ r := fun a b => by
    rw [add_sub_right_comm]
    exact ult (by rw [norm_mul, norm_div, u1, div_one]; exact (mul_le_of_le_one_left (norm_nonneg _) ((hz a).trans r1.le)).trans (hy b))
  rw [hd (by rintro rfl; simp at u1), if_pos hu, if_pos hz, if_pos hy, mul_ite, mul_zero]
  refine if_congr ?_ ?_ rfl
  · simp only [← hB]; simp [blk_s, (Fin.succ_ne_zero _).symm, hu, hz, hy, Matrix.one_apply]
  · simp [blk_s, Fin.sum_univ_succ, Finset.sum_add_distrib, ha, hm]; ring

theorem ball_int (ν : Measure (Fin n → K)) [ν.IsAddLeftInvariant] {r : ℝ} (φ : (Fin n → K) → ℂ) (ha : ∀ x y, φ (x + y) = φ x * φ y) :
    ∫ y, (if ‖y‖ ≤ r then φ y else 0) ∂ν = if ∀ y, ‖y‖ ≤ r → φ y = 1 then (ν.real (closedBall 0 r) : ℂ) else 0 := by
  split_ifs with h
  · rw [← mul_one (ν.real _ : ℂ), ← real_smul, ← integral_indicator_const _ measurableSet_closedBall]
    congr 1; funext y
    by_cases hy : ‖y‖ ≤ r <;> simp [Set.indicator, hy, h]
  · push Not at h
    obtain ⟨w, hw, h⟩ := h
    have := integral_add_left_eq_self (μ := ν) (fun y => if ‖y‖ ≤ r then φ y else 0) w
    have e : ∀ y, (if ‖w + y‖ ≤ r then φ (w + y) else 0) = φ w * if ‖y‖ ≤ r then φ y else 0 := fun y => by
      have r0 := (norm_nonneg _).trans hw
      rw [mul_ite, mul_zero, ha]
      refine if_congr ?_ rfl rfl
      simp only [pi_norm_le_iff_of_nonneg r0, Pi.add_apply, add_comm (w _)] at hw ⊢
      exact forall_congr' fun i => ult (hw i)
    simp only [e, integral_const_mul] at this
    exact (mul_left_eq_self₀.1 this).resolve_left h

theorem gauss (μ : Measure K) [μ.IsAddHaarMeasure] {ψ χ : K → ℂ} {r ρ : ℝ} (r0 : 0 < r) (r1 : r < 1) (ha : ∀ x y, ψ (x + y) = ψ x * ψ y) (hm : ∀ x y, χ (x * y) = χ x * χ y)
    (h1 : χ 1 = 1) (cψ : Continuous ψ) (ρ0 : 0 < ρ) (hρ : ∀ x, ‖x‖ ≤ ρ → ψ x = 1) (hi : ∀ n, Integrable (GaussIntegrand₂ ψ χ r) (muM μ n n)) (n : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∫ x, GaussIntegrand₂ ψ χ r x ∂muM μ n n = c * (∫ u, G1 ψ χ r u ∂μ) ^ n := by
  induction n with
  | zero => exact ⟨1, one_pos, by simp [GaussIntegrand₂, muM, h1, hρ 0 (by simpa using ρ0.le), Measure.real]⟩
  | succ n ih =>
    obtain ⟨c, hc, ih⟩ := ih
    let ν : Measure (Fin n → K) := Measure.pi fun _ => μ
    let E : Mx (n + 1) K ≃ₜ _ := ⟨(blk n).toEquiv, blk_cont.1, blk_cont.2⟩
    have := (blk n).isAddHaarMeasure_map (muM μ (n + 1) (n + 1)) blk_cont.1 blk_cont.2
    have : ν.IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
    have : (μ.prod ν).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
    have : ((μ.prod ν).prod ν).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
    have : (((μ.prod ν).prod ν).prod (muM μ n n)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure ..
    obtain ⟨κ, hp, hs⟩ : ∃ κ : NNReal, 0 < κ ∧ ((μ.prod ν).prod ν).prod (muM μ n n) = κ • (muM μ (n + 1) (n + 1)).map (blk n) :=
      ⟨_, Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure .., Measure.isAddLeftInvariant_eq_smul ..⟩
    have i1 : Integrable (fun p => GaussIntegrand₂ ψ χ r ((blk n).symm p)) (((μ.prod ν).prod ν).prod (muM μ n n)) := by
      rw [hs]
      exact ((integrable_map_equiv E.toMeasurableEquiv _).2 ((hi (n + 1)).congr (.of_forall fun x => congrArg _ ((blk n).symm_apply_apply x).symm))).smul_measure_nnreal
    have e1 : ∫ p, GaussIntegrand₂ ψ χ r ((blk n).symm p) ∂(((μ.prod ν).prod ν).prod (muM μ n n)) = κ * ∫ x, GaussIntegrand₂ ψ χ r x ∂muM μ (n + 1) (n + 1) := by
      rw [hs, integral_smul_nnreal_measure, NNReal.smul_def, real_smul]
      exact congrArg _ ((integral_map_equiv E.toMeasurableEquiv _).trans (integral_congr_ae (.of_forall fun x => congrArg _ ((blk n).symm_apply_apply x))))
    let W : Set (Fin n → K) := {z | ‖z‖ ≤ r ∧ ∀ y : Fin n → K, ‖y‖ ≤ r → ψ (∑ i, z i * y i) = 1}
    have cW : IsClosed W := by
      simp only [W, Set.setOf_and, Set.setOf_forall]
      exact (isClosed_le continuous_norm continuous_const).inter (isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_eq (by fun_prop) continuous_const)
    have fB : ν (closedBall 0 r) ≠ ⊤ := measure_closedBall_lt_top.ne
    have pW : 0 < ν.real W := by
      refine ENNReal.toReal_pos ((measure_closedBall_pos ν 0 (lt_min r0 ρ0)).trans_le (measure_mono fun z hz => ?_)).ne' (ne_top_of_le_ne_top fB (measure_mono fun z hz => by simpa using hz.1))
      rw [mem_closedBall_zero_iff, le_min_iff] at hz
      refine ⟨hz.1, fun y hy => hρ _ (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg ρ0.le fun i _ => ?_)⟩
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm y i).trans (hy.trans r1.le))).trans ((norm_le_pi_norm z i).trans hz.2)
    have e2 : ∀ p : K × (Fin n → K), ∫ y, ∫ B, GaussIntegrand₂ ψ χ r ((blk n).symm ((p, y), B)) ∂muM μ n n ∂ν =
        G1 ψ χ r p.1 * W.indicator (fun _ => ν.real (closedBall 0 r) * ∫ x, GaussIntegrand₂ ψ χ r x ∂muM μ n n) p.2 := fun ⟨u, z⟩ => by
      simp only [fun y : Fin n → K => (integral_add_right_eq_self (μ := muM μ n n) (fun B => GaussIntegrand₂ ψ χ r ((blk n).symm (((u, z), y), B))) fun i j => z i / u * y j).symm,
        gi_blk r0.le r1 ha hm, integral_const_mul, integral_mul_const]
      rw [ball_int ν _ fun x y => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha]]
      by_cases hu : ‖u - 1‖ ≤ r
      swap
      · simp [G1, hu]
      have u1 := GeneralLinearForms.Proofs₂.DeepTwistGaussSums.nrm_one u (hu.trans_lt r1)
      have u0 : u ≠ 0 := by rintro rfl; simp at u1
      have : (∀ y : Fin n → K, ‖y‖ ≤ r → ψ (∑ i, z i / u * y i) = 1) ↔ ∀ y : Fin n → K, ‖y‖ ≤ r → ψ (∑ i, z i * y i) = 1 :=
        ⟨fun h y hy => by simpa [← mul_assoc, u0] using h (u • y) (by rwa [norm_smul, u1, one_mul]),
          fun h y hy => by simpa [← mul_assoc, div_eq_mul_inv] using h (u⁻¹ • y) (by rwa [norm_smul, norm_inv, u1, inv_one, one_mul])⟩
      simp only [this, Set.indicator, W, Set.mem_setOf_eq, ite_and]
      split_ifs <;> ring
    rw [integral_prod _ i1, integral_prod _ i1.integral_prod_left] at e1
    simp only [e2] at e1
    rw [integral_prod_mul (G1 ψ χ r), integral_indicator_const _ cW.measurableSet, ih] at e1
    have k0 : (0 : ℝ) < κ := hp
    refine ⟨ν.real W * (ν.real (closedBall 0 r) * c) / κ, div_pos (mul_pos pW (mul_pos (ENNReal.toReal_pos (measure_closedBall_pos ν 0 r0).ne' fB) hc)) k0, ?_⟩
    have : ((κ : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 k0.ne'
    push_cast
    rw [div_mul_eq_mul_div, eq_div_iff this, mul_comm, ← e1, real_smul]
    ring

end GeneralLinearForms.EpsilonFactors₂.GodementJacquetTwist
