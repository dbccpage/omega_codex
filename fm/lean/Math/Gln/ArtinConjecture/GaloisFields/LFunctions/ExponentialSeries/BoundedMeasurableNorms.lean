import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.BasicEstimates
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter Matrix
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Poly
open ArtinGalois ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies

instance grpBorel (n : ℕ) (sp : Prop) : BorelSpace (grp n sp) := ⟨rfl⟩

variable {B : Base} (W : TowerWithFamilies B)

lemma meas_coord (v : B.V) (F : grp W.n (B.split v) → ℂ) (hF : Continuous F) :
    Measurable fun g : W.K => F (g v) :=
  hF.measurable.comp (measurable_pi_apply v)

lemma measurable_trp (i : W.Fam) (p : B.P) : Measurable (W.tracePowerAtPrime i p) := by
  unfold TowerWithFamilies.tracePowerAtPrime
  refine meas_coord W (pl p) (fun u => if B.split (pl p) then
    (if p.1.2.1 then conj (((W.ζ i (pl p) : ℂ) • u.val.val) ^ deg p).trace
      else (((W.ζ i (pl p) : ℂ) • u.val.val) ^ deg p).trace)
    else (u.val.val ^ deg p).trace) ?_
  split_ifs <;> fun_prop

lemma meas_x (i : W.Fam) (p : B.P) : Measurable (W.x i p) := by
  unfold TowerWithFamilies.x
  exact ((measurable_trp W i p).sub_const _).div_const _

lemma structureMatrix_mul_self (n : ℕ) : DegenerateAlternatingMatrix n * DegenerateAlternatingMatrix n = diagonal fun i => if i = 0 then (0 : ℂ) else -1 := by
  ext i j
  rw [mul_apply]
  by_cases hi : i = 0
  · subst hi
    rw [Finset.sum_eq_zero]
    · simp [diagonal]
    · intro k _
      have := k.isLt
      have : ¬ (((0 : Fin (2 * n + 1)) : ℕ) + k.val = 2 * n + 1) := by simp; omega
      simp only [DegenerateAlternatingMatrix, of_apply, if_neg this, zero_mul]
  · have hi' : i.val ≠ 0 := fun h => hi (Fin.ext h)
    have := i.isLt
    have := j.isLt
    rw [Finset.sum_eq_single (⟨2 * n + 1 - i.val, by omega⟩ : Fin (2 * n + 1))]
    · simp only [DegenerateAlternatingMatrix, of_apply, diagonal_apply, Fin.lt_def, Fin.ext_iff, if_neg hi']
      split_ifs <;> first | omega | norm_num
    · intro k _ hk
      have : i.val + k.val ≠ 2 * n + 1 := by
        intro h; apply hk; ext; simp; omega
      simp [DegenerateAlternatingMatrix, this]
    · simp

lemma trace_real {n : ℕ} {sp : Prop} (hs : ¬ sp) (u : grp n sp) :
    conj u.val.val.trace = u.val.val.trace := by
  have hu := u.2
  change (if sp then u.val.val.det = 1 else
    u.val.valᵀ * DegenerateAlternatingMatrix n * u.val.val = DegenerateAlternatingMatrix n ∧ u.val.val *ᵥ Pi.single 0 1 = Pi.single 0 1) at hu
  rw [if_neg hs] at hu
  obtain ⟨h1, h2⟩ := hu
  set U := u.val.val with hU
  have h00 : U 0 0 = 1 := by
    have := congrFun h2 0
    simpa [mulVec_single] using this
  have e : (star U)ᵀ * Uᵀ = 1 := by
    rw [← transpose_mul, UnitaryGroup.star_mul_self u.val |> fun h => mul_eq_one_comm.1 h,
      transpose_one]
  have hc : DegenerateAlternatingMatrix n * U = (star U)ᵀ * DegenerateAlternatingMatrix n := by
    calc DegenerateAlternatingMatrix n * U = (star U)ᵀ * Uᵀ * (DegenerateAlternatingMatrix n * U) := by rw [e, one_mul]
      _ = (star U)ᵀ * (Uᵀ * DegenerateAlternatingMatrix n * U) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1]
  have ht : ((star U)ᵀ * (DegenerateAlternatingMatrix n * DegenerateAlternatingMatrix n)).trace = (U * (DegenerateAlternatingMatrix n * DegenerateAlternatingMatrix n)).trace := by
    rw [← Matrix.mul_assoc, ← hc, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  simp only [structureMatrix_mul_self, trace, diag_apply, mul_diagonal, transpose_apply, star_apply] at ht
  have key : ∀ f : Fin (2 * n + 1) → ℂ,
      ∑ k, f k * (if k = 0 then 0 else -1) = f 0 - ∑ k, f k := by
    intro f
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  rw [key, key] at ht
  simp only [h00, star_one, sub_right_inj] at ht
  simpa [trace, map_sum] using ht

lemma trace_norm {n : ℕ} (U : OddUnitaryGroup n) : ‖U.val.trace‖ ≤ 2 * n + 1 := by
  unfold trace
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => entry_norm_bound_of_unitary U.2 k k).trans ?_)
  simp

lemma bar_split (p : B.P) (h : B.split (pl p)) :
    pl (bar p) = pl p ∧ deg (bar p) = deg p ∧ (bar p).1.2.1 = !p.1.2.1 := by
  have e : bar p = ⟨(p.1.1, !p.1.2.1, p.1.2.2), fun _ => h⟩ := dif_pos h
  rw [e]
  exact ⟨rfl, rfl, rfl⟩

lemma bar_inert (p : B.P) (h : ¬ B.split (pl p)) : bar p = p := dif_neg h

lemma x_conj (i : W.Fam) (p : B.P) (g : W.K) : W.x i (bar p) g = conj (W.x i p g) := by
  by_cases h : B.split (pl p)
  · obtain ⟨e1, e2, e3⟩ := bar_split p h
    simp only [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, mu, e2, map_div₀, map_sub, Complex.conj_ofReal]
    rw [e3]
    generalize hv : pl (bar p) = v
    rw [e1] at hv
    subst hv
    cases p.1.2.1 <;> simp [h]
  · rw [bar_inert p h]
    simp only [TowerWithFamilies.x, TowerWithFamilies.tracePowerAtPrime, mu, h, if_false, map_div₀, map_sub, Complex.conj_ofReal]
    have := trace_real h ((g (pl p)) ^ deg p)
    simp only [SubmonoidClass.coe_pow] at this
    rw [this]
    split_ifs <;> simp

lemma norm_trp_le (i : W.Fam) (p : B.P) (g : W.K) : ‖W.tracePowerAtPrime i p g‖ ≤ W.N := by
  have h := trace_norm ((g (pl p)).val ^ deg p)
  simp only [SubmonoidClass.coe_pow] at h
  have hN : (W.N : ℝ) = 2 * W.n + 1 := by simp [TowerWithFamilies.N]
  rw [hN]
  unfold TowerWithFamilies.tracePowerAtPrime
  split_ifs <;> simp [smul_pow, trace_smul, Circle.norm_coe, h]

lemma x_norm (i : W.Fam) (p : B.P) (g : W.K) : ‖W.x i p g‖ ≤ W.N + 1 := by
  unfold TowerWithFamilies.x
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hd : 1 ≤ Real.sqrt (deg p) := Real.one_le_sqrt.2 (by exact_mod_cast p.1.2.2.pos)
  refine (div_le_self (norm_nonneg _) hd).trans ?_
  refine (norm_sub_le _ _).trans (add_le_add (norm_trp_le W i p g) ?_)
  unfold mu
  split_ifs <;> simp

def IsMeasurableBounded {X : Type} [MeasurableSpace X] (f : X → ℂ) : Prop := Measurable f ∧ ∃ M, ∀ x, ‖f x‖ ≤ M

variable {X : Type} [MeasurableSpace X]

lemma IsMeasurableBounded.const (c : ℂ) : IsMeasurableBounded (fun _ : X => c) := ⟨measurable_const, ‖c‖, fun _ => le_rfl⟩

lemma IsMeasurableBounded.add {f g : X → ℂ} (hf : IsMeasurableBounded f) (hg : IsMeasurableBounded g) : IsMeasurableBounded (f + g) := by
  obtain ⟨h1, M, h2⟩ := hf
  obtain ⟨h3, M', h4⟩ := hg
  exact ⟨h1.add h3, M + M', fun x => (norm_add_le _ _).trans (add_le_add (h2 x) (h4 x))⟩

lemma IsMeasurableBounded.mul {f g : X → ℂ} (hf : IsMeasurableBounded f) (hg : IsMeasurableBounded g) : IsMeasurableBounded (f * g) := by
  obtain ⟨h1, M, h2⟩ := hf
  obtain ⟨h3, M', h4⟩ := hg
  refine ⟨h1.mul h3, M * M', fun x => ?_⟩
  rw [Pi.mul_apply, norm_mul]
  exact mul_le_mul (h2 x) (h4 x) (norm_nonneg _) ((norm_nonneg _).trans (h2 x))

lemma IsMeasurableBounded.smul {f : X → ℂ} (c : ℂ) (hf : IsMeasurableBounded f) : IsMeasurableBounded (c • f) := (IsMeasurableBounded.const c).mul hf

lemma integrable_real (μ : Measure X) [IsFiniteMeasure μ] {f : X → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable M (Eventually.of_forall hM)

lemma holder2 (μ : Measure X) [IsFiniteMeasure μ] {f g : X → ℝ} (hf : Measurable f) (hg : Measurable g)
    (f0 : ∀ x, 0 ≤ f x) (g0 : ∀ x, 0 ≤ g x) {M : ℝ} (fM : ∀ x, f x ≤ M) {M' : ℝ} (gM : ∀ x, g x ≤ M') :
    ∫ x, f x * g x ∂μ ≤ Real.sqrt (∫ x, f x ^ 2 ∂μ) * Real.sqrt (∫ x, g x ^ 2 ∂μ) := by
  have hpq : Real.HolderConjugate 2 2 := Real.holderConjugate_iff.2 ⟨by norm_num, by norm_num⟩
  have := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (μ := μ) (Eventually.of_forall f0) (Eventually.of_forall g0)
    (MemLp.of_bound hf.aestronglyMeasurable M (Eventually.of_forall fun x => (Real.norm_of_nonneg (f0 x)).trans_le (fM x)))
    (MemLp.of_bound hg.aestronglyMeasurable M' (Eventually.of_forall fun x => (Real.norm_of_nonneg (g0 x)).trans_le (gM x)))
  simpa [Real.sqrt_eq_rpow] using this

lemma compactNorm_two_eq_sqrt (f : W.K → ℂ) : W.integralLpNorm 2 f = Real.sqrt (∫ g, ‖f g‖ ^ 2 ∂W.μK) := by
  simp [TowerWithFamilies.integralLpNorm, Real.sqrt_eq_rpow]

lemma compactNorm_four_eq_sqrt_sqrt (f : W.K → ℂ) : W.integralLpNorm 4 f = Real.sqrt (Real.sqrt (∫ g, (‖f g‖ ^ 2) ^ 2 ∂W.μK)) := by
  have h0 : 0 ≤ ∫ g, (‖f g‖ ^ 2) ^ 2 ∂W.μK := integral_nonneg fun g => by positivity
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul h0]
  simp only [TowerWithFamilies.integralLpNorm, ← pow_mul]
  norm_num

lemma compactNorm_nonneg (p : ℝ) (f : W.K → ℂ) : 0 ≤ W.integralLpNorm p f :=
  Real.rpow_nonneg (integral_nonneg fun g => Real.rpow_nonneg (norm_nonneg _) _) _

lemma compactNorm_le_of_norm_le [IsProbabilityMeasure W.μK] {p : ℝ} (hp : 1 ≤ p) {f : W.K → ℂ} {M : ℝ} (h0 : 0 ≤ M)
    (hM : ∀ g, ‖f g‖ ≤ M) : W.integralLpNorm p f ≤ M := by
  have h : ∫ g, ‖f g‖ ^ p ∂W.μK ≤ M ^ p := by
    calc _ ≤ ∫ _, M ^ p ∂W.μK := integral_mono_of_nonneg (Eventually.of_forall fun g => by positivity)
            (integrable_const _) (Eventually.of_forall fun g => by
              exact Real.rpow_le_rpow (norm_nonneg _) (hM g) (by linarith))
      _ = _ := by simp
  calc W.integralLpNorm p f ≤ (M ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow (integral_nonneg fun g => by positivity) h (by positivity)
    _ = M := by rw [one_div, Real.rpow_rpow_inv h0 (by linarith)]

lemma compactNorm_two_add_le [IsProbabilityMeasure W.μK] {f f' : W.K → ℂ} (hf : IsMeasurableBounded f) (hf' : IsMeasurableBounded f') :
    W.integralLpNorm 2 (f + f') ≤ W.integralLpNorm 2 f + W.integralLpNorm 2 f' := by
  obtain ⟨h1, M, hM⟩ := hf
  obtain ⟨h1', M', hM'⟩ := hf'
  rw [compactNorm_two_eq_sqrt, compactNorm_two_eq_sqrt, compactNorm_two_eq_sqrt, Real.sqrt_le_left (by positivity)]
  have a0 : 0 ≤ ∫ g, ‖f g‖ ^ 2 ∂W.μK := integral_nonneg fun g => by positivity
  have b0 : 0 ≤ ∫ g, ‖f' g‖ ^ 2 ∂W.μK := integral_nonneg fun g => by positivity
  have hh := holder2 W.μK h1.norm h1'.norm (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hM hM'
  have ia : Integrable (fun g => ‖f g‖ ^ 2) W.μK := integrable_real W.μK (h1.norm.pow_const 2)
    (M := M ^ 2) fun g => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hM g) 2
  have ib : Integrable (fun g => ‖f' g‖ ^ 2) W.μK := integrable_real W.μK (h1'.norm.pow_const 2)
    (M := M' ^ 2) fun g => by simpa using pow_le_pow_left₀ (norm_nonneg _) (hM' g) 2
  have ic : Integrable (fun g => ‖f g‖ * ‖f' g‖) W.μK := integrable_real W.μK (h1.norm.mul h1'.norm)
    (M := M * M') fun g => by
      rw [norm_mul, norm_norm, norm_norm]
      exact mul_le_mul (hM g) (hM' g) (norm_nonneg _) ((norm_nonneg _).trans (hM g))
  calc ∫ g, ‖(f + f') g‖ ^ 2 ∂W.μK
      ≤ ∫ g, (‖f g‖ ^ 2 + 2 * (‖f g‖ * ‖f' g‖) + ‖f' g‖ ^ 2) ∂W.μK := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun g => by positivity)
          ((ia.add (ic.const_mul 2)).add ib) (Eventually.of_forall fun g => ?_)
        calc ‖(f + f') g‖ ^ 2 ≤ (‖f g‖ + ‖f' g‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
          _ = _ := by ring
    _ = (∫ g, ‖f g‖ ^ 2 ∂W.μK) + 2 * (∫ g, ‖f g‖ * ‖f' g‖ ∂W.μK) + ∫ g, ‖f' g‖ ^ 2 ∂W.μK := by
        rw [integral_add (ia.fun_add (ic.const_mul 2)) ib, integral_add ia (ic.const_mul 2), integral_const_mul]
    _ ≤ _ := by rw [add_sq, Real.sq_sqrt a0, Real.sq_sqrt b0]; linarith

lemma compactNorm_two_mul_le [IsProbabilityMeasure W.μK] {f f' : W.K → ℂ} (hf : IsMeasurableBounded f) (hf' : IsMeasurableBounded f') :
    W.integralLpNorm 2 (f * f') ≤ W.integralLpNorm 4 f * W.integralLpNorm 4 f' := by
  obtain ⟨h1, M, hM⟩ := hf
  obtain ⟨h1', M', hM'⟩ := hf'
  rw [compactNorm_two_eq_sqrt, compactNorm_four_eq_sqrt_sqrt, compactNorm_four_eq_sqrt_sqrt, ← Real.sqrt_mul (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  simp only [Pi.mul_apply, norm_mul, mul_pow]
  exact holder2 W.μK (h1.norm.pow_const 2) (h1'.norm.pow_const 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
    (fun g => pow_le_pow_left₀ (norm_nonneg _) (hM g) 2) (fun g => pow_le_pow_left₀ (norm_nonneg _) (hM' g) 2)

end ArtinGaloisProofs.A6Poly
