import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.IntegrableMajorant

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffIntegralExchange
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜]

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜] {n j : ℕ}

lemma extendByZero_of_eq_val (f : GL (Fin n) 𝕜 → ℂ) {y : Mx n 𝕜} {g : GL (Fin n) 𝕜} (h : of y = g.val) : ex0 f y = f g := by
  have hu : IsUnit (of y) := h ▸ g.isUnit
  rw [ex0, dif_pos hu]
  congr 1
  exact Units.ext h

lemma extendByZero_of_not_isUnit (f : GL (Fin n) 𝕜 → ℂ) {y : Mx n 𝕜} (h : ¬ IsUnit (of y)) : ex0 f y = 0 := by rw [ex0, dif_neg h]

lemma uk0 (k : 𝕜ˣ → ℂ) : uk k 0 = 0 := by simp [uk]
lemma uk1 (k : 𝕜ˣ → ℂ) {t : 𝕜} (h : t ≠ 0) : uk k t = k (Units.mk0 t h) := by simp [uk, h]

def JointIntegrand (W κ : GL (Fin n) 𝕜 → ℂ) (γ : 𝕜 × (Fin j → 𝕜) → GL (Fin n) 𝕜) (k : 𝕜ˣ → ℂ) (e : ℝ) (p : (𝕜 × (Fin j → 𝕜)) × Mx n 𝕜) : ℂ :=
  ex0 (fun x => W (γ p.1 * 1 * x) * κ x) p.2 / md (of p.2).det ^ n * uk k p.1.1 * (md p.1.1 ^ e : ℝ)

lemma modulus_continuous : Continuous (md : 𝕜 → ℝ) := by unfold md; fun_prop

lemma measurable_jointIntegrand₂ {W κ : GL (Fin n) 𝕜 → ℂ} {γ : 𝕜 × (Fin j → 𝕜) → GL (Fin n) 𝕜} {k : 𝕜ˣ → ℂ} (e : ℝ) (hW : Continuous W) (hκ : Measurable κ)
    (hk : Continuous k) (P : 𝕜 × (Fin j → 𝕜) → Mx n 𝕜) (hP : Continuous P) (hγ : ∀ q, q.1 ≠ 0 → (γ q).val = of (P q)) :
    Measurable (JointIntegrand W κ γ k e) := by
  have := FiniteDimensional.proper_rclike 𝕜 𝕜
  have hc : Continuous (fun p : (𝕜 × (Fin j → 𝕜)) × Mx n 𝕜 => (fun a b => ∑ c, P p.1 a c * p.2 c b : Mx n 𝕜)) := by
    refine continuous_pi fun a => continuous_pi fun b => continuous_finsetSum _ fun c _ => ?_
    exact ((continuous_apply_apply a c).comp (hP.comp continuous_fst)).mul ((continuous_apply_apply c b).comp continuous_snd)
  have hdet : Continuous (fun y : Mx n 𝕜 => (of y).det) :=
    (continuous_id.matrix_det : Continuous fun y : Matrix (Fin n) (Fin n) 𝕜 => y.det)
  have e1 : JointIntegrand W κ γ k e = fun p => ex0 W (fun a b => ∑ c, P p.1 a c * p.2 c b) * ex0 κ p.2 / md (of p.2).det ^ n * uk k p.1.1 * (md p.1.1 ^ e : ℝ) := by
    funext p
    unfold JointIntegrand
    by_cases ht : p.1.1 = 0
    · rw [ht, uk0]; simp
    by_cases hx : IsUnit (of p.2)
    · have h1 : of p.2 = hx.unit.val := rfl
      have h2 : of (fun a b => ∑ c, P p.1 a c * p.2 c b : Mx n 𝕜) = (γ p.1 * 1 * hx.unit).val := by
        rw [mul_one, Units.val_mul, hγ p.1 ht]
        ext a b
        simp [Matrix.mul_apply]
      rw [extendByZero_of_eq_val _ h1, extendByZero_of_eq_val _ h1, extendByZero_of_eq_val _ h2]
    · rw [extendByZero_of_not_isUnit _ hx, extendByZero_of_not_isUnit _ hx]; simp
  rw [e1]
  refine ((((GeneralLinearForms.Proofs₂.HaarGroupIntegrability.measurable_extendByZero₂ W hW).comp hc.measurable).mul ((measurable_extendByZero hκ).comp measurable_snd)).div ?_).mul
    ((measurable_uk hk).comp (measurable_fst.comp measurable_fst)) |>.mul ?_
  · exact (Complex.measurable_ofReal.comp ((modulus_continuous.comp hdet).measurable.comp measurable_snd)).pow_const n
  · exact Complex.measurable_ofReal.comp (((modulus_continuous.measurable.comp (measurable_fst.comp measurable_fst))).pow_const e)

lemma one_le_groupNorm₂ (x : GL (Fin n) 𝕜) : 1 ≤ ArchimedeanParameters.bn x := by
  unfold ArchimedeanParameters.bn
  have : 0 ≤ ∑ a, ∑ b, (‖x.val a b‖ + ‖x.inv a b‖) := by positivity
  linarith

lemma norm_jointIntegrand_le {W κ : GL (Fin n) 𝕜 → ℂ} {γ : 𝕜 × (Fin j → 𝕜) → GL (Fin n) 𝕜} {k : 𝕜ˣ → ℂ} (e : ℝ) (M N K : ℕ) (C C₀ : ℝ) (hC₀ : 0 ≤ C₀)
    (hB : ∀ q (x : GL (Fin n) 𝕜), q.1 ≠ 0 → ‖W (γ q * x)‖ * (1 + ‖q.2‖) ^ N ≤ C * (ArchimedeanParameters.bn x * max ‖q.1‖ ‖q.1‖⁻¹) ^ M)
    (h0 : ∀ t : 𝕜ˣ, ‖k t‖ * md t.val ^ e * (max ‖t.val‖ ‖t.val‖⁻¹) ^ M * (1 + ‖t.val‖) ^ K ≤ C₀) (p : (𝕜 × (Fin j → 𝕜)) × Mx n 𝕜) :
    ‖JointIntegrand W κ γ k e p‖ ≤ |C| * C₀ * (((1 + ‖p.1.1‖) ^ K)⁻¹ * ((1 + ‖p.1.2‖) ^ N)⁻¹) * ‖ex0 (fun x => κ x * (ArchimedeanParameters.bn x ^ M : ℝ)) p.2 / md (of p.2).det ^ n‖ := by
  have hR : 0 ≤ |C| * C₀ * (((1 + ‖p.1.1‖) ^ K)⁻¹ * ((1 + ‖p.1.2‖) ^ N)⁻¹) * ‖ex0 (fun x => κ x * (ArchimedeanParameters.bn x ^ M : ℝ)) p.2 / md (of p.2).det ^ n‖ := by positivity
  unfold JointIntegrand
  by_cases ht : p.1.1 = 0
  · refine le_trans (le_of_eq ?_) hR
    rw [ht, uk0]; simp
  by_cases hx : IsUnit (of p.2)
  swap
  · refine le_trans (le_of_eq ?_) hR
    rw [extendByZero_of_not_isUnit _ hx]; simp
  have h1 : of p.2 = hx.unit.val := rfl
  rw [extendByZero_of_eq_val _ h1, extendByZero_of_eq_val _ h1, uk1 _ ht, mul_one]
  have hB' := hB p.1 hx.unit ht
  have h0' := h0 (Units.mk0 _ ht)
  rw [Units.val_mk0] at h0'
  set g := hx.unit
  set D : ℂ := (md (of p.2).det : ℂ) ^ n
  set A := ‖W (γ p.1 * g)‖
  set Y := (1 + ‖p.1.2‖) ^ N
  set T := (1 + ‖p.1.1‖) ^ K
  set mx := max ‖p.1.1‖ ‖p.1.1‖⁻¹
  set kk := ‖k (Units.mk0 _ ht)‖
  set me := md p.1.1 ^ e
  have hb : 0 ≤ ArchimedeanParameters.bn g := le_trans zero_le_one (one_le_groupNorm₂ g)
  set b := ArchimedeanParameters.bn g
  have hY : 0 < Y := by positivity
  have hT : 0 < T := by positivity
  have hme : 0 ≤ me := Real.rpow_nonneg (by unfold md; positivity) e
  have hmx : 0 ≤ mx := le_max_of_le_left (norm_nonneg _)
  have hkk : 0 ≤ kk := norm_nonneg _
  have s1 : A ≤ |C| * b ^ M * mx ^ M * Y⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hY]
    calc A * Y ≤ C * (b * mx) ^ M := hB'
      _ ≤ |C| * (b * mx) ^ M := by gcongr; exact le_abs_self _
      _ = _ := by rw [mul_pow]; ring
  have s2 : kk * me * mx ^ M ≤ C₀ * T⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hT]; exact h0'
  have s3 : A * (kk * me) ≤ |C| * C₀ * (T⁻¹ * Y⁻¹) * b ^ M := by
    calc A * (kk * me) ≤ (|C| * b ^ M * mx ^ M * Y⁻¹) * (kk * me) := by gcongr
      _ = |C| * b ^ M * Y⁻¹ * (kk * me * mx ^ M) := by ring
      _ ≤ |C| * b ^ M * Y⁻¹ * (C₀ * T⁻¹) := by gcongr
      _ = _ := by ring
  have n1 : ‖((me : ℝ) : ℂ)‖ = me := by rw [Complex.norm_real, Real.norm_of_nonneg hme]
  have n2 : ‖((b ^ M : ℝ) : ℂ)‖ = b ^ M := by rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [norm_mul, norm_mul, norm_div, norm_mul, norm_div, norm_mul, n1, n2]
  calc A * ‖κ g‖ / ‖D‖ * kk * me = A * (kk * me) * (‖κ g‖ / ‖D‖) := by ring
    _ ≤ |C| * C₀ * (T⁻¹ * Y⁻¹) * b ^ M * (‖κ g‖ / ‖D‖) := by gcongr
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.WhittakerCutoffIntegralExchange
