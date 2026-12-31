import Gln.Functoriality.TensorProducts.Padding.InductionStep
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.GaugeIntegrability
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.LocalFunctionalEquation
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal NNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
noncomputable section
namespace FontaineMazurTheory.Z.PaddedIntegralBounds
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral
open SymplecticTransfer (rt UniT)
variable {𝕜 : Type} [RCLike 𝕜] {n m : ℕ}
open Real in
theorem V_bd {W : G 𝕜 (n + 1) → ℂ} {α β σ q : ℝ} (hW : WhittakerWithSharpGauge true α W) (a0 : 0 ≤ α) (hβ : α < β) (h : 0 ≤ σ - β + q) :
    ∃ C, 0 ≤ C ∧ ∀ g : G 𝕜 n, ‖W (em g)‖ * nd g ^ (2 * (σ - 1 / 2)) ≤ C * gb (σ - β) q g := by
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * β + 2 * (σ - β + q))
  obtain ⟨A, A0, hA⟩ := SchwartzFiniteDifferences₂.whittaker_norm_le_gauge hW hβ N
  refine ⟨A, A0, fun g => ?_⟩
  obtain ⟨u, hu, t, k, hk, rfl⟩ := exists_iwasawa_decomposition_dg g
  rw [dn, em_mul, em_ne hW.ne hu, norm_mul, ps_norm, one_mul, gauge_unipotent_mul₂ _ _ hu, ArchimedeanWhittakerTheory.GodementGaugeCalculus.dt_mul_left_of_uniT hu, GaugeIntegrability₃.norm_det_expDiagonal_mul_rpow t hk, gauge_diagonal_mul_compact _ _ t hk]
  refine (mul_le_mul_of_nonneg_right ((hA _).trans (mul_le_mul_of_nonneg_left (GaugeIntegrability₃.gauge_blockEmbed_expDiagonal_mul_le β N t hk) A0)) (by positivity)).trans ?_
  rw [mul_assoc, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, exp_sum]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun a _ => by have := GaugeIntegrability₃.maxExp_pos (t a); positivity) fun a _ => ?_) A0
  have e : GaugeIntegrability₃.mx (t a) = exp |t a| := by rw [GaugeIntegrability₃.mx, ← exp_neg, ← exp_monotone.map_max]; rfl
  rw [e, ← exp_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (CyclicBaseChange.I.PaddingHeightsGauge.inv_one_add_exp_pow_le N (t a)) (by positivity)) (by positivity)).trans ?_
  simp only [← exp_add, exp_le_exp]
  have k1 := mul_le_mul_of_nonneg_right (d2 (𝕜 := 𝕜)) (show 0 ≤ σ + β + q by linarith)
  rcases le_total 0 (t a) with h' | h'
  · rw [abs_of_nonneg h', max_eq_left h', min_eq_right (by nlinarith [mul_nonneg h h'])]
    nlinarith [mul_nonneg h' (show 0 ≤ N - dk 𝕜 * (σ + β + q) by linarith)]
  · rw [abs_of_nonpos h', max_eq_right h', min_eq_left (by nlinarith [mul_nonneg h (neg_nonneg.2 h')])]
    nlinarith
theorem whittaker_mono_exponent₂ {b α β} {W : G 𝕜 n → ℂ} (h : WhittakerWithSharpGauge b α W) (hβ : α ≤ β) : WhittakerWithSharpGauge b β W := ⟨h.cont, h.ne, fun ε hε N => by
  obtain ⟨A, -, hA⟩ := SchwartzFiniteDifferences₂.whittaker_norm_le_gauge h (β := β + ε) (by linarith) N
  exact ⟨A, hA⟩⟩
theorem ind (hI : IwasawaMeasureFormula) (C : CF 𝕜) (m d : ℕ) : ∃ γ : ℝ, 0 ≤ γ ∧ ∀ (w : G 𝕜 m → ℂ) (α' η : ℝ) (u : ℕ → C.I × ℂ) (Φ : Tw 𝕜) (q : ℕ → ℝ),
    WhittakerWithSharpGauge false α' w → 0 ≤ α' → 0 ≤ η → α' < q 0 →
    (∀ i < d, q i + ((m + i : ℕ) + 5) * η < (u i).2.re ∧ (u i).2.re + ((m + i : ℕ) + 5) * η < q (i + 1)) →
    α' < q d ∧ WhittakerWithSharpGauge false (q d) (characterPadding C u w (fun j => Φ j) d) ∧ ∃ (Y : Type) (_ : MeasurableSpace Y) (ν : Measure Y), ∃ X κ H ρ, 0 ≤ ρ ∧
      ρ ≤ γ * (1 + ∑ j ∈ Finset.range d, ‖(u j).2‖) ∧
      Dat (Nat.le_add_right m d) w (characterPadding C u w (fun j => Φ j) d) α' η (q d) ρ ν X κ H := by
  induction d with
  | zero => exact ⟨0, le_rfl, fun w α' η u Φ q hw a0 η0 h0 _ => ⟨h0, whittaker_mono_exponent₂ hw h0.le, Unit, inferInstance, _, _, _, _, 0, le_rfl,
      by simp, base η hw h0⟩⟩
  | succ d ih =>
    obtain ⟨γ, γ0, ih⟩ := ih
    obtain ⟨γ', γ0', st⟩ := step (𝕜 := 𝕜) (m := m) hI (m + d)
    refine ⟨γ + γ', by positivity, fun w α' η u Φ q hw a0 η0 h0 hq => ?_⟩
    obtain ⟨h1, hP, Y, _, ν, X, κ, H, ρ, ρ0, ρ1, D⟩ := ih w α' η u Φ q hw a0 η0 h0 fun i hi => hq i (by omega)
    obtain ⟨h2, h3⟩ := hq d d.lt_succ_self
    have : 0 ≤ (((m + d : ℕ) : ℝ) + 5) * η := by positivity
    obtain ⟨ν', X', κ', H', D'⟩ := st _ w _ _ α' η (q (d + 1)) (q d) ρ (Φ (m + d)) (C.ch (u d).1 (u d).2) _ ‖(u d).2‖ Y _ ν X κ H
      (XC_ch_re C _ _) (C.qc _ _) (Complex.abs_re_le_norm _) hw.cont hP a0 (by linarith) η0 ρ0 h2 h3 D
    have s0 : 0 ≤ ∑ j ∈ Finset.range d, ‖(u j).2‖ := by positivity
    refine ⟨by linarith, Wh_God_of_Wh hI (XC_ch_re C _ _) (abs_le.2 ⟨by linarith, by linarith⟩) (whittaker_mono_exponent₂ hP (by linarith)) _, _, inferInstance,
      ν', X', κ', H', _, by positivity, ?_, D'⟩
    rw [Finset.sum_range_succ]
    nlinarith [mul_nonneg γ0 (norm_nonneg (u d).2), mul_nonneg γ0' s0]
theorem rp2 {x a b e : ℝ} (hx : 0 < x) (h1 : a ≤ e) (h2 : e ≤ b) : x ^ e ≤ x ^ a + x ^ b := by
  have := Real.rpow_pos_of_pos hx a; have := Real.rpow_pos_of_pos hx b
  rcases le_total 1 x with h | h
  · linarith [Real.rpow_le_rpow_of_exponent_le h h2]
  · linarith [Real.rpow_le_rpow_of_exponent_ge hx h h1]
theorem pw {a b σ σ' e e' : ℝ} (ha : 0 < a) (hb : 0 < b) (h : e = e' + 2 * σ - 1) :
    a⁻¹ * (a * a) ^ σ' * b ^ e = a ^ (2 * (σ' - σ)) * (b * a) ^ (2 * (σ - 1 / 2)) * b ^ e' := by
  rw [← Real.rpow_neg_one]
  simp only [Real.rpow_def_of_pos, ha, hb, mul_pos, Real.log_mul ha.ne' ha.ne', Real.log_mul hb.ne' ha.ne', ← Real.exp_add, h]
  congr 1; ring
theorem ab2 (x : G 𝕜 n) (s : ℂ) : ((nd x * nd x : ℝ) : ℂ) ^ s = ab (dt x) s := by
  have p := norm_det_pos₇ x
  have q := mul_pos (normDet_pos₂ x) (normDet_pos₂ x)
  rw [ab, Complex.cpow_def_of_ne_zero (by exact_mod_cast q.ne'), Complex.cpow_def_of_ne_zero (by exact_mod_cast p.ne'),
    ← Complex.ofReal_log q.le, ← Complex.ofReal_log p.le, nd, ← Real.rpow_add p, Real.log_rpow p]
  congr 1; push_cast; ring
section
variable {h : m ≤ n} {w : G 𝕜 m → ℂ} {P : G 𝕜 n → ℂ} {α α' η q ρ : ℝ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} {X : Y → G 𝕜 n}
  {κ : Y → ℂ} {H : Y → ℝ} {W : G 𝕜 (n + 1) → ℂ}
theorem exists_whittaker_gauge_bound (hW : WhittakerWithSharpGauge true α W) (a0 : 0 ≤ α) (a0' : 0 ≤ α') (q0 : 0 ≤ q) {σ : ℝ} (hσ : α + α' < σ) :
    ∃ p C, α' < p ∧ 0 ≤ C ∧ ∀ g : G 𝕜 n, ‖W (em g)‖ * nd g ^ (2 * (σ - 1 / 2)) ≤ C * gb p q g := by
  obtain ⟨C, hC⟩ := V_bd (σ := σ) (q := q) (β := (σ + α - α') / 2) hW a0 (by linarith) (by linarith)
  exact ⟨_, C, by linarith, hC⟩
theorem hol (D : Dat h w P α' η q ρ ν X κ H) (hP : Continuous P) (hW : WhittakerWithSharpGauge true α W) (a0 : 0 ≤ α) (a0' : 0 ≤ α') (q0 : 0 ≤ q) :
    DifferentiableOn ℂ (fun s => AdjacentRankRankinSelbergIntegral s W P) {s | α + α' < s.re} := by
  have c1 : Continuous fun g : G 𝕜 n => W (em g) * P g := (hW.cont.comp GaugeIntegrability₃.em_cont).mul hP
  have i : ∀ σ, α + α' < σ → Integrable (fun g : G 𝕜 n => ‖W (em g) * P g‖ * nd g ^ (2 * (σ - 1 / 2))) (νS 𝕜 n) := fun σ hσ => by
    obtain ⟨p, C, hp, C0, hC⟩ := exists_whittaker_gauge_bound hW a0 a0' q0 hσ
    refine ⟨(c1.norm.mul (continuous_normDet.rpow_const fun h => .inl (normDet_pos₂ h).ne')).aestronglyMeasurable,
      (lintegral_mono (g := fun g => ENNReal.ofReal C * (ENNReal.ofReal (gb p q g) * ‖P g‖ₑ)) fun g => ?_).trans_lt ?_⟩
    · simp only
      have := normDet_pos₂ g
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (gauge_pos₂ _ _ _).le, ← ENNReal.ofReal_mul C0, Real.norm_of_nonneg (by positivity),
        norm_mul, mul_right_comm, ← mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hC g) (norm_nonneg _))
    · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (D.a' p hp)
  refine ArchimedeanWhittakerTheory.holInt (isOpen_lt continuous_const Complex.continuous_re) (fun s g => W (em g) * P g * ab (dt g) (s - 1 / 2))
    (.of_forall fun g => Differentiable.differentiableOn ?_) (fun s _ => (c1.mul (ab_cont _)).aestronglyMeasurable) fun s₀ hs => ?_
  · exact (differentiable_const _).mul (((differentiable_id.sub_const _).const_mul _).const_cpow (.inl (by simpa using SchwartzFiniteDifferences.glDet_ne_zero₃ g)))
  · have hs' : α + α' < s₀.re := hs
    refine ⟨{s | (α + α' + s₀.re) / 2 < s.re} ∩ {s | s.re < s₀.re + 1}, ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨show (α + α' + s₀.re) / 2 < s₀.re by linarith, show s₀.re < s₀.re + 1 by linarith⟩, _,
      (i ((α + α' + s₀.re) / 2) (by linarith)).add (i (s₀.re + 1) (by linarith)), .of_forall fun g s ⟨h1, h2⟩ => ?_⟩
    have h1 : (α + α' + s₀.re) / 2 < s.re := h1
    have h2 : s.re < s₀.re + 1 := h2
    rw [norm_mul, norm_abs_pow_det, Pi.add_apply, ← mul_add]
    have e : (s - 1 / 2).re = s.re - 1 / 2 := by simp
    exact mul_le_mul_of_nonneg_left (rp2 (normDet_pos₂ g) (by linarith) (by linarith)) (norm_nonneg _)
theorem zetaIntegral_eq_integral_translates (D : Dat h w P α' η q ρ ν X κ H) (hW : WhittakerWithSharpGauge true α W) (a0 : 0 ≤ α) (a0' : 0 ≤ α') (q0 : 0 ≤ q) (s : ℂ) (hs : α + α' < s.re) :
    AdjacentRankRankinSelbergIntegral s W P = ∫ y, κ y * ab (dt (X y)) (-1 / 2) * ((nd (X y) * nd (X y) : ℝ) : ℂ) ^ s *
      PsiM (h.trans n.le_succ) s (rt (em (X y)) W) w ∂ν := by
  obtain ⟨p, C, hp, C0, hC⟩ := exists_whittaker_gauge_bound hW a0 a0' q0 hs
  have e : (s - 1 / 2).re = s.re - 1 / 2 := by simp
  have := D.b p hp (fun g => W (em g) * ab (dt g) (s - 1 / 2)) ((hW.cont.comp GaugeIntegrability₃.em_cont).mul (ab_cont _)).measurable
    (fun v hv t => by simp only [ArchimedeanWhittakerTheory.GodementGaugeCalculus.dt_mul_left_of_uniT hv]; rw [em_mul, em_ne hW.ne hv, mul_assoc])
    ⟨C, fun g => by rw [norm_mul, norm_abs_pow_det, e]; exact hC g⟩
  simp only [AdjacentRankRankinSelbergIntegral, mul_right_comm _ (P _)]
  rw [this]
  congr 1; funext y
  rw [ab2, mul_assoc, mul_assoc, ← mul_assoc (ab _ _), ← SchwartzFiniteDifferences.ab_add (SchwartzFiniteDifferences.glDet_ne_zero₃ _), PsiM, ← integral_const_mul (ab _ _)]
  congr 2; funext t
  have e2 : ab (dt t) (s - ((n.succ : ℂ) - m) / 2) = ab (dt t) (s - 1 / 2) * ab (dt t) (-(((n : ℂ) - m) / 2)) := by
    rw [← SchwartzFiniteDifferences.ab_add (SchwartzFiniteDifferences.glDet_ne_zero₃ _)]; congr 1; push_cast; ring
  rw [e2, wt, em_mul, SchwartzFiniteDifferences.determinant_mul_eq_mul, det_embed_of_le, SchwartzFiniteDifferences.ab_mul, GodementSections.em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb, show -1 / 2 + s = s - 1 / 2 by ring, SymplecticTransfer.rt]
  ring
theorem fin1 (D : Dat h w P α' η q ρ ν X κ H) (hW : WhittakerWithSharpGauge true α W) (a0 : 0 ≤ α) (a0' : 0 ≤ α') (q0 : 0 ≤ q) {σ σ' : ℝ} (hs : α + α' < σ)
    (hδ : |σ' - σ| ≤ 2 * η) : ∫⁻ y, ENNReal.ofReal (‖κ y * ab (dt (X y)) (-1 / 2)‖ * (nd (X y) * nd (X y)) ^ σ' * (3 * H y) ^ η) *
      SM' (h.trans n.le_succ) σ (rt (em (X y)) W) w ∂ν < ∞ := by
  obtain ⟨p, C, hp, C0, hC⟩ := exists_whittaker_gauge_bound hW a0 a0' q0 hs
  refine (lintegral_mono (g := fun y => ENNReal.ofReal (3 ^ η * C) *
    ∫⁻ t, ENNReal.ofReal (PaddingMajorant h w p q (σ' - σ) η (κ y) (X y) (H y) t) ∂νS 𝕜 m) fun y => ?_).trans_lt ?_
  · simp only [SM', ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t => ?_
    have H0 : 0 < H y := one_pos.trans_le (D.h1 y).1
    have k := hC (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t * X y)
    rw [em_mul, normDet_mul₂, nd_emb_eq, GodementSections.em, LocalHarmonicAnalysis.MirabolicRankinSelberg.emb_emb] at k
    have nX := normDet_pos₂ (X y)
    have nt := normDet_pos₂ t
    have e := pw (σ := σ) (σ' := σ') (e := 2 * ((σ : ℂ) - ((n.succ : ℂ) - m) / 2).re) (e' := 2 * (-(((n : ℂ) - m) / 2)).re)
      (normDet_pos₂ (X y)) (normDet_pos₂ t) (by simp; ring)
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), PaddingMajorant, wt, SymplecticTransfer.rt,
      Real.mul_rpow three_pos.le H0.le]
    simp only [norm_mul, norm_absDet_pow_neg_half, norm_abs_pow_det t]
    refine ENNReal.ofReal_le_ofReal ?_
    have := mul_le_mul_of_nonneg_left k (show 0 ≤ ‖κ y‖ * (3 ^ η * H y ^ η) * ‖w t‖ * nd (X y) ^ (2 * (σ' - σ)) *
      nd t ^ (2 * (-(((n : ℂ) - m) / 2)).re) by positivity)
    linear_combination this + (‖κ y‖ * (3 ^ η * H y ^ η) * ‖w t‖ * ‖W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb (h.trans n.le_succ) t * em (X y))‖) * e
  · rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (D.a p _ hp hδ)
theorem fin2 (D : Dat h w P α' η q ρ ν X κ H) (ρ0 : 0 ≤ ρ) {σ' r : ℝ} (hr : ρ + n * |2 * σ' - 1| ≤ r) :
    Integrable (fun y => ‖κ y * ab (dt (X y)) (-1 / 2)‖ * (nd (X y) * nd (X y)) ^ σ' * (3 * H y) ^ (-r)) ν := by
  have md : Measurable fun y => nd (X y) := continuous_normDet.measurable.comp D.mX
  refine (D.c.const_mul ((n.factorial : ℝ) ^ |2 * σ' - 1|)).mono' (((D.mκ.mul ((ab_cont _).measurable.comp D.mX)).norm.mul
    ((md.mul md).pow_const _)).mul ((D.mH.const_mul 3).pow_const _)).aestronglyMeasurable (.of_forall fun y => ?_)
  obtain ⟨H1, H2⟩ := D.h1 y
  have p := normDet_pos₂ (X y); have p' := hM_pos (X y)
  have r0 : 0 ≤ (n : ℝ) * |2 * σ' - 1| := by positivity
  have e : (nd (X y))⁻¹ * (nd (X y) * nd (X y)) ^ σ' = nd (X y) ^ (2 * σ' - 1) := by
    rw [← Real.rpow_neg_one, Real.mul_rpow p.le p.le, ← Real.rpow_add p, ← Real.rpow_add p]; congr 1; ring
  rw [Real.norm_of_nonneg (by positivity), norm_mul, norm_absDet_pow_neg_half, mul_assoc ‖κ y‖, e, mul_left_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  calc _ ≤ (n.factorial : ℝ) ^ |2 * σ' - 1| * H y ^ (n * |2 * σ' - 1|) * H y ^ (-r) :=
        mul_le_mul ((nd_rpow_le_factorial_mul_hM _ _).trans (by gcongr)) (Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith))
          (by positivity) (by positivity)
    _ ≤ _ := by
        rw [mul_assoc, ← Real.rpow_add (by linarith)]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le H1 (by linarith)) (by positivity)
end
end FontaineMazurTheory.Z.PaddedIntegralBounds
namespace FontaineMazurTheory.Z
open AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections ArchimedeanWhittakerTheory.GaugeTorusIntegral PaddedIntegralBounds
theorem paddingTheorem_of_iwasawa (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) : PaddingTheorem := fun 𝕜 _ C m d => by
  obtain ⟨γ, γ0, h⟩ := ind hI C m d
  set n : ℝ := ((m + d : ℕ) : ℝ) with hn
  have n0 : 0 ≤ n := by positivity
  refine ⟨γ + 2 * n + 2 * (n + 6), by positivity, fun α α' η u W w Φ a0 a0' η0 h0 hu hW hw => ?_⟩
  have t1 := mul_nonneg γ0 η0.le; have t2 := mul_nonneg n0 η0.le
  obtain ⟨h1, hP, Y, _, ν, X, κ, H, ρ, ρ0, ρ1, D⟩ := h w α' η u Φ (fun i => (u i).2.re - (n + 6) * η) hw a0' η0.le (by linarith) fun i hi => by
    have : ((m + i : ℕ) : ℝ) * η ≤ n * η := mul_le_mul_of_nonneg_right (by rw [hn]; exact_mod_cast (by omega)) η0.le
    have := hu i
    constructor <;> linarith
  have q0 := a0'.trans h1.le
  have md : Measurable fun y => nd (X y) := continuous_normDet.measurable.comp D.mX
  have s0 : 0 ≤ ∑ j ∈ Finset.range d, ‖(u j).2‖ := by positivity
  refine ⟨hol D hP.cont hW a0 a0' q0, Y, inferInstance, ν, fun y => GodementSections.em (X y), fun y => κ y * ab (dt (X y)) (-1 / 2),
    fun y => nd (X y) * nd (X y), fun y => 3 * H y, ρ + n * (1 + 2 * (α + α' + η)), D.sf, GaugeIntegrability₃.em_cont.measurable.comp D.mX,
    D.mκ.mul ((ab_cont _).measurable.comp D.mX), md.mul md, D.mH.const_mul 3, by positivity, ?_,
    fun y => ⟨mul_pos (normDet_pos₂ _) (normDet_pos₂ _), by linarith [(D.h1 y).1], by linarith [matrixHeight_embed_le (X y), (D.h1 y).2]⟩,
    fun s hs _ => zetaIntegral_eq_integral_translates D hW a0 a0' q0 s hs, fun σ σ' h2 h3 h4 => ?_⟩
  · have : 0 ≤ α + α' + η := by positivity
    nlinarith [mul_nonneg γ0 this, mul_nonneg n0 this, mul_nonneg n0 s0]
  · obtain ⟨h5, h6⟩ := abs_le.1 h4
    refine ⟨fin1 D hW a0 a0' q0 h2 (abs_le.2 ⟨by linarith, by linarith⟩), fin2 D ρ0 ?_⟩
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) n0)
end FontaineMazurTheory.Z
namespace FontaineMazurTheory.Z.PaddedIntegralBounds
end FontaineMazurTheory.Z.PaddedIntegralBounds
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped ENNReal Matrix.Norms.Operator
noncomputable section
namespace FontaineMazurTheory.Z.GaugeComparison
open ArchimedeanWhittakerTheory.GodementSections AutomorphicRepresentationsGL LocalHarmonicAnalysis.Lr Real ArchimedeanWhittakerTheory.GaugeIntegrability₃
open CyclicBaseChange.I.GaugeIntegrability (emb_eq part2a)
variable {𝕜 : Type} [RCLike 𝕜] {m d n : ℕ}
theorem op_le (x : Matrix (Fin n) (Fin n) 𝕜) : ‖x‖ ≤ ∑ i, ∑ j, ‖x i j‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h : (Finset.univ.sup fun i => ∑ j, ‖x i j‖₊) ≤ ∑ i, ∑ j, ‖x i j‖₊ :=
    Finset.sup_le fun i _ => Finset.single_le_sum (f := fun i => ∑ j, ‖x i j‖₊) (fun _ _ => by positivity) (Finset.mem_univ i)
  simpa only [NNReal.coe_sum, coe_nnnorm] using NNReal.coe_le_coe.2 h
theorem hM_ge (x : G 𝕜 n) : 1 ≤ hM x := by
  unfold hM
  have a := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg (x.val i j)
  have b := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => norm_nonneg ((x⁻¹).val i j)
  linarith
theorem Bd_le (x : G 𝕜 n) : ArchimedeanWhittakerTheory.Jac.Bd x ≤ ((1 + (n : ℝ)) * hM x) ^ n := by
  show ((1 + (n : ℝ)) * (1 + ‖x.val‖ + ‖(x⁻¹).val‖)) ^ n ≤ _
  have := op_le x.val
  have := op_le (x⁻¹).val
  have h : 1 + ‖x.val‖ + ‖(x⁻¹).val‖ ≤ hM x := by unfold hM; linarith
  have : 0 ≤ ‖x.val‖ := norm_nonneg _
  have : 0 ≤ ‖(x⁻¹).val‖ := norm_nonneg _
  gcongr
theorem gt1 (β : ℝ) (N : ℕ) (hβ : 0 ≤ β) : ∃ (C : ℝ) (r : ℕ), ∀ g x : G 𝕜 n, gg β N (g * x) ≤ C * hM x ^ r * gg β N g := by
  set A : ℝ := ∑ a : Fin n, (|dk 𝕜 * (rhoB n a).re| + dk 𝕜 * β) with hA
  set M : ℕ := ⌈A⌉₊ + 2 * N * Fintype.card (NP n) with hMM
  refine ⟨(((1 + (n : ℝ)) ^ n) ^ 2) ^ M, 2 * n * M, fun g x => ?_⟩
  have B1 : 1 ≤ ArchimedeanWhittakerTheory.Jac.Bd x := ArchimedeanWhittakerTheory.Jac.Bd_ge x
  have T1 : 1 ≤ ArchimedeanWhittakerTheory.Jac.Bd x ^ 2 := one_le_pow₀ B1
  have T0 : 0 < ArchimedeanWhittakerTheory.Jac.Bd x ^ 2 := by linarith
  refine (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_le_of_iwasawaDiagonal_comparable N T1 hβ (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.dI_mul_le_Bd_sq_mul g x) (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.dI_le_Bd_sq_mul_dI_mul g x)).trans
    (mul_le_mul_of_nonneg_right ?_ (gauge_nonneg_gl₂ _ _ _))
  have e1 : (∏ a : Fin n, (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ |dk 𝕜 * (rhoB n a).re| * (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ (dk 𝕜 * β)) = (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ A := by
    rw [hA, Real.rpow_sum_of_pos T0]
    exact Finset.prod_congr rfl fun a _ => (Real.rpow_add T0 _ _).symm
  have e2 : (∏ p : NP n, ((ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ 2) ^ N) = (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ (2 * N * Fintype.card (NP n)) := by
    rw [Finset.prod_const, Finset.card_univ, ← pow_mul, ← pow_mul]
    congr 1; ring
  rw [e1, e2]
  have e3 : (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ A ≤ (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ ⌈A⌉₊ := by
    have := Real.rpow_le_rpow_of_exponent_le T1 (Nat.le_ceil A)
    rwa [Real.rpow_natCast] at this
  have e4 : ArchimedeanWhittakerTheory.Jac.Bd x ^ 2 ≤ ((1 + (n : ℝ)) ^ n) ^ 2 * hM x ^ (2 * n) := by
    have := pow_le_pow_left₀ (by linarith) (Bd_le x) 2
    refine this.trans (le_of_eq ?_)
    rw [mul_pow, mul_pow]; ring
  calc _ ≤ (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ ⌈A⌉₊ * (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ (2 * N * Fintype.card (NP n)) := by gcongr
    _ = (ArchimedeanWhittakerTheory.Jac.Bd x ^ 2) ^ M := by rw [hMM, pow_add]
    _ ≤ (((1 + (n : ℝ)) ^ n) ^ 2 * hM x ^ (2 * n)) ^ M := pow_le_pow_left₀ T0.le e4 _
    _ = _ := by rw [mul_pow, ← pow_mul (hM x)]
theorem _root_.FontaineMazurTheory.Z.gt2 : GT2 := fun 𝕜 _ => by
  refine ⟨fun n β N hβ => gt1 β N hβ, fun m n h β β' σ hβ hβ' hσ => ?_⟩
  obtain ⟨D, rfl⟩ := Nat.exists_eq_add_of_lt h
  set N := ⌈2 * (dk 𝕜 : ℝ) * σ⌉₊ with hN
  have hN' : Fin m → 2 * (dk 𝕜 : ℝ) * σ ≤ N := fun _ => Nat.le_ceil _
  have a := part2a (𝕜 := 𝕜) (d := D + 1) (by omega) β β' σ hβ hβ' hσ hN'
  refine ⟨N, a.congr (.of_forall fun t => ?_)⟩
  simp only
  rw [emb_eq (d := D + 1) h.le t]
  congr 3
  push_cast; ring
end FontaineMazurTheory.Z.GaugeComparison
end
end
theorem FontaineMazurTheory.Z.paddingTheorem_holds : FontaineMazurTheory.Z.PaddingTheorem := FontaineMazurTheory.Z.paddingTheorem_of_iwasawa (by open ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.GodementSections in exact iwasawaMeasureFormula_holds)
