import Gln.Functoriality.SmallRank.LFunctions.ArchimedeanRankinSelberg.IntegralRepresentationProducts
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanTemperedness.TateFactorOrders
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I.IntegralRepresentationProducts
variable {n m : ℕ}
section
open ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
theorem one_le_height₃ (x : Gc n) : 1 ≤ hM x := by
  unfold hM
  have a : 0 ≤ ∑ i, ∑ j, ‖x.val i j‖ := by positivity
  have b : 0 ≤ ∑ i, ∑ j, ‖x⁻¹.val i j‖ := by positivity
  linarith
theorem measurable_majorant_translate₂ (hI : IwasawaMeasureFormula) (h : m ≤ n) {W : Fn n} {w : Fn m} (cW : Continuous W) (cw : Continuous w) (σ : ℝ) :
    Measurable fun x : Gc n => SM' h σ (rt x W) w := by
  have := (hI ℂ m).1
  unfold SM'
  have c : Continuous (fun p : Gc n × Gc m => rt p.1 W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h p.2) * w p.2 * ab (dt p.2) ((σ : ℂ) - ((n : ℂ) - m) / 2)) :=
    ((cW.comp (((RankinSelbergTheory.PoleAnalysis.emb_cont' h).comp continuous_snd).mul continuous_fst)).mul (cw.comp continuous_snd)).mul
      ((ArchimedeanWhittakerTheory.GaugeTorusIntegral.ab_cont _).comp continuous_snd)
  exact Measurable.lintegral_prod_right' (f := fun p : Gc n × Gc m => ‖rt p.1 W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h p.2) * w p.2 * ab (dt p.2) ((σ : ℂ) - ((n : ℂ) - m) / 2)‖ₑ)
    c.measurable.enorm
theorem ab_e (t : Gc m) (z : ℂ) : ‖ab (dt t) z‖ₑ = ENNReal.ofReal (‖dt t‖ ^ (LocalHarmonicAnalysis.Lr.dk ℂ * z.re)) := by
  rw [← ofReal_norm, ArchimedeanWhittakerTheory.GaugeTorusIntegral.ab_norm (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.glDet_ne_zero₃ t)]
theorem enorm_zetaIntegral_le_majorant (h : m ≤ n) (s : ℂ) (W : Fn n) (w : Fn m) : ‖PsiM h s W w‖ₑ ≤ SM' h s.re W w := by
  unfold PsiM SM'
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun t => ?_)
  rw [enorm_mul, enorm_mul _ (ab _ _), ab_e, ab_e]
  simp
theorem majorant_log_convex (h : m ≤ n) {W : Fn n} {w : Fn m} (cW : Continuous W) (cw : Continuous w) {a b σ p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hpq : p + q = 1) (hσ : σ = p * a + q * b) : SM' h σ W w ≤ SM' h a W w ^ p * SM' h b W w ^ q := by
  have c : ∀ x : ℝ, Continuous (fun t : Gc m => W (LocalHarmonicAnalysis.MirabolicRankinSelberg.emb h t) * w t * ab (dt t) ((x : ℂ) - ((n : ℂ) - m) / 2)) := fun x =>
    ((cW.comp (RankinSelbergTheory.PoleAnalysis.emb_cont' h)).mul cw).mul (ArchimedeanWhittakerTheory.GaugeTorusIntegral.ab_cont _)
  refine lc (c a).measurable.enorm (c b).measurable.enorm hp hq hpq fun t => ?_
  rw [enorm_mul _ (ab _ _), enorm_mul _ (ab _ _), enorm_mul _ (ab _ _), ENNReal.mul_rpow_of_nonneg _ _ hp, ENNReal.mul_rpow_of_nonneg _ _ hq,
    mul_mul_mul_comm, ← ENNReal.rpow_add_of_nonneg _ _ hp hq, hpq, ENNReal.rpow_one, ab_e, ab_e, ab_e]
  have d0 : 0 < ‖dt t‖ := norm_pos_iff.2 (ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.glDet_ne_zero₃ t)
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos d0 _), ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos d0 _),
    ← ENNReal.ofReal_mul (by positivity), ← Real.rpow_mul d0.le, ← Real.rpow_mul d0.le, ← Real.rpow_add d0]
  refine le_of_eq ?_
  congr 3
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.div_ofNat_re, Complex.natCast_re]
  rw [hσ]
  linear_combination ((LocalHarmonicAnalysis.Lr.dk ℂ : ℝ) * (((n : ℝ) - m) / 2)) * hpq
end
theorem exists_convex_combination_of_le_of_le {a b σ : ℝ} (h1 : a ≤ σ) (h2 : σ ≤ b) : ∃ p q : ℝ, 0 ≤ p ∧ 0 ≤ q ∧ p + q = 1 ∧ σ = p * a + q * b := by
  rcases eq_or_lt_of_le (h1.trans h2) with e | e
  · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp; linarith⟩
  · have : 0 < b - a := by linarith
    refine ⟨(b - σ) / (b - a), (σ - a) / (b - a), div_nonneg (by linarith) this.le, div_nonneg (by linarith) this.le, ?_, ?_⟩
    · field_simp; ring
    · field_simp; ring
theorem enorm_finset_prod {ι : Type} (T : Finset ι) (f : ι → ℂ) : ‖∏ i ∈ T, f i‖ₑ = ∏ i ∈ T, ‖f i‖ₑ := by
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih => rw [Finset.prod_insert hi, Finset.prod_insert hi, enorm_mul, ih]
theorem smallExponents_of_abs_re_le {z : Fin n → ℂ} (h : ∀ i, |(z i).re| ≤ 1 / 4) : Sm (1 / 4) (rl z) n :=
  ⟨by norm_num, by norm_num, fun a ha => by simp only [rl, dif_pos ha]; exact h _⟩
section
open AutomorphicRepresentationsGL hiding WBC ev
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement BaseChangeAndInduction AutomorphicTensorProduct AutomorphicTensorProduct.Sl DirichletSeriesPositivity
open NumberField
theorem exists_induction_data_parameters {k : Type} [Field k] [NumberField k] [IsTotallyComplex k] (π : Cusp k (Fin n)) :
    ∃ l z, RankinSelbergTheory.Ind π 0 0 l z ∧ ∀ w, π.parC w = Finset.univ.val.map fun i => (l w i, z w i) := by
  choose A _ hA hM using fun w => (((LocalHarmonicAnalysis.locAll.2.1 k n π).2 w).1 _).2 rfl
  have e : IsEmpty (RP k) := ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
  exact ⟨fun w i => (A w i).1, fun w i => (A w i).2, ⟨fun w => isEmptyElim w, fun w => ⟨_, le_rfl, AutomorphicRepresentationsGL.Loc.isGK_span_prin, hM w⟩⟩,
    fun w => by rw [hA]⟩
end
end CyclicBaseChange.I.IntegralRepresentationProducts
end
end
section
open Matrix MeasureTheory Filter Topology Set
open scoped Classical ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.I
open IntegralRepresentationProducts ArchimedeanWhittakerTheory.GodementSections
open SymplecticTransfer (rt)
open AutomorphicRepresentationsGL (CP)
theorem IntegralRepresentationProducts.ord_fin {f J L G : ℂ → ℂ} {c : ℂ} (c0 : c ≠ 0) (df : Differentiable ℂ f) (dL : Differentiable ℂ L) (dG : Differentiable ℂ G)
    (nG : G (1 / 2) ≠ 0) {ε η : ℝ} (ε0 : 0 < ε) (η0 : 0 < η) (dJ : DifferentiableOn ℂ J (Metric.ball (1 / 2 + 2 * ε : ℂ) (3 * ε)))
    (e : ∀ s : ℂ, 1 / 2 < s.re → s.re ≤ 1 / 2 + η → J s * L s = c * f s * G s) :
    analyticOrderAt L (1 / 2) ≤ analyticOrderAt f (1 / 2) := by
  have oB := Metric.isOpen_ball (x := (1 / 2 + 2 * ε : ℂ)) (ε := 3 * ε)
  have hB : (1 / 2 : ℂ) ∈ Metric.ball (1 / 2 + 2 * ε : ℂ) (3 * ε) := by
    rw [Metric.mem_ball, dist_eq_norm, show (1 / 2 : ℂ) - (1 / 2 + 2 * ε) = ((-(2 * ε) : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    linarith
  have aJ : AnalyticOnNhd ℂ J _ := dJ.analyticOnNhd oB
  have t0 : 0 < min ε η / 2 := by have := lt_min ε0 η0; linarith
  generalize ht : min ε η / 2 = t at t0
  have t1 : t < ε := by have := min_le_left ε η; linarith
  have t2 : t < η := by have := min_le_right ε η; linarith
  have zr : (((1 / 2 + t : ℝ)) : ℂ).re = 1 / 2 + t := Complex.ofReal_re _
  have hz : (((1 / 2 + t : ℝ)) : ℂ) ∈ Metric.ball (1 / 2 + 2 * ε : ℂ) (3 * ε) := by
    rw [Metric.mem_ball, dist_eq_norm, show (((1 / 2 + t : ℝ)) : ℂ) - (1 / 2 + 2 * ε) = ((t - 2 * ε : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  have aL : AnalyticOnNhd ℂ L (Metric.ball (1 / 2 + 2 * ε : ℂ) (3 * ε)) := fun z _ => dL.analyticAt z
  have aR : AnalyticOnNhd ℂ (fun s => c * f s * G s) (Metric.ball (1 / 2 + 2 * ε : ℂ) (3 * ε)) := fun z _ =>
    ((df.const_mul c).mul dG).analyticAt z
  have ev : (fun s => J s * L s) =ᶠ[𝓝 (((1 / 2 + t : ℝ)) : ℂ)] fun s => c * f s * G s := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (1 / 2 : ℝ) < (((1 / 2 + t : ℝ)) : ℂ).re by rw [zr]; linarith),
      (isOpen_lt Complex.continuous_re continuous_const).mem_nhds
        (show (((1 / 2 + t : ℝ)) : ℂ).re < 1 / 2 + η by rw [zr]; linarith)] with s h1 h2
    exact e s h1 h2.le
  have eq := (aJ.mul aL).eqOn_of_preconnected_of_eventuallyEq aR (convex_ball _ _).isPreconnected hz ev
  have ev2 : (J * L) =ᶠ[𝓝 (1 / 2 : ℂ)] (((fun _ => c) * f) * G) := by
    filter_upwards [oB.mem_nhds hB] with s hs using eq hs
  have a1 := aJ _ hB
  have a2 := dL.analyticAt (1 / 2 : ℂ)
  have a3 := df.analyticAt (1 / 2 : ℂ)
  have a4 := dG.analyticAt (1 / 2 : ℂ)
  have a5 : AnalyticAt ℂ (fun _ : ℂ => c) (1 / 2) := analyticAt_const
  have o := analyticOrderAt_congr ev2
  rw [analyticOrderAt_mul a1 a2, analyticOrderAt_mul (a5.mul a3) a4, analyticOrderAt_mul a5 a3, a4.analyticOrderAt_eq_zero.2 nG,
    a5.analyticOrderAt_eq_zero.2 c0, add_zero, zero_add] at o
  rw [← o]
  exact le_add_self
theorem trueZ_of (hI : ArchimedeanWhittakerTheory.GodementSections.IwasawaMeasureFormula) (hP : PGF) (hB : SB) (hL : Loc) (hD : PadL) (hT : TC) (hK : Link) (hG : GlobalIntegralForTranslates) : CyclicBaseChange.FinitePartVanishesToPoleOrder := by
  intro k _ _ n m a π f hm hmn ua uπ hb hf
  obtain ⟨d, rfl⟩ : ∃ d, n = m + d + 1 := ⟨n - m - 1, by omega⟩
  obtain ⟨l, z, ia, pa⟩ := exists_induction_data_parameters a
  obtain ⟨l', z', iπ, pπ⟩ := exists_induction_data_parameters π
  have sA : ∀ v, Sm (1 / 4) (rl (z v)) (m + d + 1) := fun v => smallExponents_of_abs_re_le fun i =>
    (hb v).1 (l v i, z v i) (by rw [pa]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _))
  have sP : ∀ v, Sm (1 / 4) (rl (z' v)) m := fun v => smallExponents_of_abs_re_le fun i =>
    (hb v).2 (l' v i, z' v i) (by rw [pπ]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _))
  choose W w Φ G hW hw dG nG eG using fun v => place (m := m) (d := d) (l := rl (l v)) (l' := rl (l' v)) hI hP hB hL hD (sA v) (sP v)
  have fW := hK k (m + d + 1) a 0 0 l z true (1 / 4) (by omega) ua ia sA W hW
  have fw := hK k m π 0 0 l' z' false (1 / 4) hm uπ iπ sP w hw
  have hWh : ∀ v, WhittakerWithSharpGauge true (1 / 4) (W v).2 := fun v => (hB true _ _ (1 / 4) _ (sA v) (W v) (hW v)).2.1
  have hwh : ∀ v, WhittakerWithSharpGauge false (1 / 4) (w v).2 := fun v => (hB false _ _ (1 / 4) _ (sP v) (w v) (hw v)).2.1
  have hlt : m < m + d + 1 := by omega
  obtain ⟨I, c, C, r, c0, mI, hx⟩ := hG k (m + d + 1) m hlt a π f (1 / 4) (1 / 4) (fun v => (W v).2) (fun v => (w v).2) hm ua uπ hf
    (by norm_num) (by norm_num) (fun v => ⟨hWh v, hwh v⟩) fW fw
  let Pf : CP k → ℂ → ℂ := fun v s => AdjacentRankRankinSelbergIntegral s (W v).2 (pad uu (w v).2 (fun j => Φ v j) d)
  let Qf : CP k → ℂ → Gc (m + d + 1) → ℂ := fun v s x => PsiM hlt.le s (rt x (W v).2) (w v).2
  let Rf : CP k → ℝ → Gc (m + d + 1) → ℝ≥0∞ := fun v σ x => SM' hlt.le σ (rt x (W v).2) (w v).2
  have Bd : ∀ v, Pd (Pf v) (Qf v) (Rf v) hM := fun v => (hD m d uu (W v).2 (w v).2 (Φ v) strictMono_uu uu0 (exponentBound_lt_one_half d) (hWh v) (hwh v)).2
  have cR : ∀ v σ, Measurable (Rf v σ) := fun v σ => measurable_majorant_translate₂ hI hlt.le (hWh v).cont (hwh v).cont σ
  obtain ⟨Y, mY, ν, X, κ, D, H, η, ρ', sf, mX, mκ, mD, mH, e0, r0, pp, aa, bb⟩ :=
    productRepr_all (1 : Gc (m + d + 1)) Finset.univ (h := fun _ => hM) (fun _ x => one_le_height₃ x) cR Bd
  obtain ⟨_, _, _, _, df, _⟩ := id hf
  obtain ⟨M, hM'⟩ := (isCompact_closedBall (0 : ℂ) 2).exists_bound_of_continuousOn (f := f) df.continuous.continuousOn
  let Kc : ℝ≥0∞ := ENNReal.ofReal (‖c‖ * |M|)
  have hCn : 0 ≤ C := by
    have h0 := (norm_nonneg _).trans ((hx fun _ => 1).2.1 0 (by simp))
    have hp : 0 < (∏ v : CP k, hM (1 : Gc (m + d + 1))) ^ r := pow_pos (Finset.prod_pos fun _ _ => one_pos.trans_le (one_le_height₃ _)) r
    exact (mul_nonneg_iff_of_pos_right hp).1 h0
  have cont' : ∀ (v : CP k) (x : Gc (m + d + 1)), Continuous (rt x (W v).2) := fun v x => (hWh v).cont.comp (continuous_id.mul continuous_const)
  have Hy : ∀ y, 0 < D y ∧ 1 ≤ H y ∧ Differentiable ℂ (I (X y)) ∧ (∀ s : ℂ, ‖s‖ ≤ 2 → ‖I (X y) s‖ ≤ C * H y ^ r) ∧
      ∀ (a' b' : ℝ) (s : ℂ), 1 / 2 < a' → a' ≤ s.re → s.re ≤ b' → b' ≤ 1 / 2 + η → ‖s‖ ≤ 2 →
        ‖I (X y) s‖ₑ ≤ Kc * (∏ v, Rf v a' (X y v)) + Kc * ∏ v, Rf v b' (X y v) := by
    intro y
    refine ⟨(pp y).1, (pp y).2.1, (hx (X y)).1, fun s hs => ?_, fun a' b' s ha hs hs' hb' hn => ?_⟩
    · refine ((hx (X y)).2.1 s hs).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ?_ (pp y).2.2 r) hCn)
      exact Finset.prod_nonneg fun _ _ => zero_le_one.trans (one_le_height₃ _)
    have e := (hx (X y)).2.2 s (by norm_num; linarith)
    obtain ⟨p, q, hp, hq, hpq, hσ⟩ := exists_convex_combination_of_le_of_le hs hs'
    have l1 : ∏ v, Rf v s.re (X y v) ≤ ∏ v, Rf v a' (X y v) + ∏ v, Rf v b' (X y v) :=
      prod_lc Finset.univ hp hq hpq fun v _ => majorant_log_convex hlt.le (cont' v _) (hwh v).cont hp hq hpq hσ
    have l2 : ‖∏ v, PsiM hlt.le s (rt (X y v) (W v).2) (w v).2‖ₑ ≤ ∏ v, Rf v s.re (X y v) := by
      rw [enorm_finset_prod]
      exact Finset.prod_le_prod' fun v _ => enorm_zetaIntegral_le_majorant _ _ _ _
    have l3 : ‖c‖ₑ * ‖f s‖ₑ ≤ Kc := by
      rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _)]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
      exact (hM' s (by simpa using hn)).trans (le_abs_self _)
    rw [e, enorm_mul, enorm_mul, ← mul_add]
    exact mul_le_mul' l3 (l2.trans l1)
  have Hi : ∀ σ σ' : ℝ, 1 / 2 < σ → σ ≤ 1 / 2 + η → |σ' - 1 / 2| ≤ η →
      ∫⁻ y, ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * (Kc * ∏ v, Rf v σ (X y v)) ∂ν < ∞ ∧
      Integrable (fun y => ‖κ y‖ * D y ^ σ' * H y ^ (-ρ')) ν := by
    intro σ σ' h1 h2 h3
    refine ⟨?_, (bb σ σ' h1 h2 h3).2⟩
    have fin := (bb σ σ' h1 h2 h3).1
    have e : (fun y => ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * (Kc * ∏ v, Rf v σ (X y v))) =
        fun y => Kc * (ENNReal.ofReal (‖κ y‖ * D y ^ σ' * H y ^ η) * ∏ v, Rf v σ (X y v)) := funext fun y => mul_left_comm _ _ _
    simp only [e]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top fin
  have T := hT Y ν κ D H (fun y s => I (X y) s) (fun σ y => Kc * ∏ v, Rf v σ (X y v)) η ρ' C r mκ mD mH
    (fun σ => (Finset.measurable_prod _ fun v _ => (cR v σ).comp (mX v)).const_mul _)
    (fun s => (mI s).comp (CompatibilityTheory.measurable_pi_lambda _ mX)) e0 r0 Hy Hi
  obtain ⟨ε, ε0, dJ, -⟩ := T
  have dLv : ∀ v, Differentiable ℂ (iL (rl (l v)) (rl (z v)) (m + d + 1) (lP m (rl (l' v))) (μP m (rl (z' v))) (m + d)) := fun v => differentiable_inv_archimedean_LFactor _ _ _ _ _ _
  have dLp : Differentiable ℂ fun s => ∏ v, iL (rl (l v)) (rl (z v)) (m + d + 1) (lP m (rl (l' v))) (μP m (rl (z' v))) (m + d) s :=
    Differentiable.fun_finsetProd fun v _ => dLv v
  have dGp : Differentiable ℂ fun s => ∏ v, G v s := Differentiable.fun_finsetProd fun v _ => dG v
  have key := IntegralRepresentationProducts.ord_fin (G := fun s => ∏ v, G v s) c0 df dLp dGp (Finset.prod_ne_zero_iff.2 fun v _ => nG v) ε0 e0 dJ fun s h1 h2 => by
    have e1 : (∫ y, κ y * (D y : ℂ) ^ s * I (X y) s ∂ν) = c * f s * ∏ v, Pf v s := by
      rw [aa s h1 h2, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun y => ?_)
      simp only []
      rw [(hx (X y)).2.2 s (by norm_num; linarith)]
      ring
    rw [e1, Finset.prod_congr rfl fun v _ => eG v s h1, Finset.prod_mul_distrib]
    ring
  refine le_trans ?_ key
  refine le_trans ?_ (ord_prod Finset.univ fun v _ => (dLv v).analyticAt _).2
  rw [Nat.cast_sum]
  refine Finset.sum_le_sum fun v _ => ?_
  rw [pa, pπ]
  exact count_le_analyticOrderAt_invArchL (l v) (z v) (l' v) (z' v) d
end CyclicBaseChange.I
end
end
