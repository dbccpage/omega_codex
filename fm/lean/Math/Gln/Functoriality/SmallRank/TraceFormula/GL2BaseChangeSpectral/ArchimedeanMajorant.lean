import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeSpectral.Statement
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.LFunctions.DedekindConjecture.PureTensorDivisibility
import Gln.Functoriality.SmallRank.Parts.Part04
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.JacquetIntegralsInCone
import Gln.Functoriality.SmallRank.RealGroups.JacquetIntegrals.FourierInjectivity
import Gln.Functoriality.SmallRank.RealGroups.GodementSections.IwasawaIntegral
import Gln.Functoriality.SmallRank.RealGroups.UnitaryExponents.ArchimedeanPlace
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
open AutomorphicRepresentationsGL (RP CP chC)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector IsSec lr adI)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
open DedekindConjecture (zI)
open DedekindConjecture.PureTensorZetaConvergence (Hab)
open ArchimedeanWhittakerTheory.GodementSections (gg dt νS)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
abbrev ComplexGeneralLinear (n : ℕ) := LocalHarmonicAnalysis.Lr.G ℂ n
theorem empty_case [IsTotallyComplex K] : IsEmpty (RP K) :=
  ⟨fun w => InfinitePlace.not_isReal_iff_isComplex.2 (IsTotallyComplex.isComplex w.1) w.2⟩
def LocalArchimedeanMajorant (ε : ℝ) (N : ℕ) (σ : ℝ) (g : ComplexGeneralLinear n) : ℝ :=
  gg ε N g * gg ε 0 g * ((1 + ‖ArchimedeanWhittakerTheory.GodementSections.lr g‖) ^ N)⁻¹ * ‖dt g‖ ^ (2 * σ)
theorem Mj_nonneg₃ (ε N σ) (g : ComplexGeneralLinear n) : 0 ≤ LocalArchimedeanMajorant ε N σ g := by
  have := ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_nonneg_gl₃ ε N g
  have := ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_nonneg_gl₃ ε 0 g
  unfold LocalArchimedeanMajorant; positivity
theorem norm_det_pos₃ (g : ComplexGeneralLinear n) : 0 < ‖dt g‖ := norm_pos_iff.2 g.det_ne_zero
theorem continuous_Mj (ε N σ) : Continuous (LocalArchimedeanMajorant ε N σ : ComplexGeneralLinear n → ℝ) := by
  unfold LocalArchimedeanMajorant
  have c : Continuous fun g : ComplexGeneralLinear n => ‖dt g‖ := (Continuous.matrix_det Units.continuous_val).norm
  refine (((ArchimedeanWhittakerTheory.GaugeIntegrability₃.continuous_gauge_gl ε N).mul (ArchimedeanWhittakerTheory.GaugeIntegrability₃.continuous_gauge_gl ε 0)).mul ?_).mul (c.rpow_const fun g => .inl (norm_det_pos₃ g).ne')
  exact ((continuous_const.add ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.lr_c.norm).pow N).inv₀ fun g =>
    (pow_pos (add_pos_of_pos_of_nonneg one_pos (norm_nonneg _)) N).ne'
theorem Mj_mul_left_of_uniT (ε N σ) {u : ComplexGeneralLinear n} (hu : SymplecticTransfer.UniT u) (g : ComplexGeneralLinear n) : LocalArchimedeanMajorant ε N σ (u * g) = LocalArchimedeanMajorant ε N σ g := by
  have e : dt (u * g) = dt g := ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.glDet_unipotent_mul hu g
  simp only [LocalArchimedeanMajorant, ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_unipotent_mul _ _ hu, ArchimedeanWhittakerTheory.GodementSections.EuclideanFourierIntegrals.lr_uni hu, e]
theorem exists_integrable_Mj {σ : ℝ} (hσ : 0 < σ) : ∃ (ε : ℝ) (N : ℕ), 0 < ε ∧ Integrable (LocalArchimedeanMajorant ε N σ : ComplexGeneralLinear n → ℝ) (νS ℂ n) := by
  obtain ⟨N, -, i⟩ := (ArchimedeanWhittakerTheory.GodementSections.gauge_integrable_of_iwasawaMeasureFormula ArchimedeanWhittakerTheory.GodementSections.iwasawaMeasureFormula_holds ℂ n (σ / 4) (σ / 4) σ (by linarith) (by linarith)).1 (by linarith)
  refine ⟨σ / 4, N, by linarith, i.congr (.of_forall fun g => ?_)⟩
  simp only [LocalArchimedeanMajorant, LocalHarmonicAnalysis.Lr.dk, Complex.finrank_real_complex]
  norm_num
theorem lr_le (hn : 0 < n) (h : ArchimedeanGL₃ K n) (v : CP K) : ‖ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v)‖ ≤ ‖RankinSelbergTheory.inf (lr (K := K) (h, 1))‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  have e : ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v) i = (RankinSelbergTheory.inf (lr (K := K) (h, 1)) i).2 v := by
    rw [ArchimedeanWhittakerTheory.GaugeIntegrability₃.lr_ap (h.2 v) ⟨n - 1, by omega⟩ (by simp; omega) i]
    exact (RankinSelbergTheory.H.lr_w v hn ((h, 1) : G K n) i).symm
  rw [e]
  exact ((norm_le_pi_norm _ v).trans (norm_snd_le _)).trans (norm_le_pi_norm _ i)
theorem P_bd (hn : 0 < n) (P : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (N : ℕ) : ∃ D : ℝ, 0 ≤ D ∧ ∀ h : ArchimedeanGL₃ K n,
    ‖P (RankinSelbergTheory.inf (lr (K := K) (h, 1)))‖ ≤ D * ∏ v : CP K, ((1 + ‖ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v)‖) ^ N)⁻¹ := by
  obtain ⟨C, C0, hC⟩ := DedekindConjecture.PureTensorZetaConvergence.schwartz_polynomial_decay_bound P (N * Fintype.card (CP K))
  refine ⟨C, C0, fun h => ?_⟩
  set x := RankinSelbergTheory.inf (lr (K := K) (h, 1)) with hx
  have p : ∀ v : CP K, (0 : ℝ) < (1 + ‖ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v)‖) ^ N := fun v => by
    have := norm_nonneg (ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v)); positivity
  have q : (0 : ℝ) < ∏ v : CP K, (1 + ‖ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v)‖) ^ N := Finset.prod_pos fun v _ => p v
  have l : ∏ v : CP K, (1 + ‖ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v)‖) ^ N ≤ (1 + ‖x‖) ^ (N * Fintype.card (CP K)) := by
    rw [pow_mul]
    calc _ ≤ ∏ v : CP K, (1 + ‖x‖) ^ N := Finset.prod_le_prod₀ (fun v _ => (p v).le) fun v _ => by
          have := norm_nonneg (ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v))
          have := lr_le hn h v
          gcongr
      _ = _ := by simp
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ q]
  exact (mul_le_mul_of_nonneg_left l (norm_nonneg _)).trans (by rw [mul_comm]; exact hC x)
theorem int_σ [IsTotallyComplex K] (hn : 0 < n) {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) {w w' : ArchimedeanGL₃ K n → ℂ}
    (cw : Continuous w) (cw' : Continuous w') (gw : Gd w) (gw' : Gd w') (P : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun h => ‖w h‖ * ‖w' h‖ * ‖P (RankinSelbergTheory.inf (lr (K := K) (h, 1)))‖ * adI h ^ σ) ν := by
  have := empty_case (K := K)
  obtain ⟨ε, N, hε, hi⟩ := exists_integrable_Mj (n := n) hσ
  obtain ⟨c, hc⟩ := ArchimedeanWhittakerTheory.ArchimedeanLocalIntegrands.QuotientMeasureComparison.asmMe ArchimedeanWhittakerTheory.GodementSections.iwasawaMeasureFormula_holds K n ν hν
  have key := (hc (fun _ _ => 1) (fun _ g => ((LocalArchimedeanMajorant ε N σ g : ℝ) : ℂ))
    (fun v => (isEmptyElim v : _))
    (fun v => ⟨Complex.continuous_ofReal.comp (continuous_Mj ε N σ), fun u hu g => by rw [Mj_mul_left_of_uniT _ _ _ hu]⟩)).2
    (fun v => (isEmptyElim v : _)) (fun v => hi.ofReal)
  obtain ⟨C, hC⟩ := gw ε hε N
  obtain ⟨C', hC'⟩ := gw' ε hε 0
  obtain ⟨D, D0, hD⟩ := P_bd hn P N
  have cA : Continuous fun h : ArchimedeanGL₃ K n => ‖w h‖ * ‖w' h‖ * ‖P (RankinSelbergTheory.inf (lr (K := K) (h, 1)))‖ * adI h ^ σ :=
    ((cw.norm.mul cw'.norm).mul (P.continuous.comp DedekindConjecture.PureTensorZetaConvergence.inf_lr_cont).norm).mul
      (RankinSelbergTheory.LocalIntegrandEulerProduct.continuous_archimedeanAbsDet₂.rpow_const fun x => .inl (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos x).ne')
  refine (key.norm.const_mul (|C| * |C'| * D)).mono' cA.aestronglyMeasurable (.of_forall fun h => ?_)
  have p := fun v : CP K => Mj_nonneg₃ ε N σ (h.2 v)
  have e : ‖(∏ w : RP K, (1 : ℂ)) * ∏ w : CP K, ((LocalArchimedeanMajorant ε N σ (h.2 w) : ℝ) : ℂ)‖ =
      (∏ v : CP K, gg ε N (h.2 v)) * (∏ v : CP K, gg ε 0 (h.2 v)) * (∏ v : CP K, ((1 + ‖ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v)‖) ^ N)⁻¹) * adI h ^ σ := by
    have a : adI h ^ σ = ∏ v : CP K, ‖dt (h.2 v)‖ ^ (2 * σ) := by
      rw [RankinSelbergTheory.ArchimedeanUnfolding₂.archimedeanAbsDet_eq_prod_complex, ← Real.finsetProd_rpow _ _ fun v _ => by positivity]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [Real.rpow_mul (norm_nonneg _), Real.rpow_two]
      rfl
    rw [a, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    simp only [Finset.prod_const_one, one_mul, norm_prod, Complex.norm_real]
    exact Finset.prod_congr rfl fun v _ => Real.norm_of_nonneg (p v)
  have g1 : 0 ≤ ∏ v : CP K, gg ε N (h.2 v) := Finset.prod_nonneg fun v _ => ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _
  have g2 : 0 ≤ ∏ v : CP K, gg ε 0 (h.2 v) := Finset.prod_nonneg fun v _ => ArchimedeanWhittakerTheory.SchwartzFiniteDifferences.gauge_nonneg_gl₃ _ _ _
  have g3 : 0 ≤ ∏ v : CP K, ((1 + ‖ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v)‖) ^ N)⁻¹ := Finset.prod_nonneg fun v _ => by
    have := norm_nonneg (ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v)); positivity
  have a0 : 0 ≤ adI h ^ σ := by have := RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos h; positivity
  rw [Real.norm_of_nonneg (by positivity), e]
  have b1 := (hC h).trans (mul_le_mul_of_nonneg_right (le_abs_self C) g1)
  have b2 := (hC' h).trans (mul_le_mul_of_nonneg_right (le_abs_self C') g2)
  calc _ ≤ (|C| * ∏ v : CP K, gg ε N (h.2 v)) * (|C'| * ∏ v : CP K, gg ε 0 (h.2 v)) *
        (D * ∏ v : CP K, ((1 + ‖ArchimedeanWhittakerTheory.GodementSections.lr (h.2 v)‖) ^ N)⁻¹) * adI h ^ σ := by
        gcongr
        exact hD h
    _ = _ := by ring
theorem int_Hab [IsTotallyComplex K] (hn : 0 < n) {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) {w w' : ArchimedeanGL₃ K n → ℂ}
    (cw : Continuous w) (cw' : Continuous w') (gw : Gd w) (gw' : Gd w') (P : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : Integrable (Hab w w' P a b) ν := by
  refine ((int_σ hn hν cw cw' gw gw' P ha).add (int_σ hn hν cw cw' gw gw' P hb)).congr (.of_forall fun h => ?_)
  simp only [Hab, Pi.add_apply]; ring
end CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ENNReal
open AutomorphicRepresentationsGL (RP CP chC)
open RankinSelbergTheory (G ArchimedeanGL₃ ArchimedeanRowVector IsSec lr adI)
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
open DedekindConjecture (zI)
open DedekindConjecture.PureTensorZetaConvergence (Hab Hab_cont norm_zetaIntegrand_le_of_mem_strip)
open ArchimedeanWhittakerTheory.GodementSections (gg dt νS)
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
def ArchimedeanDetTwist (l : CP K → ℤ) (t : CP K → ℝ) (h : ArchimedeanGL₃ K n) : ℂ := ∏ v, chC (l v) (t v * Complex.I) (h.2 v).val.det
theorem continuous_Xt (l : CP K → ℤ) (t : CP K → ℝ) : Continuous (ArchimedeanDetTwist l t : ArchimedeanGL₃ K n → ℂ) :=
  continuous_finsetProd _ fun v _ => (CyclicBaseChange.I.NRAISp.parts_lemma61 (l v) (t v * Complex.I)).comp ((continuous_apply v).comp continuous_snd)
theorem norm_Xt_eq_one (l : CP K → ℤ) (t : CP K → ℝ) (h : ArchimedeanGL₃ K n) : ‖ArchimedeanDetTwist l t h‖ = 1 := by
  simp only [ArchimedeanDetTwist, norm_prod]
  refine Finset.prod_eq_one fun v _ => ?_
  rw [LocalHarmonicAnalysis.Lr.Z.chC_norm _ _ (h.2 v).det_ne_zero]
  simp
theorem continuous_Xt_parameter (l : CP K → ℤ) (h : ArchimedeanGL₃ K n) : Continuous fun t : CP K → ℝ => ArchimedeanDetTwist l t h := by
  refine continuous_finsetProd _ fun v _ => ?_
  have hz : (h.2 v).val.det ≠ 0 := (h.2 v).det_ne_zero
  have p : ((‖(h.2 v).val.det‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hz
  unfold chC
  refine continuous_const.mul (Continuous.const_cpow ?_ (.inl p))
  fun_prop
theorem continuous_zI {w w' : ArchimedeanGL₃ K n → ℂ} (cw : Continuous w) (cw' : Continuous w') {P : ArchimedeanRowVector K (Fin n) → ℂ} (cP : Continuous P) (s : ℂ) :
    Continuous (zI w w' P s) :=
  (cw.mul cw').mul ((cP.comp DedekindConjecture.PureTensorZetaConvergence.inf_lr_cont).mul (RankinSelbergTheory.LocalIntegrandEulerProduct.cpow_cont s))
theorem G_le (w w' : ArchimedeanGL₃ K n → ℂ) (P : ArchimedeanRowVector K (Fin n) → ℂ) (l t) {a b : ℝ} {s : ℂ} (ha : a ≤ s.re) (hb : s.re ≤ b) (h : ArchimedeanGL₃ K n) :
    ‖zI w w' P s h * ArchimedeanDetTwist l t h‖ ≤ Hab w w' P a b h := by
  rw [norm_mul, norm_Xt_eq_one, mul_one]; exact norm_zetaIntegrand_le_of_mem_strip w w' P ha hb h
theorem twistedArchimedeanZetaIntegral_eq_integral (ν : Measure (ArchimedeanGL₃ K n)) (w w' : ArchimedeanGL₃ K n → ℂ) (P : ArchimedeanRowVector K (Fin n) → ℂ) (l t) (s : ℂ) :
    TwistedArchimedeanZetaIntegral ν w w' P l t s = ∫ h, zI w w' P s h * ArchimedeanDetTwist l t h ∂ν := rfl
theorem hol [IsTotallyComplex K] (hn : 0 < n) {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) {w w' : ArchimedeanGL₃ K n → ℂ}
    (cw : Continuous w) (cw' : Continuous w') (gw : Gd w) (gw' : Gd w') (P : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (l t) :
    Hol (TwistedArchimedeanZetaIntegral ν w w' P l t) := by
  refine ⟨?_, fun a b ha => ?_⟩
  · refine RankinSelbergTheory.holo_int (isOpen_lt continuous_const Complex.continuous_re) (fun x s _ => ?_) (fun s _ => ?_) (fun s₀ hs => ?_)
    · have p : ((adI x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (RankinSelbergTheory.LocalIntegrandEulerProduct.archimedeanAbsDet_pos x).ne'
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold zI
      exact (((differentiableAt_id.const_cpow (.inl p)).const_mul _).const_mul _).mul_const _
    · exact ((continuous_zI cw cw' P.continuous s).mul (continuous_Xt l t)).aestronglyMeasurable
    · have h0 : 0 < s₀.re := hs
      refine ⟨Hab w w' P (s₀.re / 2) (s₀.re + 1), int_Hab hn hν cw cw' gw gw' P (by linarith) (by linarith),
        {s | s₀.re / 2 < s.re ∧ s.re < s₀.re + 1}, ?_, .of_forall fun x s hs' => G_le w w' P l t hs'.1.le hs'.2.le x⟩
      exact ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)).mem_nhds ⟨show s₀.re / 2 < s₀.re by linarith, show s₀.re < s₀.re + 1 by linarith⟩
  · have hb : 0 < max a b := lt_of_lt_of_le ha (le_max_left _ _)
    refine ⟨∫ h, Hab w w' P a (max a b) h ∂ν, 0, fun s h1 h2 => ?_⟩
    simp only [pow_zero, mul_one]
    exact norm_integral_le_of_norm_le (int_Hab hn hν cw cw' gw gw' P ha hb)
      (.of_forall fun h => G_le w w' P l t h1 (h2.trans (le_max_right _ _)) h)
theorem cont_t [IsTotallyComplex K] (hn : 0 < n) {ν : Measure (ArchimedeanGL₃ K n)} (hν : IsSec ν) {w w' : ArchimedeanGL₃ K n → ℂ}
    (cw : Continuous w) (cw' : Continuous w') (gw : Gd w) (gw' : Gd w') (P : SchwartzMap (ArchimedeanRowVector K (Fin n)) ℂ) (l) {s : ℂ} (hs : 0 < s.re) :
    Continuous fun t => TwistedArchimedeanZetaIntegral ν w w' P l t s := by
  refine continuous_of_dominated (bound := Hab w w' P s.re s.re) (fun t => ?_) (fun t => .of_forall fun h => ?_)
    (int_Hab hn hν cw cw' gw gw' P hs hs) (.of_forall fun h => ?_)
  · exact ((continuous_zI cw cw' P.continuous s).mul (continuous_Xt l t)).aestronglyMeasurable
  · exact G_le w w' P l t le_rfl le_rfl h
  · exact continuous_const.mul (continuous_Xt_parameter l h)
end CyclicBaseChange.E.S.ArchimedeanIntegralMajorant
end
end
