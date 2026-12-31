import Gln.Functoriality.SmallRank.TraceFormula.GL2BaseChangeGeometric.ProductFunctions
import Gln.Functoriality.SmallRank.HarmonicAnalysis.FiniteOrderFactorisation.SmoothConvolution
import Gln.Functoriality.SmallRank.RealGroups.EulerPoincareKernels.ParametricIntegrals
import Gln.Functoriality.SmallRank.Adeles.GeneralLinearGroup.Basic
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace GeneralProductFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)

open SimpleTraceFormula.Soft (ArchimedeanEntrySpace ent)
open SimpleTraceFormula (SmI)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
def ArchimedeanAbsDetSq (X : ArchimedeanEntrySpace K k) : ℝ := (∏ w, ((of (X.1 w)).det) ^ 2) * ∏ w, (‖(of (X.2 w)).det‖ ^ 2) ^ 2
theorem contDiff_Dq : ContDiff ℝ ∞ (ArchimedeanAbsDetSq (K := K) (k := k)) := by
  refine ContDiff.mul (contDiff_prod fun w _ => ?_) (contDiff_prod fun w _ => ?_)
  · exact (AutomorphicRepresentationsGL.Loc.contDiff_det_of_entries (𝕜 := ℝ) fun a b => by simp only [of_apply]; fun_prop).pow 2
  · exact ((AutomorphicRepresentationsGL.Loc.contDiff_det_of_entries (𝕜 := ℂ) fun a b => by simp only [of_apply]; fun_prop).norm_sq ℝ).pow 2
theorem Dq_ent_eq_adI_sq (g : ArchimedeanGL₃ K k) : ArchimedeanAbsDetSq (ent g) = adI g ^ 2 := by
  simp only [ArchimedeanAbsDetSq, ent, adI, ad, abI, adelicDet]
  simp [mul_pow, Finset.prod_pow]
  rw [← Finset.abs_prod, sq_abs]; rfl
def tau (κ : ℝ → ℂ) (t : ℝ) : ℂ := if 0 < t then κ (Real.log t / 2) else 0
theorem tau_smooth {κ : ℝ → ℂ} (h : ContDiff ℝ ∞ κ) (c : HasCompactSupport κ) : ContDiff ℝ ∞ (tau κ) := by
  obtain ⟨R, hR⟩ := c.isCompact.isBounded.subset_closedBall 0
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  by_cases t0 : 0 < t
  · have : ContDiffAt ℝ ∞ (fun s => κ (Real.log s / 2)) t :=
      h.contDiffAt.comp t ((Real.contDiffAt_log.2 t0.ne').div_const 2)
    exact this.congr_of_eventuallyEq ((lt_mem_nhds t0).mono fun s hs => if_pos hs)
  · have : ∀ᶠ s in 𝓝 t, s < Real.exp (-2 * (|R| + 1)) := gt_mem_nhds ((not_lt.1 t0).trans_lt (Real.exp_pos _))
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (this.mono fun s hs => ?_)
    show tau κ s = 0
    unfold tau
    split_ifs with s0
    · refine image_eq_zero_of_notMem_tsupport fun m => ?_
      have := hR m
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
      have l : Real.log s < -2 * (|R| + 1) := (Real.log_lt_iff_lt_exp s0).2 hs
      have a := abs_le.1 (this.trans (le_abs_self R))
      linarith [a.1]
    · rfl
theorem ent_sc (r : ℝ) (g : ArchimedeanGL₃ K k) : ent ((scA (aI r) : G K k).1 * g) = Real.exp r • ent g := by
  ext <;> simp [ent, scA, aI]
theorem archimedeanAbsDet_scalar_mul (r : ℝ) (g : ArchimedeanGL₃ K k) : adI ((scA (aI r) : G K k).1 * g) = Real.exp (RankinSelbergTheory.nd K (Fin k) * r) * adI g := by
  have : (((scA (aI r) : G K k).1 * g, 1) : G K k) = scA (aI r) * (g, 1) :=
    Prod.ext rfl (by simp [scA, aI])
  rw [adI, this, RankinSelbergTheory.ad_mul, RankinSelbergTheory.ad_a]; rfl
theorem tau_ent (κ : ℝ → ℂ) (g : ArchimedeanGL₃ K k) : tau κ (ArchimedeanAbsDetSq (ent g)) = κ (Real.log (adI g)) := by
  have p : 0 < adI g := RankinSelbergTheory.ad_pos _
  rw [Dq_ent_eq_adI_sq, tau, if_pos (by positivity), Real.log_pow]
  congr 1; push_cast; ring
theorem continuous_archimedeanAbsDet : Continuous (adI : ArchimedeanGL₃ K k → ℝ) :=
  RankinSelbergTheory.ad_cont.comp (continuous_id.prodMk continuous_const)
theorem sc_cont : Continuous fun r : ℝ => (scA (aI r) : G K k).1 :=
  continuous_fst.comp (AutomorphicRepresentationsGL.continuous_adelicScalar.comp AutomorphicRepresentationsGL.continuous_archimedeanScalarIdele)
theorem sc_inv (r : ℝ) (g : ArchimedeanGL₃ K k) : (scA (aI (-r)) : G K k).1 * ((scA (aI r) : G K k).1 * g) = g := by
  rw [← mul_assoc, ← Prod.fst_mul, ← AutomorphicRepresentationsGL.adelicScalar_mul, ← AutomorphicRepresentationsGL.archimedeanScalarIdele_add]; simp [AutomorphicRepresentationsGL.archimedeanScalarIdele_zero, AutomorphicRepresentationsGL.adelicScalar_one]
theorem smoothAtInfinity_of_rank_zero (hk : k = 0) (a : ArchimedeanGL₃ K k → ℂ) : SmI a := by
  subst hk
  have : Subsingleton (ArchimedeanGL₃ K 0) := inferInstance
  refine ⟨HasCompactSupport.of_compactSpace _, fun _ => a 1, contDiff_const, fun g => by rw [Subsingleton.elim g 1]⟩
theorem smooth_compactSupport_integral_mul_comp_log_det (hk : 0 < k) {φ : ArchimedeanGL₃ K k → ℂ} (hφ : SmI φ) (cφ : Continuous φ) {κ : ℝ → ℂ} (h1 : ContDiff ℝ ∞ κ)
    (h2 : HasCompactSupport κ) : SmI fun g => (∫ r : ℝ, φ ((scA (aI r) : G K k).1 * g)) * κ (Real.log (adI g)) := by
  obtain ⟨hc, Φ, hΦ, e⟩ := hφ
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have nd0 : 0 < RankinSelbergTheory.nd K (Fin k) := RankinSelbergTheory.archimedeanDimension_pos
  obtain ⟨c₁, hc₁⟩ := hc.isCompact.exists_bound_of_continuousOn
    (f := fun g : ArchimedeanGL₃ K k => Real.log (adI g)) (continuous_archimedeanAbsDet.log fun g => (RankinSelbergTheory.ad_pos _).ne').continuousOn
  obtain ⟨c₂, hc₂⟩ := h2.isCompact.isBounded.subset_closedBall 0
  let T : ℝ := (|c₁| + |c₂|) / RankinSelbergTheory.nd K (Fin k)
  have hT : ∀ g r, φ ((scA (aI r) : G K k).1 * g) ≠ 0 → κ (Real.log (adI g)) ≠ 0 → r ∈ Set.Icc (-T) T := fun g r a b => by
    have a' := hc₁ _ (subset_tsupport _ a)
    have b' := hc₂ (subset_tsupport _ b)
    rw [Metric.mem_closedBall, dist_zero_right] at b'
    have p : adI g ≠ 0 := (RankinSelbergTheory.ad_pos _).ne'
    rw [archimedeanAbsDet_scalar_mul, Real.log_mul (Real.exp_pos _).ne' p, Real.log_exp] at a'
    rw [Real.norm_eq_abs] at a' b'
    have u := abs_le.1 (a'.trans (le_abs_self _))
    have w := abs_le.1 (b'.trans (le_abs_self _))
    refine ⟨?_, ?_⟩
    · rw [neg_le, show T = (|c₁| + |c₂|) / RankinSelbergTheory.nd K (Fin k) from rfl, le_div_iff₀ nd0]; linarith [u.1, u.2, w.1, w.2, le_abs_self c₁, le_abs_self c₂]
    · rw [show T = (|c₁| + |c₂|) / RankinSelbergTheory.nd K (Fin k) from rfl, le_div_iff₀ nd0]; linarith [u.1, u.2, w.1, w.2, le_abs_self c₁, le_abs_self c₂]
  have cont : Continuous fun p : ℝ × ArchimedeanGL₃ K k => (scA (aI (-p.1)) : G K k).1 * p.2 :=
    (sc_cont.comp continuous_fst.neg).mul continuous_snd
  refine ⟨HasCompactSupport.intro (K := (fun p : ℝ × ArchimedeanGL₃ K k => (scA (aI (-p.1)) : G K k).1 * p.2) '' (Set.Icc (-T) T ×ˢ tsupport φ))
    ((isCompact_Icc.prod hc.isCompact).image cont) fun g hg => ?_,
    fun X => (∫ r in Set.Icc (-T) T, Φ (Real.exp r • X)) * tau κ (ArchimedeanAbsDetSq X), ?_, fun g => ?_⟩
  · by_contra c
    have c1 : κ (Real.log (adI g)) ≠ 0 := right_ne_zero_of_mul c
    have c2 := left_ne_zero_of_mul c
    have : ∃ r, φ ((scA (aI r) : G K k).1 * g) ≠ 0 := by
      by_contra n; push Not at n
      exact c2 (by simp [n])
    obtain ⟨r, hr⟩ := this
    exact hg ⟨(r, _), ⟨hT g r hr c1, subset_tsupport _ hr⟩, sc_inv r g⟩
  · exact (UnitaryBaseChange.contDiff_infty_parametric_setIntegral (volume : Measure ℝ) isCompact_Icc continuous_id (Θ := fun p : ArchimedeanEntrySpace K k × ℝ => Φ (Real.exp p.2 • p.1))
      (hΦ.comp ((Real.contDiff_exp.comp contDiff_snd).smul contDiff_fst))).mul ((tau_smooth h1 h2).comp contDiff_Dq)
  · show _ = (∫ r in Set.Icc (-T) T, Φ (Real.exp r • ent g)) * tau κ (ArchimedeanAbsDetSq (ent g))
    rw [tau_ent]
    beta_reduce
    by_cases c : κ (Real.log (adI g)) = 0
    · simp [c]
    congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Set.Icc (-T) T) fun r hr => by_contra fun n => hr (hT g r n c)]
    refine integral_congr_ae (.of_forall fun r => ?_)
    show φ _ = Φ _
    rw [e, ← ent_sc]; rfl
theorem smI_alp_cv_cv {ν : Measure (ArchimedeanGL₃ K k)} (hν : ν.IsHaarMeasure) {h₁ h₂ h₃ : ArchimedeanGL₃ K k → ℂ} (s₁ : SmI h₁) (s₂ : SmI h₂) (s₃ : SmI h₃) {κ : ℝ → ℂ}
    (c : ContDiff ℝ ∞ κ ∧ HasCompactSupport κ) : SmI (splitCentreAverage₂ ν (SimpleTraceFormula.cv ν h₁ h₂) (SimpleTraceFormula.cv ν h₁ h₃) κ) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · exact smoothAtInfinity_of_rank_zero hk _
  have sf := SimpleTraceFormula.soft K k
  have := sf.lgI
  have := sf.uhI ν hν
  have c₁ := (sf.smoothInverse _ s₁).1
  have a2 : SmI (SimpleTraceFormula.cv ν h₁ h₂) := UnitaryWhittaker.R.FiniteOrderFactorisation.smI_convolution sf c₁ s₁.1 s₂
  have a3 : SmI (SimpleTraceFormula.cv ν h₁ h₃) := UnitaryWhittaker.R.FiniteOrderFactorisation.smI_convolution sf c₁ s₁.1 s₃
  have a4 : SmI (SimpleTraceFormula.adj (SimpleTraceFormula.cv ν h₁ h₃)) := (sf.smoothInverse _ a3).2.1
  have a5 : SmI (SimpleTraceFormula.cv ν (SimpleTraceFormula.cv ν h₁ h₂) (SimpleTraceFormula.adj (SimpleTraceFormula.cv ν h₁ h₃))) := UnitaryWhittaker.R.FiniteOrderFactorisation.smI_convolution sf (sf.smoothInverse _ a2).1 a2.1 a4
  exact smooth_compactSupport_integral_mul_comp_log_det hk a5 (sf.smoothInverse _ a5).1 c.1 c.2
theorem smoothArchimedean_comp_inv {a : ArchimedeanGL₃ K k → ℂ} (h : SmI a) : SmI fun g => a g⁻¹ := by
  have sf := SimpleTraceFormula.soft K k
  have h1 := (sf.smoothInverse _ h).2.1
  obtain ⟨hc, Φ, hΦ, e⟩ := h1
  have : (fun g => a g⁻¹) = (fun z => conj z) ∘ (fun x => conj (a x⁻¹)) := by funext g; simp
  refine ⟨this ▸ hc.comp_left (by simp), fun p => conj (Φ p), Complex.conjCLE.contDiff.comp hΦ, fun g => ?_⟩
  show a g⁻¹ = conj (Φ _)
  rw [← e g, Complex.conj_conj]
end GeneralProductFunction
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace GeneralProductFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)

open SimpleTraceFormula.Soft (ArchimedeanEntrySpace ent)
open SimpleTraceFormula (SmI)
section gen
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
def DerivativesBoundedByWeight (m : ℕ) (C : ℝ) (w : E → ℝ) (f : E → ℂ) : Prop := ∀ i ≤ m, ∀ a, ‖iteratedFDeriv ℝ i f a‖ ≤ C * w a
theorem DerivativesBoundedByWeight.mul {m : ℕ} {C C' : ℝ} {w w' : E → ℝ} {f g : E → ℂ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : DerivativesBoundedByWeight m C w f) (h' : DerivativesBoundedByWeight m C' w' g)
    (c : 0 ≤ C) (c' : 0 ≤ C') (p : ∀ a, 0 ≤ w a) (p' : ∀ a, 0 ≤ w' a) :
    DerivativesBoundedByWeight m (2 ^ m * C * C') (fun a => w a * w' a) (fun a => f a * g a) := fun i hi a => by
  have := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := i) (N := ∞) hf hg a (by exact_mod_cast le_top)
  refine this.trans ?_
  have s : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * ‖iteratedFDeriv ℝ j f a‖ * ‖iteratedFDeriv ℝ (i - j) g a‖ ≤
      ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) * (C * w a) * (C' * w' a) := Finset.sum_le_sum fun j hj => by
    have j1 : j ≤ i := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h j (j1.trans hi) a) (by positivity)) (h' (i - j) ((Nat.sub_le _ _).trans hi) a) (norm_nonneg _)
      (mul_nonneg (by positivity) (mul_nonneg c (p a)))
  refine s.trans ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul]
  have e : ∑ j ∈ Finset.range (i + 1), (i.choose j : ℝ) = 2 ^ i := by exact_mod_cast Nat.sum_range_choose i
  rw [e]
  have : (2 : ℝ) ^ i ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) hi
  have q : 0 ≤ C * w a * (C' * w' a) := mul_nonneg (mul_nonneg c (p a)) (mul_nonneg c' (p' a))
  calc _ = 2 ^ i * (C * w a * (C' * w' a)) := by ring
    _ ≤ 2 ^ m * (C * w a * (C' * w' a)) := mul_le_mul_of_nonneg_right this q
    _ = _ := by ring
theorem comp_le (f : SchwartzMap F ℂ) (T : E →L[ℝ] F) (i : ℕ) (a : E) :
    ‖iteratedFDeriv ℝ i (fun x => f (T x)) a‖ ≤ ‖iteratedFDeriv ℝ i f (T a)‖ * ‖T‖ ^ i := by
  have := T.iteratedFDeriv_comp_right (f := f) (n := ∞) f.smooth' a (i := i) (by exact_mod_cast le_top)
  have e : (fun x => f (T x)) = f ∘ T := rfl
  rw [e, this]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp
theorem schwartz_iteratedFDeriv_le (f : SchwartzMap F ℂ) (i N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x, ‖iteratedFDeriv ℝ i f x‖ ≤ C * ((1 + ‖x‖) ^ N)⁻¹ := by
  refine ⟨2 ^ N * ((Finset.Iic (N, i)).sup (schwartzSeminormFamily ℝ F ℂ)) f, by positivity, fun x => ?_⟩
  have := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℝ) (m := (N, i)) (k := N) (n := i) le_rfl le_rfl f x
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
  exact this
theorem fam_bd (f : SchwartzMap F ℂ) (m N : ℕ) {τ ρ : ℝ} (t0 : 0 ≤ τ) (r0 : 0 ≤ ρ) : ∃ C, 0 ≤ C ∧ ∀ (T : E →L[ℝ] F) (n : E → ℝ),
    ‖T‖ ≤ τ → (∀ a, 0 ≤ n a) → (∀ a, n a ≤ ρ * ‖T a‖) → DerivativesBoundedByWeight m C (fun a => ((1 + n a) ^ N)⁻¹) (fun x => f (T x)) := by
  choose c c0 hc using fun i => schwartz_iteratedFDeriv_le f i N
  have s0 : 0 ≤ ∑ i ∈ Finset.range (m + 1), c i := Finset.sum_nonneg fun i _ => c0 i
  refine ⟨(∑ i ∈ Finset.range (m + 1), c i) * (1 + τ) ^ m * (1 + ρ) ^ N, by positivity, fun T n hT n0 hn i hi a => ?_⟩
  have l1 := comp_le f T i a
  have l2 := hc i (T a)
  have ci : c i ≤ ∑ i ∈ Finset.range (m + 1), c i :=
    Finset.single_le_sum (fun j _ => c0 j) (Finset.mem_range.2 (Nat.lt_succ_iff.2 hi))
  have l3 : ‖T‖ ^ i ≤ (1 + τ) ^ m :=
    (pow_le_pow_left₀ (norm_nonneg _) (hT.trans (by linarith)) i).trans (pow_le_pow_right₀ (by linarith) hi)
  have l4 : 1 + n a ≤ (1 + ρ) * (1 + ‖T a‖) := by
    have := hn a
    nlinarith [norm_nonneg (T a)]
  have l5 : ((1 + ‖T a‖) ^ N)⁻¹ ≤ (1 + ρ) ^ N * ((1 + n a) ^ N)⁻¹ := by
    have p1 : 0 < (1 + ‖T a‖) ^ N := by positivity
    have p2 : 0 < (1 + n a) ^ N := pow_pos (by linarith [n0 a]) _
    rw [← div_eq_mul_inv, inv_le_comm₀ p1 (by positivity), inv_div, div_le_iff₀ (by positivity), ← mul_pow, mul_comm]
    exact pow_le_pow_left₀ (by linarith [n0 a]) l4 N
  have w0 : 0 ≤ ((1 + n a) ^ N)⁻¹ := inv_nonneg.2 (pow_nonneg (by linarith [n0 a]) _)
  calc _ ≤ ‖iteratedFDeriv ℝ i f (T a)‖ * ‖T‖ ^ i := l1
    _ ≤ (c i * ((1 + ‖T a‖) ^ N)⁻¹) * (1 + τ) ^ m := mul_le_mul l2 l3 (by positivity) (mul_nonneg (c0 i) (by positivity))
    _ ≤ ((∑ i ∈ Finset.range (m + 1), c i) * ((1 + ρ) ^ N * ((1 + n a) ^ N)⁻¹)) * (1 + τ) ^ m :=
      mul_le_mul_of_nonneg_right (mul_le_mul ci l5 (by positivity) s0) (by positivity)
    _ = _ := by ring
end gen
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
def RgL (B : ArchimedeanGL₃ K k) : ArchimedeanEntrySpace K k →L[ℝ] ArchimedeanEntrySpace K k := LinearMap.toContinuousLinearMap
  { toFun := fun X => (fun w i j => ∑ l, X.1 w i l * (B.1 w).val l j, fun w i j => ∑ l, X.2 w i l * (B.2 w).val l j)
    map_add' := fun X Y => by
      ext <;> simp [add_mul, Finset.sum_add_distrib]
    map_smul' := fun c X => by
      ext <;> simp [Finset.mul_sum, mul_assoc] }
theorem rightMulEntries_apply (B : ArchimedeanGL₃ K k) (X : ArchimedeanEntrySpace K k) : RgL B X = (fun w i j => ∑ l, X.1 w i l * (B.1 w).val l j, fun w i j => ∑ l, X.2 w i l * (B.2 w).val l j) := rfl
theorem rightMulEntries_ent (B g : ArchimedeanGL₃ K k) : RgL B (ent g) = ent (g * B) := by
  rw [rightMulEntries_apply]
  ext <;> simp [ent, Matrix.mul_apply]
theorem rightMulEntries_inv_cancel (B : ArchimedeanGL₃ K k) (X : ArchimedeanEntrySpace K k) : RgL B⁻¹ (RgL B X) = X := by
  simp only [rightMulEntries_apply]
  refine Prod.ext (funext fun w => funext fun i => funext fun j => ?_) (funext fun w => funext fun i => funext fun j => ?_)
  · have := congrFun (congrFun (show (of (X.1 w) * (B.1 w).val) * ((B.1 w)⁻¹).val = of (X.1 w) by
      rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]) i) j
    simpa [Matrix.mul_apply] using this
  · have := congrFun (congrFun (show (of (X.2 w) * (B.2 w).val) * ((B.2 w)⁻¹).val = of (X.2 w) by
      rw [Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]) i) j
    simpa [Matrix.mul_apply] using this
theorem continuous_rightMulEntries : Continuous (RgL (K := K) (k := k)) := by
  refine continuous_clm_apply.2 fun X => ?_
  simp only [rightMulEntries_apply]
  refine Continuous.prodMk (continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_)
    (continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_)
  · exact continuous_finset_sum _ fun l _ => continuous_const.mul ((SymplecticTransfer.gl_entry_cont l j).comp
      ((continuous_apply w).comp continuous_fst))
  · exact continuous_finset_sum _ fun l _ => continuous_const.mul ((SymplecticTransfer.gl_entry_cont l j).comp
      ((continuous_apply w).comp continuous_snd))
def MvL (B : ArchimedeanGL₃ K k) : ArchimedeanRowVector K (Fin k) →L[ℝ] ArchimedeanRowVector K (Fin k) := LinearMap.toContinuousLinearMap
  { toFun := fun y i => (fun w => ∑ j, (B.1 w).val i j * (y j).1 w, fun w => ∑ j, (B.2 w).val i j * (y j).2 w)
    map_add' := fun X Y => by
      ext <;> simp [mul_add, Finset.sum_add_distrib]
    map_smul' := fun c X => by
      ext <;> simp [Finset.mul_sum, mul_left_comm] }
theorem mulVecArchimedean_apply (B : ArchimedeanGL₃ K k) (y : ArchimedeanRowVector K (Fin k)) : MvL B y = fun i => (fun w => ∑ j, (B.1 w).val i j * (y j).1 w, fun w => ∑ j, (B.2 w).val i j * (y j).2 w) := rfl
theorem mulVecArchimedean_inv_cancel (B : ArchimedeanGL₃ K k) (y : ArchimedeanRowVector K (Fin k)) : MvL B (MvL B⁻¹ y) = y := by
  simp only [mulVecArchimedean_apply]
  refine funext fun i => Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · have := congrFun (show (B.1 w).val *ᵥ (((B.1 w)⁻¹).val *ᵥ fun j => (y j).1 w) = fun j => (y j).1 w by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]) i
    simpa [Matrix.mulVec, dotProduct] using this
  · have := congrFun (show (B.2 w).val *ᵥ (((B.2 w)⁻¹).val *ᵥ fun j => (y j).2 w) = fun j => (y j).2 w by
      rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]) i
    simpa [Matrix.mulVec, dotProduct] using this
theorem continuous_mulVecArchimedean : Continuous (MvL (K := K) (k := k)) := by
  refine continuous_clm_apply.2 fun X => ?_
  simp only [mulVecArchimedean_apply]
  refine continuous_pi fun i => Continuous.prodMk (continuous_pi fun w => ?_) (continuous_pi fun w => ?_)
  · exact continuous_finset_sum _ fun l _ => ((SymplecticTransfer.gl_entry_cont i l).comp
      ((continuous_apply w).comp continuous_fst)).mul continuous_const
  · exact continuous_finset_sum _ fun l _ => ((SymplecticTransfer.gl_entry_cont i l).comp
      ((continuous_apply w).comp continuous_snd)).mul continuous_const
def ce : ArchimedeanRowVector K (MatrixRowColumnIndex k) →L[ℝ] ArchimedeanEntrySpace K k := LinearMap.toContinuousLinearMap
  { toFun := fun a => (fun w i j => (a (.inl (i, j))).1 w, fun w i j => (a (.inl (i, j))).2 w)
    map_add' := fun X Y => by ext <;> simp
    map_smul' := fun c X => by ext <;> simp }
theorem ce_eq_components (a : ArchimedeanRowVector K (MatrixRowColumnIndex k)) : ce a = (fun w i j => (a (.inl (i, j))).1 w, fun w i j => (a (.inl (i, j))).2 w) := rfl
def pr (f : Fin k → MatrixRowColumnIndex k) : ArchimedeanRowVector K (MatrixRowColumnIndex k) →L[ℝ] ArchimedeanRowVector K (Fin k) := LinearMap.toContinuousLinearMap
  { toFun := fun a i => a (f i)
    map_add' := fun X Y => by ext <;> simp
    map_smul' := fun c X => by ext <;> simp }
theorem coordinateProjection_apply (f : Fin k → MatrixRowColumnIndex k) (a : ArchimedeanRowVector K (MatrixRowColumnIndex k)) (i) : pr f a i = a (f i) := rfl
abbrev p2 : ArchimedeanRowVector K (MatrixRowColumnIndex k) →L[ℝ] ArchimedeanRowVector K (Fin k) := pr fun i => .inr (.inl i)
abbrev p3 : ArchimedeanRowVector K (MatrixRowColumnIndex k) →L[ℝ] ArchimedeanRowVector K (Fin k) := pr fun i => .inr (.inr i)
theorem norm_entry_le_norm_matrixEntries (a : ArchimedeanRowVector K (MatrixRowColumnIndex k)) (i j) : ‖a (.inl (i, j))‖ ≤ ‖ce a‖ := by
  refine max_le ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_
    exact ((norm_le_pi_norm ((ce a).1 w i) j).trans ((norm_le_pi_norm ((ce a).1 w) i).trans (norm_le_pi_norm (ce a).1 w))).trans (norm_fst_le _)
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun w => ?_
    exact ((norm_le_pi_norm ((ce a).2 w i) j).trans ((norm_le_pi_norm ((ce a).2 w) i).trans (norm_le_pi_norm (ce a).2 w))).trans (norm_snd_le _)
theorem norm_split (a : ArchimedeanRowVector K (MatrixRowColumnIndex k)) : ‖a‖ ≤ ‖ce a‖ + ‖p2 a‖ + ‖p3 a‖ := by
  have n1 := norm_nonneg (ce a)
  have n2 := norm_nonneg (p2 a)
  have n3 := norm_nonneg (p3 a)
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun q => ?_
  rcases q with ⟨i, j⟩ | i | i
  · linarith [norm_entry_le_norm_matrixEntries a i j]
  · linarith [norm_le_pi_norm (p2 a) i, show ‖p2 a i‖ = ‖a (.inr (.inl i))‖ from rfl]
  · linarith [norm_le_pi_norm (p3 a) i, show ‖p3 a i‖ = ‖a (.inr (.inr i))‖ from rfl]
end GeneralProductFunction
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace GeneralProductFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)

open SimpleTraceFormula.Soft (ArchimedeanEntrySpace ent)
open SimpleTraceFormula (SmI)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
def T1 (B : ArchimedeanGL₃ K k) : ArchimedeanRowVector K (MatrixRowColumnIndex k) →L[ℝ] ArchimedeanEntrySpace K k := (RgL B).comp ce
def T3 (B : ArchimedeanGL₃ K k) : ArchimedeanRowVector K (MatrixRowColumnIndex k) →L[ℝ] ArchimedeanRowVector K (Fin k) := (MvL B⁻¹).comp p3
def ArchimedeanSchwartzFactor (E : SchwartzMap (ArchimedeanEntrySpace K k) ℂ) (P Q : SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ) (B : ArchimedeanGL₃ K k) (a : ArchimedeanRowVector K (MatrixRowColumnIndex k)) : ℂ :=
  E (T1 B a) * P (p2 a) * Q (T3 B a)
variable (E : SchwartzMap (ArchimedeanEntrySpace K k) ℂ) (P Q : SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ)
theorem contDiff_schwartz_comp_clm {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (f : SchwartzMap F ℂ) (T : G →L[ℝ] F) :
    ContDiff ℝ ∞ fun x => f (T x) := f.smooth'.comp T.contDiff
theorem contDiff_Hinf (B : ArchimedeanGL₃ K k) : ContDiff ℝ ∞ (ArchimedeanSchwartzFactor E P Q B) :=
  ((contDiff_schwartz_comp_clm E _).mul (contDiff_schwartz_comp_clm P _)).mul (contDiff_schwartz_comp_clm Q _)
theorem continuous_Hinf : Continuous fun p : ArchimedeanGL₃ K k × ArchimedeanRowVector K (MatrixRowColumnIndex k) => ArchimedeanSchwartzFactor E P Q p.1 p.2 := by
  have c1 : Continuous fun p : ArchimedeanGL₃ K k × ArchimedeanRowVector K (MatrixRowColumnIndex k) => T1 p.1 p.2 := by
    show Continuous fun p : ArchimedeanGL₃ K k × ArchimedeanRowVector K (MatrixRowColumnIndex k) => RgL p.1 (ce p.2)
    exact (continuous_rightMulEntries.comp continuous_fst).clm_apply (ce.continuous.comp continuous_snd)
  have c3 : Continuous fun p : ArchimedeanGL₃ K k × ArchimedeanRowVector K (MatrixRowColumnIndex k) => T3 p.1 p.2 := by
    show Continuous fun p : ArchimedeanGL₃ K k × ArchimedeanRowVector K (MatrixRowColumnIndex k) => MvL p.1⁻¹ (p3 p.2)
    exact (continuous_mulVecArchimedean.comp continuous_fst.inv).clm_apply (p3.continuous.comp continuous_snd)
  exact ((E.continuous.comp c1).mul (P.continuous.comp (p2.continuous.comp continuous_snd))).mul (Q.continuous.comp c3)
theorem wt_le {x a b c : ℝ} (N : ℕ) (x0 : 0 ≤ x) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) (h : x ≤ a + b + c) :
    ((1 + a) ^ N)⁻¹ * ((1 + b) ^ N)⁻¹ * ((1 + c) ^ N)⁻¹ ≤ (1 + x) ^ (-(N : ℝ)) := by
  rw [Real.rpow_neg (by positivity), Real.rpow_natCast, ← mul_inv, ← mul_inv, ← mul_pow, ← mul_pow]
  refine inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) ?_ N)
  nlinarith [mul_nonneg a0 b0, mul_nonneg a0 c0, mul_nonneg b0 c0, mul_nonneg (mul_nonneg a0 b0) c0]
theorem inf_bd {Ω : Set (ArchimedeanGL₃ K k)} (hΩ : IsCompact Ω) (m N : ℕ) : ∃ C, 0 ≤ C ∧ ∀ B ∈ Ω, ∀ i ≤ m, ∀ a,
    ‖iteratedFDeriv ℝ i (ArchimedeanSchwartzFactor E P Q B) a‖ ≤ C * (1 + ‖a‖) ^ (-(N : ℝ)) := by
  have cg : Continuous fun B : ArchimedeanGL₃ K k => ‖RgL B‖ + ‖RgL B⁻¹‖ + ‖MvL B‖ + ‖MvL B⁻¹‖ :=
    (((continuous_rightMulEntries.norm).add (continuous_rightMulEntries.comp continuous_inv).norm).add continuous_mulVecArchimedean.norm).add (continuous_mulVecArchimedean.comp continuous_inv).norm
  obtain ⟨R', hR'⟩ := hΩ.exists_bound_of_continuousOn cg.continuousOn
  let R := |R'|
  have R0 : 0 ≤ R := abs_nonneg _
  have hR : ∀ B ∈ Ω, ‖RgL B‖ ≤ R ∧ ‖RgL B⁻¹‖ ≤ R ∧ ‖MvL B‖ ≤ R ∧ ‖MvL B⁻¹‖ ≤ R := fun B hB => by
    have := (le_abs_self _).trans (hR' B hB)
    have l := this.trans (le_abs_self R')
    have a1 := norm_nonneg (RgL B)
    have a2 := norm_nonneg (RgL B⁻¹)
    have a3 := norm_nonneg (MvL B)
    have a4 := norm_nonneg (MvL B⁻¹)
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨C1, c1, h1⟩ := fam_bd (E := ArchimedeanRowVector K (MatrixRowColumnIndex k)) E m N (τ := R * ‖ce (K := K) (k := k)‖) (ρ := R) (by positivity) R0
  obtain ⟨C2, c2, h2⟩ := fam_bd (E := ArchimedeanRowVector K (MatrixRowColumnIndex k)) P m N (τ := ‖p2 (K := K) (k := k)‖) (ρ := 1) (norm_nonneg _) zero_le_one
  obtain ⟨C3, c3, h3⟩ := fam_bd (E := ArchimedeanRowVector K (MatrixRowColumnIndex k)) Q m N (τ := R * ‖p3 (K := K) (k := k)‖) (ρ := R) (by positivity) R0
  refine ⟨2 ^ m * (2 ^ m * C1 * C2) * C3, by positivity, fun B hB i hi a => ?_⟩
  obtain ⟨r1, r2, r3, r4⟩ := hR B hB
  have d1 := h1 (T1 B) (fun a => ‖ce a‖) ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right r1 (norm_nonneg _)))
    (fun _ => norm_nonneg _) fun a => by
      have := (RgL B⁻¹).le_opNorm (T1 B a)
      rw [show RgL B⁻¹ (T1 B a) = ce a from rightMulEntries_inv_cancel B _] at this
      exact this.trans (mul_le_mul_of_nonneg_right r2 (norm_nonneg _))
  have d2 := h2 p2 (fun a => ‖p2 a‖) le_rfl (fun _ => norm_nonneg _) fun a => by simp
  have d3 := h3 (T3 B) (fun a => ‖p3 a‖) ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right r4 (norm_nonneg _)))
    (fun _ => norm_nonneg _) fun a => by
      have := (MvL B).le_opNorm (T3 B a)
      rw [show MvL B (T3 B a) = p3 a from mulVecArchimedean_inv_cancel B _] at this
      exact this.trans (mul_le_mul_of_nonneg_right r3 (norm_nonneg _))
  have w : ∀ {x : ℝ}, 0 ≤ x → 0 ≤ ((1 + x) ^ N)⁻¹ := fun h => by positivity
  have d := (d1.mul (contDiff_schwartz_comp_clm E _) (contDiff_schwartz_comp_clm P _) d2 c1 c2 (fun _ => w (norm_nonneg _)) (fun _ => w (norm_nonneg _))) |>.mul
    ((contDiff_schwartz_comp_clm E _).mul (contDiff_schwartz_comp_clm P _)) (contDiff_schwartz_comp_clm Q _) d3 (by positivity) c3 (fun _ => mul_nonneg (w (norm_nonneg _)) (w (norm_nonneg _))) (fun _ => w (norm_nonneg _))
  refine (d i hi a).trans (mul_le_mul_of_nonneg_left (wt_le N (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_split a)) (by positivity))
theorem exists_schwartz_extension_entries {a : ArchimedeanGL₃ K k → ℂ} (h : SmI a) : ∃ E : SchwartzMap (ArchimedeanEntrySpace K k) ℂ, ∀ g, E (ent g) = a g := by
  obtain ⟨hc, Φ, hΦ, e⟩ := h
  have cpt : IsCompact (ent '' tsupport a) := hc.isCompact.image SimpleTraceFormula.Soft.ent_cont
  obtain ⟨R, hR⟩ := cpt.isBounded.subset_closedBall 0
  let β : ContDiffBump (0 : ArchimedeanEntrySpace K k) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have s1 : ContDiff ℝ ∞ fun X => Φ X * (β.toFun X : ℂ) := hΦ.mul ((Complex.ofRealCLM.contDiff).comp β.contDiff)
  have s2 : HasCompactSupport fun X => Φ X * (β.toFun X : ℂ) :=
    HasCompactSupport.mul_left (f := Φ) (f' := fun X => (β.toFun X : ℂ)) (β.hasCompactSupport.comp_left (g := fun t : ℝ => (t : ℂ)) (by simp))
  refine ⟨s2.toSchwartzMap s1, fun g => ?_⟩
  show Φ (ent g) * (β.toFun (ent g) : ℂ) = a g
  by_cases m : g ∈ tsupport a
  · have : ent g ∈ Metric.closedBall (0 : ArchimedeanEntrySpace K k) (|R| + 1) :=
      Metric.closedBall_subset_closedBall (by linarith [le_abs_self R]) (hR ⟨g, m, rfl⟩)
    have b1 : β.toFun (ent g) = 1 := β.one_of_mem_closedBall this
    rw [b1, Complex.ofReal_one, mul_one]; exact (e g).symm
  · have z := image_eq_zero_of_notMem_tsupport m
    have : Φ (ent g) = 0 := (e g).symm.trans z
    rw [this, z, zero_mul]
end GeneralProductFunction
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace GeneralProductFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)

open SimpleTraceFormula.Soft (ArchimedeanEntrySpace ent)
open SimpleTraceFormula (SmI)
open Set
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
theorem continuous_localComponent₄ {ι : Type} (v : Pl K) : Continuous (cv (ι := ι) v) :=
  continuous_pi fun i => (AutomorphicRepresentationsGL.ev_cont v).comp (continuous_snd.comp (continuous_apply i))
theorem inf_cont {ι : Type} [Fintype ι] [DecidableEq ι] : Continuous (inf : AdelicRowVector K ι → ArchimedeanRowVector K ι) :=
  continuous_pi fun i => continuous_fst.comp (continuous_apply i)
theorem isClopen_integral_outside (S1 : Finset (Pl K)) : IsClopen {x : Y (G K k) (AdelicRowVector K (Fin k)) | ∀ v ∉ S1, cp v x.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v x.2.1.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v x.2.2.1‖ ≤ 1 ∧ ‖cv v x.2.2.2‖ ≤ 1} := by
  have c1 : Continuous fun x : Y (G K k) (AdelicRowVector K (Fin k)) => x.1.2 := continuous_snd.comp continuous_fst
  have c2 : Continuous fun x : Y (G K k) (AdelicRowVector K (Fin k)) => x.2.1.2 := continuous_snd.comp (continuous_fst.comp continuous_snd)
  have c3 : Continuous fun x : Y (G K k) (AdelicRowVector K (Fin k)) => RankinSelbergTheory.fin x.2.2.1 :=
    (continuous_pi fun i => continuous_snd.comp (continuous_apply i)).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))
  have c4 : Continuous fun x : Y (G K k) (AdelicRowVector K (Fin k)) => RankinSelbergTheory.fin x.2.2.2 :=
    (continuous_pi fun i => continuous_snd.comp (continuous_apply i)).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  have := (((isClopen_integralGL_away (k := k) S1).preimage c1).inter ((isClopen_integralGL_away (k := k) S1).preimage c2)).inter
    (((isClopen_norm_le_one_away (ι := Fin k) S1).preimage c3).inter ((isClopen_norm_le_one_away (ι := Fin k) S1).preimage c4))
  convert this using 1
  ext x
  exact ⟨fun h => ⟨⟨fun v m => (h v m).1, fun v m => (h v m).2.1⟩, fun v m => (h v m).2.2.1, fun v m => (h v m).2.2.2⟩,
    fun h v m => ⟨h.1.1 v m, h.1.2 v m, h.2.1 v m, h.2.2 v m⟩⟩
theorem Gen_cont (S1 : Finset (Pl K)) {W : ∀ v : Pl K, YL v k → ℂ} (hW : ∀ v ∈ S1, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (W v)) {A1 A2 : ArchimedeanGL₃ K k → ℂ} {P Q : ArchimedeanRowVector K (Fin k) → ℂ}
    (c1 : Continuous A1) (c2 : Continuous A2) (c3 : Continuous P) (c4 : Continuous Q) : Continuous (Gen S1 W A1 A2 P Q) := by
  have d : ∀ v, Continuous fun x : Y (G K k) (AdelicRowVector K (Fin k)) => ((cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2) : YL v k) := fun v =>
    ((AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v).comp (continuous_snd.comp continuous_fst)).prodMk
      (((AutomorphicRepresentationsGL.Loc.continuous_localComponent₂ v).comp (continuous_snd.comp (continuous_fst.comp continuous_snd))).prodMk
      (((continuous_localComponent₄ v).comp (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
      ((continuous_localComponent₄ v).comp (continuous_snd.comp (continuous_snd.comp continuous_snd)))))
  have l := lc_prod S1 (f := fun v (x : Y (G K k) (AdelicRowVector K (Fin k))) => W v (cp v x.1.2, cp v x.2.1.2, cv v x.2.2.1, cv v x.2.2.2))
    (fun v m => (hW v m).1.comp_continuous (d v)) (isClopen_integral_outside (k := k) S1)
  have a : Continuous fun x : Y (G K k) (AdelicRowVector K (Fin k)) => A1 x.1.1 * A2 x.2.1.1 * P (inf x.2.2.1) * Q (inf x.2.2.2) :=
    (((c1.comp (continuous_fst.comp continuous_fst)).mul (c2.comp (continuous_fst.comp (continuous_fst.comp continuous_snd)))).mul
      (c3.comp (inf_cont.comp (continuous_fst.comp (continuous_snd.comp continuous_snd))))).mul
      (c4.comp (inf_cont.comp (continuous_snd.comp (continuous_snd.comp continuous_snd))))
  refine (a.mul l.continuous).congr fun x => ?_
  simp only [Gen, mul_assoc, Pi.mul_apply]
  rfl
def ProductTestFamily (E : SchwartzMap (ArchimedeanEntrySpace K k) ℂ) (P Q : SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ) (A2 : ArchimedeanGL₃ K k → ℂ) (S1 : Finset (Pl K))
    (W : ∀ v : Pl K, YL v k → ℂ) (B : G K k) (p : X (AdeleRingProduct K) k) : ℂ :=
  A2 B.1 * ArchimedeanSchwartzFactor E P Q B.1 (inf p) * FiniteProductFunction S1 (fun v => ExtendByZeroNonInvertible (W v)) (B.2, RankinSelbergTheory.fin p)
theorem inf_mv (B : G K k) (y : AdelicRowVector K (Fin k)) : inf (adelicMatrixHom₂ B⁻¹ *ᵥ y) = MvL B.1⁻¹ (inf y) := by
  rw [mulVecArchimedean_apply]
  funext i
  refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
  · simp [inf, Matrix.mulVec, dotProduct, Prod.fst_sum, Finset.sum_apply, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂]
  · simp [inf, Matrix.mulVec, dotProduct, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, LocalHarmonicAnalysis.FlathNumberField.adelicMatrixHom₂]
theorem localComponent_inv_mulVec (v : Pl K) (B : G K k) (y : AdelicRowVector K (Fin k)) : cv v (adelicMatrixHom₂ B⁻¹ *ᵥ y) = ((cp v B.2)⁻¹).val *ᵥ cv v y := by
  funext i
  rw [← map_inv]
  simp only [cv, Matrix.mulVec, dotProduct, Prod.snd_sum, map_sum, Prod.snd_mul, map_mul]
  rfl
theorem int_mv {v : Pl K} {M : LocalMatrixSpace₃ v k} (hM : SymplecticTransfer.IsIntegralMatrix₃ v M) {u : Vv v k} (hu : ‖u‖ ≤ 1) : ‖M *ᵥ u‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i =>
    IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ => (norm_mul_le _ _).trans
      (mul_le_one₀ (hM i j) (norm_nonneg _) ((norm_le_pi_norm u j).trans hu))
theorem norm_mk {v : Pl K} (a : LocalMatrixSpace₃ v k) (x y : Vv v k) : ‖(mk a x y : X (Fv K v) k)‖ ≤ 1 ↔ SymplecticTransfer.IsIntegralMatrix₃ v a ∧ ‖x‖ ≤ 1 ∧ ‖y‖ ≤ 1 := by
  simp only [pi_norm_le_iff_of_nonneg zero_le_one, Sum.forall, Prod.forall, SymplecticTransfer.IsIntegralMatrix₃]
  rfl
theorem ind_loc {v : Pl K} (a b : GLv (Fin k) v) (x y : Vv v k) (h : ‖a.val.det‖ = 1) :
    (a * b ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ b ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖x‖ ≤ 1 ∧ ‖(b⁻¹).val *ᵥ y‖ ≤ 1) ↔
      (b ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖(mk a.val x y : X (Fv K v) k)‖ ≤ 1) := by
  rw [norm_mk]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have e : a ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) := by simpa using mul_mem h1 (inv_mem h2)
    refine ⟨h2, (SymplecticTransfer.mem_integralGLSubgroup.1 e).1, h3, ?_⟩
    have := int_mv (SymplecticTransfer.mem_integralGLSubgroup.1 h2).1 h4
    simpa [Matrix.mulVec_mulVec, ← Units.val_mul] using this
  · rintro ⟨h1, h2, h3, h4⟩
    have e : a ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) := SymplecticTransfer.mem_integralGL_iff_norm_det.2 ⟨h2, h⟩
    exact ⟨mul_mem e h1, h1, h3, int_mv (SymplecticTransfer.mem_integralGLSubgroup.1 h1).2 h4⟩
section main
variable {S' S1 : Finset (Pl K)} {W : ∀ v : Pl K, YL v k → ℂ}
theorem Gen_eq (hS : S' ⊆ S1) (hdet : ∀ v ∈ S1, v ∉ S' → ∀ p : YL v k, W v p ≠ 0 → ‖p.1.val.det‖ = 1 ∧ ‖p.2.1.val.det‖ = 1)
    {A1 A2 : ArchimedeanGL₃ K k → ℂ} (E : SchwartzMap (ArchimedeanEntrySpace K k) ℂ) (hE : ∀ g, E (ent g) = A1 g) (P Q : SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ)
    (B g : G K k) (x y : AdelicRowVector K (Fin k)) :
    Gen S1 W A1 A2 P Q (g * B, B, x, adelicMatrixHom₂ B⁻¹ *ᵥ y) = if UnS S' g then ProductTestFamily E P Q A2 S1 W B (mk (adelicMatrixHom₂ g) x y) else 0 := by
  split_ifs with u
  · let p : X (AdeleRingProduct K) k := mk (adelicMatrixHom₂ g) x y
    have hT1 : T1 B.1 (inf p) = ent (g.1 * B.1) := by
      rw [← rightMulEntries_ent]; rfl
    have h2 : p2 (inf p) = inf x := rfl
    have h3 : T3 B.1 (inf p) = MvL B.1⁻¹ (inf y) := rfl
    have cxp : ∀ v, cx v (RankinSelbergTheory.fin p) = mk (cp v g.2).val (cv v x) (cv v y) := fun v => by
      funext i; rcases i with ⟨a, b⟩ | a | a <;> rfl
    have cm : ∀ v, cp v (g * B).2 = cp v g.2 * cp v B.2 := fun v => map_mul _ _ _
    have P1 : ∏ v ∈ S1, W v (cp v (g * B).2, cp v B.2, cv v x, cv v (adelicMatrixHom₂ B⁻¹ *ᵥ y)) = ∏ v ∈ S1, ExtendByZeroNonInvertible (W v) (cp v B.2, cx v (RankinSelbergTheory.fin p)) :=
      Finset.prod_congr rfl fun v _ => by rw [cxp, extendByZeroNonInvertible_g, localComponent_inv_mulVec, cm]
    have I1 : (∀ v ∉ S1, cp v (g * B).2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ cp v B.2 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cv v x‖ ≤ 1 ∧ ‖cv v (adelicMatrixHom₂ B⁻¹ *ᵥ y)‖ ≤ 1) ↔
        (B.2, RankinSelbergTheory.fin p) ∈ {q : GF K k × FiniteAdelicTripleSpace K k | ∀ v ∉ S1, cp v q.1 ∈ SymplecticTransfer.IntegralGLSubgroup v (Fin k) ∧ ‖cx v q.2‖ ≤ 1} :=
      forall₂_congr fun v m => by
        simp only [cxp, cm, localComponent_inv_mulVec]
        exact ind_loc _ _ _ _ (u v fun h => m (hS h))
    show A1 (g.1 * B.1) * A2 B.1 * P (inf x) * Q (inf (adelicMatrixHom₂ B⁻¹ *ᵥ y)) * _ * _ =
      A2 B.1 * (E (T1 B.1 (inf p)) * P (p2 (inf p)) * Q (T3 B.1 (inf p))) * ((∏ v ∈ S1, ExtendByZeroNonInvertible (W v) (cp v B.2, cx v (RankinSelbergTheory.fin p))) * _)
    rw [hT1, h2, h3, hE, P1, inf_mv, ite_i I1]
    ring
  · unfold UnS at u
    push Not at u
    obtain ⟨v, m, hv⟩ := u
    have cm : (cp v (g * B).2).val.det = (cp v g.2).val.det * (cp v B.2).val.det := by
      rw [show cp v (g * B).2 = cp v g.2 * cp v B.2 from map_mul _ _ _, Units.val_mul, Matrix.det_mul]
    by_cases m1 : v ∈ S1
    · have : W v (cp v (g * B).2, cp v B.2, cv v x, cv v (adelicMatrixHom₂ B⁻¹ *ᵥ y)) = 0 := by
        by_contra c
        obtain ⟨a, b⟩ := hdet v m1 m _ c
        simp only at a b
        rw [cm, norm_mul, b, mul_one] at a
        exact hv a
      simp only [Gen]
      rw [Finset.prod_eq_zero m1 this]
      simp
    · simp only [Gen]
      rw [if_neg fun h => ?_, mul_zero]
      obtain ⟨a, b, -⟩ := h v m1
      have a' := SymplecticTransfer.norm_det_integralGLSubgroup a
      rw [cm, norm_mul, SymplecticTransfer.norm_det_integralGLSubgroup b, mul_one] at a'
      exact hv a'
end main
end GeneralProductFunction
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace GeneralProductFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)

open SimpleTraceFormula.Soft (ArchimedeanEntrySpace ent)
open SimpleTraceFormula (SmI)
open Set
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
variable {S' S1 : Finset (Pl K)} {W : ∀ v : Pl K, YL v k → ℂ}
theorem continuous_productTestFamily (E : SchwartzMap (ArchimedeanEntrySpace K k) ℂ) (P Q : SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ) {A2 : ArchimedeanGL₃ K k → ℂ} (c2 : Continuous A2)
    (hW : ∀ v ∈ S1, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (W v)) : Continuous (Function.uncurry (ProductTestFamily E P Q A2 S1 W)) := by
  have lf := lcc_Afin_of_lcc S1 (Wx := fun v => ExtendByZeroNonInvertible (W v)) fun v m => lcc_extendByZeroNonInvertible (hW v m)
  have f1 : Continuous fun q : G K k × X (AdeleRingProduct K) k => q.1.1 := continuous_fst.comp continuous_fst
  have f2 : Continuous fun q : G K k × X (AdeleRingProduct K) k => q.1.2 := continuous_snd.comp continuous_fst
  have f3 : Continuous fun q : G K k × X (AdeleRingProduct K) k => inf q.2 := inf_cont.comp continuous_snd
  have f4 : Continuous fun q : G K k × X (AdeleRingProduct K) k => RankinSelbergTheory.fin q.2 :=
    (continuous_pi fun i => continuous_snd.comp (continuous_apply i)).comp continuous_snd
  exact ((c2.comp f1).mul ((continuous_Hinf E P Q).comp (f1.prodMk f3))).mul (lf.1.continuous.comp (f2.prodMk f4))
theorem schwartz_exists_pos_levels_Psi0 (E : SchwartzMap (ArchimedeanEntrySpace K k) ℂ) (P Q : SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ) {A2 : ArchimedeanGL₃ K k → ℂ} (c2 : Continuous A2) (s2 : HasCompactSupport A2)
    (hW : ∀ v ∈ S1, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (W v)) : ∃ (L N : ℕ), 0 < L ∧ 0 < N ∧ (∀ B, B.2 ∉ BoundedDenominatorGL (K := K) k N → ProductTestFamily E P Q A2 S1 W B = 0) ∧
      ∀ m N', ∃ M, ∀ B, IsSchwartzBruhatWithBounds L m N' M (ProductTestFamily E P Q A2 S1 W B) := by
  have hWx : ∀ v ∈ S1, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ ((fun v => ExtendByZeroNonInvertible (W v)) v) := fun v m => lcc_extendByZeroNonInvertible (hW v m)
  have lf := lcc_Afin_of_lcc S1 hWx
  obtain ⟨N, N0, hN⟩ := exists_mem_CB_CX_of_Afin_ne_zero S1 hWx
  obtain ⟨M, M0, hM⟩ := inv_par lf
  obtain ⟨βf, hβf⟩ := lf.1.continuous.bounded_above_of_compact_support lf.2
  obtain ⟨β₂, hβ₂⟩ := c2.bounded_above_of_compact_support s2
  refine ⟨M * N, N, Nat.mul_pos M0 N0, N0, fun B hB => funext fun p => ?_, fun m N' => ?_⟩
  · have : FiniteProductFunction S1 (fun v => ExtendByZeroNonInvertible (W v)) (B.2, RankinSelbergTheory.fin p) = 0 := by
      by_contra c; exact hB (hN _ c).1
    simp [ProductTestFamily, this]
  obtain ⟨C, c0, hC⟩ := inf_bd E P Q s2.isCompact m N'
  have b0 : 0 ≤ βf := (norm_nonneg _).trans (hβf (1, 0))
  have b2 : 0 ≤ β₂ := (norm_nonneg _).trans (hβ₂ 1)
  refine ⟨β₂ * βf * C, fun B => ⟨fun p hp i => ?_, fun a b c hc => ?_, fun b => ?_, fun i hi a b => ?_⟩⟩
  · have : FiniteProductFunction S1 (fun v => ExtendByZeroNonInvertible (W v)) (B.2, RankinSelbergTheory.fin p) ≠ 0 := right_ne_zero_of_mul hp
    have := (hN _ this).2 i
    rw [Nat.cast_mul, mul_assoc]
    exact mul_mem (natCast_mem _ _) this
  · have := hM (fun i => (N : FiniteAdeles₄ K) * c i) (fun i => mul_mem (natCast_mem _ _) (hc i)) B.2 b
    have e : (fun i => b i + ((M * N : ℕ) : FiniteAdeles₄ K) * c i) = fun i => b i + (M : FiniteAdeles₄ K) * ((N : FiniteAdeles₄ K) * c i) := by
      funext i; rw [Nat.cast_mul, mul_assoc]
    show A2 B.1 * ArchimedeanSchwartzFactor E P Q B.1 a * FiniteProductFunction S1 (fun v => ExtendByZeroNonInvertible (W v)) (B.2, fun i => b i + ((M * N : ℕ) : FiniteAdeles₄ K) * c i) =
      A2 B.1 * ArchimedeanSchwartzFactor E P Q B.1 a * FiniteProductFunction S1 (fun v => ExtendByZeroNonInvertible (W v)) (B.2, b)
    rw [e, this]
  · show ContDiff ℝ _ fun a => A2 B.1 * ArchimedeanSchwartzFactor E P Q B.1 a * FiniteProductFunction S1 (fun v => ExtendByZeroNonInvertible (W v)) (B.2, b)
    exact (contDiff_const.mul (contDiff_Hinf E P Q B.1)).mul contDiff_const
  · let c : ℂ := A2 B.1 * FiniteProductFunction S1 (fun v => ExtendByZeroNonInvertible (W v)) (B.2, b)
    have e : (fun a => ProductTestFamily E P Q A2 S1 W B (jn a b)) = c • ArchimedeanSchwartzFactor E P Q B.1 := funext fun a => by
      show A2 B.1 * ArchimedeanSchwartzFactor E P Q B.1 a * FiniteProductFunction S1 (fun v => ExtendByZeroNonInvertible (W v)) (B.2, b) = c * ArchimedeanSchwartzFactor E P Q B.1 a
      simp only [c]; ring
    have sm : ContDiffAt ℝ i (ArchimedeanSchwartzFactor E P Q B.1) a := ((contDiff_Hinf E P Q B.1).of_le (by exact_mod_cast le_top)).contDiffAt
    rw [e, iteratedFDeriv_const_smul_apply sm, norm_smul]
    have wp : 0 ≤ (1 + ‖a‖) ^ (-(N' : ℝ)) := by positivity
    by_cases z : A2 B.1 = 0
    · have : c = 0 := by simp [c, z]
      rw [this, norm_zero, zero_mul]
      positivity
    · have m : B.1 ∈ tsupport A2 := subset_tsupport _ z
      have n1 : ‖c‖ ≤ β₂ * βf := by
        simp only [c, norm_mul]
        exact mul_le_mul (hβ₂ _) (hβf _) (norm_nonneg _) b2
      calc _ ≤ (β₂ * βf) * (C * (1 + ‖a‖) ^ (-(N' : ℝ))) := mul_le_mul n1 (hC _ m i hi a) (norm_nonneg _) (by positivity)
        _ = _ := by ring
theorem fam_gen (hS : S' ⊆ S1) (hW : ∀ v ∈ S1, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (W v))
    (hdet : ∀ v ∈ S1, v ∉ S' → ∀ p : YL v k, W v p ≠ 0 → ‖p.1.val.det‖ = 1 ∧ ‖p.2.1.val.det‖ = 1)
    {A1 A2 : ArchimedeanGL₃ K k → ℂ} (a1 : SmI A1) (a2 : SmI A2) (P Q : SchwartzMap (ArchimedeanRowVector K (Fin k)) ℂ) : Fam S' (Gen S1 W A1 A2 P Q) := by
  obtain ⟨E, hE⟩ := exists_schwartz_extension_entries a1
  have sf := SimpleTraceFormula.soft K k
  have c1 := (sf.smoothInverse _ a1).1
  have c2 := (sf.smoothInverse _ a2).1
  obtain ⟨L, N, L0, N0, hz, hb⟩ := schwartz_exists_pos_levels_Psi0 E P Q c2 a2.1 hW
  refine ⟨Gen_cont S1 hW c1 c2 P.continuous Q.continuous, ProductTestFamily E P Q A2 S1 W, tsupport A2 ×ˢ BoundedDenominatorGL k N, L,
    a2.1.isCompact.prod (isCompact_CB N0), L0, continuous_productTestFamily E P Q c2 hW, fun B hB => ?_, hb, fun B g x y => Gen_eq hS hdet E hE P Q B g x y⟩
  by_cases m : B.2 ∈ BoundedDenominatorGL (K := K) k N
  · have : A2 B.1 = 0 := image_eq_zero_of_notMem_tsupport fun t => hB ⟨t, m⟩
    funext p
    simp [ProductTestFamily, this]
  · exact hz B m
end GeneralProductFunction
end CyclicBaseChange.E
end
end
section
open NumberField Matrix MeasureTheory Filter Topology
open scoped Classical ComplexConjugate ContDiff ENNReal
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace CyclicBaseChange.E
namespace GeneralProductFunction
open AutomorphicRepresentationsGL hiding IsCusp SCusp blk WBC
open AutomorphicRepresentationsGL.Loc (cp)
open AutomorphicComparison (GLv)
open AdelicSymplecticBasics (Pl Fv)
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psi finiteAdeleAddChar)
open RankinSelbergTheory (G ArchimedeanGL₃ GF AdelicRowVector ArchimedeanRowVector IsRationalFundamentalDomain μV μI inf ad adI lr iT Lev wt em)

open SimpleTraceFormula (SmI)
variable {K : Type} [Field K] [NumberField K] {k : ℕ}
theorem smoothArchimedean_const_mul (c : ℂ) {a : ArchimedeanGL₃ K k → ℂ} (h : SmI a) : SmI fun g => c * a g := by
  obtain ⟨hc, Φ, hΦ, e⟩ := h
  exact ⟨hc.mul_left, fun X => c * Φ X, contDiff_const.mul hΦ, fun g => congrArg (c * ·) (e g)⟩
end GeneralProductFunction
open GeneralProductFunction in
theorem extF_holds : TopLevelFamilyCondition := fun K _ _ k T => by
  have a1 := smI_alp_cv_cv T.haar (T.sm 4) (T.sm 0) (T.sm 1) (T.κs 0)
  have a2 := smI_alp_cv_cv T.haar (T.sm 5) (T.sm 2) (T.sm 3) (T.κs 1)
  refine ⟨?_, ?_⟩
  · rw [top_f]
    exact fam_gen subset_rfl T.lcc (fun v m n => (n m).elim) a1 a2 _ _
  · have lW : ∀ v ∈ T.S' ∪ ramifiedPlacesOfCharacter K, SimpleTraceFormula.IsLocallyConstantCompactSupport₂ (Fdv (if v ∈ T.S' then T.F v else unitLocalDatum (k := k) v)) := fun v m => by
      by_cases c : v ∈ T.S'
      · simp only [if_pos c]; exact lcc_Fdv_of_lcc (T.lcc v c)
      · simp only [if_neg c]; exact lcc_Fdv_of_lcc locConstCompactSupport_unitIndicator_four
    have hd : ∀ v ∈ T.S' ∪ ramifiedPlacesOfCharacter K, v ∉ T.S' → ∀ p : YL v k, Fdv (if v ∈ T.S' then T.F v else unitLocalDatum (k := k) v) p ≠ 0 →
        ‖p.1.val.det‖ = 1 ∧ ‖p.2.1.val.det‖ = 1 := fun v _ n p h => by
      simp only [if_neg n] at h
      obtain ⟨a, b⟩ := Fdv_ne h
      exact ⟨SymplecticTransfer.norm_det_integralGLSubgroup a, SymplecticTransfer.norm_det_integralGLSubgroup b⟩
    have e : DualTestFunction T.f = Gen (T.S' ∪ ramifiedPlacesOfCharacter K) (fun v => Fdv (if v ∈ T.S' then T.F v else unitLocalDatum v))
        (fun g => (∏ v ∈ T.S' ∪ ramifiedPlacesOfCharacter K, (sv v k)⁻¹) * splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 0)) (SimpleTraceFormula.cv T.ν (T.h 4) (T.h 1)) (T.κ 0) g⁻¹)
        (fun g => splitCentreAverage₂ T.ν (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 2)) (SimpleTraceFormula.cv T.ν (T.h 5) (T.h 3)) (T.κ 1) g⁻¹)
        (_root_.RankinSelbergTheory.D.FIs (T.P 1)) (_root_.RankinSelbergTheory.D.FIs (T.P 0)) := funext fun x => by
      rw [Fd_top, _root_.RankinSelbergTheory.D.coe_schwartzFourierTransform₂, _root_.RankinSelbergTheory.D.coe_schwartzFourierTransform₂]
      simp only [Gen]
      ring
    rw [e]
    exact fam_gen Finset.subset_union_left lW hd (smoothArchimedean_const_mul _ (smoothArchimedean_comp_inv a1)) (smoothArchimedean_comp_inv a2) _ _
end CyclicBaseChange.E
end
end
