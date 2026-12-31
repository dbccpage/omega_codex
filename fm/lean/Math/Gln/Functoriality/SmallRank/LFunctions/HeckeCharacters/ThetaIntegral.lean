import Gln.Functoriality.SmallRank.LFunctions.Hecke.GaussianTheta
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.Th
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Asymptotics
def el (t : RealInfinitePlace₂ K → ℝ) (u : InfinitePlace K → ℝ) : ℂ := cexp (I * (∑ w : RealInfinitePlace₂ K, t w * u w : ℝ))
lemma el_add_right (t : RealInfinitePlace₂ K → ℝ) (u v) : el t (u + v) = el t u * el t v := by
  simp only [el, Pi.add_apply, mul_add, Finset.sum_add_distrib, ofReal_add, Complex.exp_add]
lemma el_neg_left (t : RealInfinitePlace₂ K → ℝ) (u) : el (-t) u = el t (-u) := by simp [el]
lemma norm_el₂ (t : RealInfinitePlace₂ K → ℝ) (u) : ‖el t u‖ = 1 := by rw [el, norm_exp]; simp [-ofReal_sum]
lemma el_zero_right (t : RealInfinitePlace₂ K → ℝ) : el t 0 = 1 := by simp [el]
lemma continuous_el₂ (t : RealInfinitePlace₂ K → ℝ) : Continuous (el t) := by unfold el; fun_prop
lemma el_AA_of_sum_eq_zero {t : RealInfinitePlace₂ K → ℝ} (h : ∑ w, t w = 0) (z) : el t (AA K z) = el t (AA K (0, z.2)) := by
  have : AA K z = AA K (z.1, 0) + AA K (0, z.2) := by rw [← map_add]; simp
  rw [this, el_add_right, splittingInverse_const, el, ← Finset.sum_mul, h]; simp
def TwistedGammaFactor (p : Finset (RealInfinitePlace₂ K)) (t : RealInfinitePlace₂ K → ℝ) (s : ℂ) : ℂ :=
  Gammaℂ s ^ nrComplexPlaces K * ∏ w : RealInfinitePlace₂ K, Gammaℝ (s + t w * I + if w ∈ p then 1 else 0)
def sg (p : Finset (RealInfinitePlace₂ K)) (t : RealInfinitePlace₂ K → ℝ) (x : K) : ℂ := sgn p x * el (-t) (lg x)
def DtT (p : Finset (RealInfinitePlace₂ K)) (t : RealInfinitePlace₂ K → ℝ) (Φ : K → ℂ) (s : ℂ) (q : Kˣ ⧸ IntegerUnitsSubgroup K) : ℂ :=
  Φ (q.out : Kˣ) * sg p t ((q.out : Kˣ) : K) * ((|(Algebra.norm ℚ ((q.out : Kˣ) : K) : ℚ)| : ℝ) : ℂ) ^ (-s)
lemma integral_gaussian_eq_twistedGammaFactor (p : Finset (RealInfinitePlace₂ K)) (t : RealInfinitePlace₂ K → ℝ) {x : K} (hx : x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ u, GG p u (mixedEmbedding K x) * (cexp (s * nu u) * el t u) =
      c0 K * TwistedGammaFactor p t s * (sg p t x * ((|(Algebra.norm ℚ x : ℚ)| : ℝ) : ℂ) ^ (-s)) := by
  let f : InfinitePlace K → ℝ → ℂ := fun w y => if h : w.IsReal then
    gR (⟨w, h⟩ ∈ p) y (embedding_of_isReal h x) * cexp ((s + t ⟨w, h⟩ * I) * y) else
      gC y (w.embedding x) * cexp (s * (2 * y : ℝ))
  have f1 (w : RealInfinitePlace₂ K) : f w = fun y => gR (w ∈ p) y (embedding_of_isReal w.2 x) * cexp ((s + t w * I) * y) := by
    ext t; simp only [f, dif_pos w.2]
  have f2 (w : ComplexPlace₃ K) : f w = fun t => gC t (w.1.embedding x) * cexp (s * (2 * t : ℝ)) := by
    ext t; simp only [f, dif_neg (not_isReal_iff_isComplex.2 w.2)]
  have e (u) : GG p u (mixedEmbedding K x) * (cexp (s * nu u) * el t u) = ∏ w, f w (u w) := by
    rw [prod_eq_prod_mul_prod]
    have : ∀ w : RealInfinitePlace₂ K, (s + t w * I) * u w = s * u w + I * (t w * u w : ℝ) := fun w => by push_cast; ring
    simp only [f1, f2, GG, nu, el, this, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, ← ofReal_sum,
      ofReal_add, mul_add, Complex.exp_add, mixedEmbedding_apply_isReal, mixedEmbedding_apply_isComplex]
    ring
  simp only [e]
  rw [integral_fintype_prod_volume_eq_prod f, prod_eq_prod_mul_prod]
  have n : (|(Algebra.norm ℚ x : ℚ)| : ℝ) = (∏ w : RealInfinitePlace₂ K, |embedding_of_isReal w.2 x|) * ∏ w : ComplexPlace₃ K, ‖w.1.embedding x‖ ^ 2 := by
    have := prod_eq_abs_norm x
    rw [prod_eq_prod_mul_prod, Rat.cast_abs] at this
    rw [← this]; simp only [← Real.norm_eq_abs, norm_embedding_of_isReal, norm_embedding_eq]; simp
  have hs' (w : RealInfinitePlace₂ K) : 0 < (s + t w * I).re := by simpa using hs
  have pw (w : RealInfinitePlace₂ K) : ((|embedding_of_isReal w.2 x| : ℝ) : ℂ) ^ (-(s + t w * I)) =
      ((|embedding_of_isReal w.2 x| : ℝ) : ℂ) ^ (-s) * cexp (I * ((-t) w * lg x w : ℝ)) := by
    have h0 : 0 < |embedding_of_isReal w.2 x| := abs_pos.2 ((map_ne_zero _).2 hx)
    have : w.1 x = |embedding_of_isReal w.2 x| := by rw [← Real.norm_eq_abs, norm_embedding_of_isReal]
    rw [neg_add, cpow_add _ _ (by exact_mod_cast h0.ne'), cpow_def_of_ne_zero (by exact_mod_cast h0.ne') (-(_ * I)),
      ← ofReal_log h0.le, lg, this]
    congr 2; simp; ring
  simp only [f1, f2, mellin_realGaussian_eq_realGammaFactor _ ((map_ne_zero _).2 hx) (hs' _), mellin_complexGaussian_eq_complexGammaFactor ((map_ne_zero _).2 hx) hs, pw, Finset.prod_mul_distrib,
    prod_ite_p, Finset.prod_const, Finset.card_univ, c0, TwistedGammaFactor, sgn, sg, el, ← Complex.exp_sum, ← Finset.mul_sum, ← ofReal_sum]
  rw [n, ofReal_mul, mul_cpow_ofReal_nonneg (by positivity) (by positivity), prod_cpow _ _ (fun _ => by positivity),
    prod_cpow _ _ (fun _ => by positivity)]
  ring
variable {Φ : K → ℂ} {V : Subgroup Kˣ} {β : logSpace K → ℝ} {t : RealInfinitePlace₂ K → ℝ}
def cc (t : RealInfinitePlace₂ K → ℝ) (h : logSpace K) : ℂ := el t (AA K (0, h))
lemma cc_cont : Continuous (cc t) := (continuous_el₂ t).comp (by fun_prop)
lemma cc_mul (h) (z : ℂ) : ‖cc t h * z‖ = ‖z‖ := by rw [norm_mul, cc, norm_el₂, one_mul]
lemma cc_add (a b) : cc t (a + b) = cc t a * cc t b := by rw [cc, cc, cc, ← el_add_right, ← map_add]; simp
lemma cc_neg (a) : cc (-t) a = cc t (-a) := by rw [cc, cc, el_neg_left, ← map_neg]; simp
def GsT (p : Finset (RealInfinitePlace₂ K)) (t : RealInfinitePlace₂ K → ℝ) (Φ : K → ℂ) (β : logSpace K → ℝ) (τ : ℝ) : ℂ :=
  ∫ h, cc t h * (β h * thetaWithoutConstantTerm p Φ (AA K (τ, h)))
lemma aestronglyMeasurable_twisted_theta (h : Good Φ) (H : Wt V β) (p) (τ : ℝ) :
    AEStronglyMeasurable (fun h => cc t h * (β h * thetaWithoutConstantTerm p Φ (AA K (τ, h)))) volume :=
  cc_cont.aestronglyMeasurable.mul (meas_aux h H p τ)
lemma integrable_twisted_theta (h : Good Φ) (H : Wt V β) (p) (τ : ℝ) : Integrable fun h => cc t h * (β h * thetaWithoutConstantTerm p Φ (AA K (τ, h))) :=
  (integrable_weight_mul_thetaNonzero₂ h H p τ).mono (aestronglyMeasurable_twisted_theta h H p τ) (.of_forall fun _ => (cc_mul _ _).le)
lemma continuous_GsT (h : Good Φ) (H : Wt V β) (p) : Continuous (GsT p t Φ β) := by
  obtain ⟨C, C0, hC⟩ := norm_weight_mul_thetaNonzero_le h H p one_lt_two
  refine continuous_iff_continuousAt.2 fun τ => continuousAt_of_dominated (.of_forall (aestronglyMeasurable_twisted_theta h H p)) ?_
    ((H.int.abs.const_mul (Real.exp (-2 * (τ - 1)))).const_mul C) (.of_forall fun a =>
      (continuous_const.mul (continuous_const.mul ((continuous_thetaNonzero₂ h p).comp (by fun_prop)))).continuousAt)
  filter_upwards [Ioi_mem_nhds (sub_one_lt τ)] with t ht
  refine .of_forall fun a => (cc_mul _ _).le.trans ((hC (t, a)).trans ?_)
  have : τ - 1 < t := ht
  gcongr C * (Real.exp ?_ * _); linarith
lemma GsT_log_isBigO_rpow (h : Good Φ) (H : Wt V β) (p) (r : ℝ) : (fun x => GsT p t Φ β (Real.log x)) =O[atTop] (· ^ r) := by
  obtain ⟨C, C0, hC⟩ := norm_weight_mul_thetaNonzero_le h H p (lt_max_of_lt_left one_lt_two : 1 < max 2 (-r))
  refine .of_bound (C * ∫ h, |β h|) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  refine (norm_integral_le_of_norm_le ((H.int.abs.const_mul (Real.exp (-max 2 (-r) * Real.log x))).const_mul C)
    (.of_forall fun h => (cc_mul _ _).le.trans (hC (Real.log x, h)))).trans ?_
  rw [integral_const_mul, integral_const_mul, mul_comm (Real.exp _), ← mul_assoc, Real.norm_of_nonneg (by positivity),
    Real.rpow_def_of_pos (by linarith), mul_comm _ r]
  have : 0 ≤ ∫ h, |β h| := integral_nonneg fun _ => abs_nonneg _
  have := Real.log_nonneg hx
  gcongr; linarith [le_max_right 2 (-r)]
set_option maxHeartbeats 800000 in
theorem unfoldT (h : Good Φ) (H : Wt (IntegerUnitsSubgroup K) β) (p) (ht : ∑ w, t w = 0)
    (hi : ∀ e ∈ IntegerUnitsSubgroup K, ∀ x, Φ (e * x) * sg p t (e : K) = Φ x)
    {J : ℝ} (hJ : ∀ F : (InfinitePlace K → ℝ) → ℂ, ∫ z, F (AA K z) = J * ∫ u, F u) {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun q => wK K * J * c0 K * TwistedGammaFactor p t s * DtT p t Φ s q) (∫ τ : ℝ, cexp (s * τ) * GsT p t Φ β τ) := by
  have : Countable Kˣ := Units.val_injective.countable
  have : (volume : Measure (ℝ × logSpace K)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  set δ := (s.re - 1) / 2 with hδ
  have δ0 : 0 < δ := by linarith
  obtain ⟨ρ1, a1, b1, c1⟩ := term_le h H p (σ := s.re - δ) (by linarith)
  obtain ⟨ρ2, a2, b2, c2⟩ := term_le h H p (σ := s.re + δ) (by linarith)
  let B : ℝ × logSpace K → ℝ := fun z => Real.exp (-δ * |z.1|) * |β z.2|
  have Bi : Integrable B := (int_abs δ0).mul_prod H.int.abs
  let T : Kˣ → ℝ × logSpace K → ℂ := fun x z =>
    cexp (s * z.1) * (cc t z.2 * (β z.2 * (Φ x * GG p (AA K z) (mixedEmbedding K x))))
  have Tb (x z) : ‖T x z‖ ≤ (ρ1 x + ρ2 x) * B z := by
    have := b1 x; have := b2 x
    simp only [T, B]; rw [norm_mul, cc_mul, norm_exp, re_mul_ofReal]
    rcases le_total 0 z.1 with hz | hz
    · refine (mul_le_mul_of_nonneg_left (c2 x z) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, abs_of_nonneg hz,
        show s.re * z.1 + -(s.re + δ) * z.1 = -δ * z.1 by ring]
      gcongr; linarith
    · refine (mul_le_mul_of_nonneg_left (c1 x z) (Real.exp_pos _).le).trans ?_
      rw [mul_left_comm, ← mul_assoc (Real.exp _), ← Real.exp_add, abs_of_nonpos hz,
        show s.re * z.1 + -(s.re - δ) * z.1 = -δ * -z.1 by ring]
      gcongr; linarith
  have mb : Measurable fun z : ℝ × logSpace K => (β z.2 : ℂ) := measurable_ofReal.comp (H.1.comp measurable_snd)
  have mc : Measurable fun z : ℝ × logSpace K => cc t z.2 := (cc_cont.comp continuous_snd).measurable
  have me : Measurable fun z : ℝ × logSpace K => cexp (s * z.1) := by fun_prop
  have Tm (x) : AEStronglyMeasurable (T x) volume := (me.mul (mc.mul (mb.mul (continuous_const.mul
    ((G_cont p).comp₂ (AA K).continuous continuous_const)).measurable))).aestronglyMeasurable
  have Ti (x) : Integrable (T x) := (Bi.const_mul _).mono' (Tm x) (.of_forall (Tb x))
  have Ts (z : ℝ × logSpace K) : HasSum (fun x => T x z) (cexp (s * z.1) * (cc t z.2 * (β z.2 * thetaWithoutConstantTerm p Φ (AA K z)))) :=
    (((hasSum_thetaNonzero₂ h p _).mul_left _).mul_left _).mul_left _
  have a := a1.add a2
  have S := hasSum_integral_of_dominated_convergence (fun x z => (ρ1 x + ρ2 x) * B z) Tm (fun x => .of_forall (Tb x))
    (.of_forall fun z => a.mul_right _) (by simp only [tsum_mul_right]; exact Bi.const_mul _) (.of_forall Ts)
  have Si : Integrable fun z : ℝ × logSpace K => cexp (s * z.1) * (cc t z.2 * (β z.2 * thetaWithoutConstantTerm p Φ (AA K z))) :=
    (Bi.const_mul _).mono' (me.mul (mc.mul (mb.mul ((continuous_thetaNonzero₂ h p).comp (AA K).continuous).measurable))).aestronglyMeasurable
      (.of_forall fun z => (Ts z).norm_le_of_bounded (a.hasSum.mul_right _) fun x => Tb x z)
  rw [Measure.volume_eq_prod, integral_prod _ Si, ← Measure.volume_eq_prod] at S
  simp only [integral_const_mul] at S
  refine ((qe (IntegerUnitsSubgroup K)).hasSum_iff.2 S).prod_fiberwise fun q => ?_
  let φ : ℝ × logSpace K → ℂ := fun z => Φ (q.out : Kˣ) *
    (GG p (AA K z) (mixedEmbedding K (q.out : Kˣ)) * (cexp (s * nu (AA K z)) * el t (AA K z)))
  let U : IntegerUnitsSubgroup K → ℝ × logSpace K → ℂ := fun e z => β (z.2 - lam ((e : Kˣ) : K)) * φ z
  have TU (e : IntegerUnitsSubgroup K) (z) : U e z = T (qe (IntegerUnitsSubgroup K) (q, e)) (z - (0, lam ((e : Kˣ) : K))) := by
    obtain ⟨e, he⟩ := e
    have := hi e he (q.out : Kˣ)
    obtain ⟨ε, rfl⟩ := he
    have e1 : AA K (0, lam ((Units.map (algebraMap (𝓞 K) K).toMonoidHom ε : Kˣ) : K)) =
        lg ((Units.map (algebraMap (𝓞 K) K).toMonoidHom ε : Kˣ) : K) := splittingInverse_unit ε
    have e3 : ∀ l, cc t (z.2 - l) = el t (AA K z) * el (-t) (AA K (0, l)) := fun l => by
      rw [sub_eq_add_neg, cc_add, ← cc_neg, el_AA_of_sum_eq_zero ht z]; rfl
    change _ = T (q.out * _) _
    simp only [T, U, φ, Units.val_mul, mul_comm (q.out : Kˣ).1, map_mul, G_unit p _ (Units.ne_zero _), map_sub, e1,
      logNorm_splittingInverse₂, Prod.fst_sub, Prod.snd_sub, sub_zero, e3]
    erw [sub_add_cancel]
    rw [← this, sg]; ring
  have Ui (e) : Integrable (U e) := by rw [funext (TU e)]; exact (Ti _).comp_sub_right _
  have := hasSum_integral_of_summable_integral_norm Ui (by
    have e (x c) : ∫ z, ‖T x (z - c)‖ = ∫ z, ‖T x z‖ := integral_sub_right_eq_self (fun z => ‖T x z‖) c
    simp only [TU, e]
    refine .of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun e => ?_)
      ((a.comp_injective ((qe (IntegerUnitsSubgroup K)).injective.comp (Prod.mk_right_injective q))).mul_right (∫ z, B z))
    rw [← integral_const_mul]
    exact integral_mono (Ti _).norm (Bi.const_mul _) (Tb _))
  have e2 (z) : ∑' e, U e z = wK K * φ z := ((hasSum_ofReal.2 (H.2.2.2 z.2)).mul_right (φ z)).tsum_eq
  simp only [e2] at this
  simp only [TU, integral_sub_right_eq_self, φ, integral_const_mul] at this
  rw [hJ fun u => GG p u (mixedEmbedding K (q.out : Kˣ)) * (cexp (s * nu u) * el t u),
    integral_gaussian_eq_twistedGammaFactor p t (Units.ne_zero _) (by linarith)] at this
  convert this using 1
  · rfl
  · rw [DtT]; ring
end LocalCoefficients.GlobalHeckeLFunctions
end
end
section
open MeasureTheory Set Complex NumberField NumberField.InfinitePlace NumberField.mixedEmbedding WeilDeligneTheory.F
open scoped Real Classical Pointwise
noncomputable section
namespace LocalCoefficients.GlobalHeckeLFunctions
open ClassFieldsTheory ClassFieldsTheory.Th
attribute [-instance] AutomorphicRepresentationsGL.instFintypeRP AutomorphicRepresentationsGL.instFintypeCP
variable {K : Type} [Field K] [NumberField K]
open NumberField.Units NumberField.Units.dirichletUnitTheorem Filter Asymptotics
variable {Φ : K → ℂ} {V : Subgroup Kˣ} {β : logSpace K → ℝ} {t : RealInfinitePlace₂ K → ℝ}
def Str (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C
def HasQuadraticGrowthInStrips (f : ℂ → ℂ) : Prop := ∀ a b : ℝ, ∃ C : ℝ, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖f s‖ ≤ C * (1 + ‖s‖) ^ 2
lemma HasQuadraticGrowthInStrips.add {f g} (hf : HasQuadraticGrowthInStrips f) (hg : HasQuadraticGrowthInStrips g) : HasQuadraticGrowthInStrips fun s => f s + g s := fun a b => by
  obtain ⟨C, h⟩ := hf a b; obtain ⟨D, k⟩ := hg a b
  exact ⟨C + D, fun s x y => (norm_add_le _ _).trans (by linarith [h s x y, k s x y])⟩
lemma HasQuadraticGrowthInStrips.mul {f g} (hf : Str f) (hg : HasQuadraticGrowthInStrips g) : HasQuadraticGrowthInStrips fun s => f s * g s := fun a b => by
  obtain ⟨C, h⟩ := hf a b; obtain ⟨D, k⟩ := hg a b
  refine ⟨C * D, fun s x y => ?_⟩
  rw [norm_mul, mul_assoc]
  exact mul_le_mul (h s x y) (k s x y) (norm_nonneg _) ((norm_nonneg _).trans (h s x y))
lemma HasQuadraticGrowthInStrips.sum {I : Type} (S : Finset I) {f : I → ℂ → ℂ} (h : ∀ i, HasQuadraticGrowthInStrips (f i)) : HasQuadraticGrowthInStrips fun s => ∑ i ∈ S, f i s := by
  induction S using Finset.induction_on with
  | empty => exact fun a b => ⟨0, by simp⟩
  | insert a S ha ih => simp only [Finset.sum_insert ha]; exact (h a).add ih
lemma Str.const (c : ℂ) : Str fun _ => c := fun _ _ => ⟨‖c‖, fun _ _ _ => le_rfl⟩
lemma Str.mul {f g} (hf : Str f) (hg : Str g) : Str fun s => f s * g s := fun a b => by
  obtain ⟨C, h⟩ := hf a b; obtain ⟨D, k⟩ := hg a b
  refine ⟨C * D, fun s x y => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h s x y) (k s x y) (norm_nonneg _) ((norm_nonneg _).trans (h s x y))
lemma Str.exp (r : ℝ) : Str fun s => cexp (r * s) := fun a b => ⟨Real.exp (|r| * (|a| + |b|)), fun s x y => by
  rw [norm_exp, re_ofReal_mul, Real.exp_le_exp]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]; gcongr
  exact abs_le.2 ⟨by linarith [neg_abs_le a, abs_nonneg b], by linarith [le_abs_self b, abs_nonneg a]⟩⟩
lemma str_L (P : WeakFEPair ℂ) : Str P.Λ₀ := fun a b => by
  have h (s) : MellinConvergent P.f_modif s := (P.isStrongFEPair_toStrongFEPair.hasMellin s).1
  have i := (h a).norm.add (h b).norm
  refine ⟨_, fun s x y => norm_integral_le_of_norm_le i ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
  simp only [Pi.add_apply, _root_.norm_smul, norm_cpow_eq_rpow_re_of_pos hr, sub_re, one_re, ofReal_re, ← add_mul]
  gcongr
  rcases le_total r 1 with l | l
  · exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hr l (by linarith)) (by positivity)
  · exact le_add_of_nonneg_of_le (by positivity) (Real.rpow_le_rpow_of_exponent_le l (by linarith))
lemma PG_ent_weakFEPair (P : WeakFEPair ℂ) : HasQuadraticGrowthInStrips (ent P) := by
  have n (s : ℂ) : ‖1 - s‖ ≤ 1 + ‖s‖ := (norm_sub_le _ _).trans (by simp)
  have h1 : HasQuadraticGrowthInStrips fun s => s * (1 - s) := fun _ _ => ⟨1, fun s _ _ => by
    rw [norm_mul]; nlinarith [n s, norm_nonneg s, norm_nonneg (1 - s)]⟩
  have h2 : HasQuadraticGrowthInStrips fun s => 1 - s := fun _ _ => ⟨1, fun s _ _ => by nlinarith [n s, norm_nonneg s]⟩
  have h3 : HasQuadraticGrowthInStrips fun s => s := fun _ _ => ⟨1, fun s _ _ => by nlinarith [norm_nonneg s]⟩
  have := ((HasQuadraticGrowthInStrips.mul (str_L P) h1).add (HasQuadraticGrowthInStrips.mul (.const (-P.f₀)) h2)).add (HasQuadraticGrowthInStrips.mul (.const (-(P.ε * P.g₀))) h3)
  convert this using 2; rw [ent]; ring
lemma FT_unit_mul_mul_inv_eq {N : ℕ} (h : Lev N Φ) {a b : ℂ} (s : a * b = 1) (ε : (𝓞 K)ˣ) (hε : ∀ x, Φ (ε * x) * a = Φ x) (y : K) :
    FT N Φ (ε * y) * b = FT N Φ y := by
  have := finite_integersModSquare₂ (K := K) h.1
  have := Fintype.ofFinite (IntegersModSquare₂ K N)
  have c : (∀ a : 𝓞 K, eT (N * a * (ε * y)) = 1) ↔ ∀ a : 𝓞 K, eT (N * a * y) = 1 := by
    refine ⟨fun H a => ?_, fun H a => ?_⟩
    · have := H (a * (ε⁻¹ : (𝓞 K)ˣ))
      have e : (((ε⁻¹ : (𝓞 K)ˣ) : 𝓞 K) : K) * ε = 1 := by
        rw [RingOfIntegers.coe_eq_algebraMap, ← map_mul]; simp
      rw [← this]; congr 1; push_cast
      linear_combination -(N * a * y) * e
    · rw [← H (a * ε)]; congr 1; push_cast; ring
  unfold FT
  rw [c]
  split_ifs with H
  · rw [mul_assoc]; congr 1
    simp only [finsum_eq_sum_of_fintype]
    rw [← Equiv.sum_comp (Units.map (Ideal.Quotient.mk (Ideal.span {(N : 𝓞 K) ^ 2})).toMonoidHom ε).mulLeft
      fun j : IntegersModSquare₂ K N => Φ (((Quotient.out j : 𝓞 K) : K) / N) * (eT (((Quotient.out j : 𝓞 K) : K) / N * y) : ℂ),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    obtain ⟨c, hc⟩ := red h.1 ((ε : 𝓞 K) * Quotient.out j)
    rw [map_mul, Ideal.Quotient.mk_out] at hc
    erw [hc]
    rw [h.2.2, add_mul, AddChar.map_add_eq_mul, H, mul_one, ← hε]
    have e1 : (((ε : 𝓞 K) * Quotient.out j : 𝓞 K) : K) / N = ε * (((Quotient.out j : 𝓞 K) : K) / N) := by
      push_cast; ring
    rw [e1, show ((Quotient.out j : 𝓞 K) : K) / N * (ε * y) = ε * (((Quotient.out j : 𝓞 K) : K) / N) * y by ring]
    rw [mul_right_comm, mul_assoc (Φ _), s, mul_one]
  · simp
lemma sg_mul_sg_neg (p : Finset (RealInfinitePlace₂ K)) {e : K} (he : e ≠ 0) : sg p t e * sg p (-t) e = 1 := by
  rw [sg, sg, mul_mul_mul_comm, sgn_sq p he, neg_neg, el_neg_left, ← el_add_right, neg_add_cancel, el_zero_right, mul_one]
def F0T (p : Finset (RealInfinitePlace₂ K)) (t : RealInfinitePlace₂ K → ℝ) (Φ : K → ℂ) (β : logSpace K → ℝ) : ℂ :=
  (∫ h, cc t h * β h) * (Φ 0 * if p = ∅ then 1 else 0)
def TwistedThetaIntegrand (p : Finset (RealInfinitePlace₂ K)) (t : RealInfinitePlace₂ K → ℝ) (Φ : K → ℂ) (β : logSpace K → ℝ) (r : ℝ) : ℂ :=
  GsT p t Φ β (Real.log r) + F0T p t Φ β
lemma twistedThetaIntegrand_eq_integral (h : Good Φ) (H : Wt V β) (p r) : TwistedThetaIntegrand p t Φ β r = ∫ h, cc t h * (β h * th p Φ (AA K (Real.log r, h))) := by
  have i : Integrable fun h => cc t h * (β h : ℂ) := H.int.ofReal.mono
    (cc_cont.aestronglyMeasurable.mul (measurable_ofReal.comp H.1).aestronglyMeasurable) (.of_forall fun _ => (cc_mul _ _).le)
  rw [TwistedThetaIntegrand, F0T, GsT, ← integral_mul_const, ← integral_add (integrable_twisted_theta h H p _) (i.mul_const _)]
  congr 1; ext a; simp only [thetaWithoutConstantTerm]; ring
lemma locallyIntegrableOn_twistedThetaIntegrand (h : Good Φ) (H : Wt V β) (p) : LocallyIntegrableOn (TwistedThetaIntegrand p t Φ β) (Ioi 0) :=
  ContinuousOn.locallyIntegrableOn (((continuous_GsT h H p).comp_continuousOn
    (Real.continuousOn_log.mono fun _ hx => ne_of_gt hx)).add continuousOn_const) measurableSet_Ioi
def twistedThetaFEPair {N : ℕ} (h : Lev N Φ) (H : Wt V β) (p : Finset (RealInfinitePlace₂ K)) (t : RealInfinitePlace₂ K → ℝ) : WeakFEPair ℂ where
  f := TwistedThetaIntegrand p t Φ β
  g := TwistedThetaIntegrand p (-t) (FT N Φ) fun h => β (-h)
  k := 1
  ε := I ^ p.card
  f₀ := F0T p t Φ β
  g₀ := F0T p (-t) (FT N Φ) fun h => β (-h)
  hf_int := locallyIntegrableOn_twistedThetaIntegrand (HasLevel₃.good h) H p
  hg_int := locallyIntegrableOn_twistedThetaIntegrand (HasLevel₃.good_fourierTransform h) H.neg p
  hk := one_pos
  hε := pow_ne_zero _ I_ne_zero
  h_feq x hx := by
    rw [twistedThetaIntegrand_eq_integral (HasLevel₃.good h) H, twistedThetaIntegrand_eq_integral (HasLevel₃.good_fourierTransform h) H.neg, smul_eq_mul, ← integral_const_mul, ← integral_neg_eq_self]
    congr 1; ext a
    rw [theta_functional_equation h, logNorm_splittingInverse₂, ← map_neg, one_div, Real.log_inv, Prod.neg_mk, neg_neg, neg_neg, Real.exp_log hx, Real.rpow_one,
      cc_neg]
    ring
  hf_top r := by simpa [TwistedThetaIntegrand] using GsT_log_isBigO_rpow (HasLevel₃.good h) H p r
  hg_top r := by simpa [TwistedThetaIntegrand] using GsT_log_isBigO_rpow (HasLevel₃.good_fourierTransform h) H.neg p r
lemma twistedGammaFactor_ne_zero (p : Finset (RealInfinitePlace₂ K)) {s : ℂ} (hs : 0 < s.re) : TwistedGammaFactor p t s ≠ 0 := by
  refine mul_ne_zero (pow_ne_zero _ ?_) (Finset.prod_ne_zero_iff.2 fun w _ => Gammaℝ_ne_zero_of_re_pos ?_)
  · rw [← Gammaℝ_mul_Gammaℝ_add_one]
    exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs) (Gammaℝ_ne_zero_of_re_pos (by simp; linarith))
  · split_ifs <;> simp <;> linarith
lemma wt_ind : Wt (IntegerUnitsSubgroup K) ind := by
  obtain ⟨R, hR⟩ := (show Bornology.IsBounded (UnitLatticeFundamentalDomain K) from ZSpan.fundamentalDomain_isBounded _).exists_norm_le
  refine ⟨measurable_one.indicator (ZSpan.fundamentalDomain_measurableSet _), ⟨1, fun h => ?_⟩,
    ⟨R, fun h hh => hR _ (mem_of_indicator_ne_zero hh)⟩, hasSum_units_indicator⟩
  unfold ind; by_cases H : h ∈ UnitLatticeFundamentalDomain K <;> simp [H]
lemma int_ind : ∫ h, cc t h * ind h = ∫ h in UnitLatticeFundamentalDomain K, cc t h := by
  rw [← integral_indicator (show MeasurableSet (UnitLatticeFundamentalDomain K) from ZSpan.fundamentalDomain_measurableSet _)]
  congr 1; ext h; unfold ind; by_cases H : h ∈ UnitLatticeFundamentalDomain K
  · rw [indicator_of_mem H, indicator_of_mem H]; simp
  · rw [indicator_of_notMem H, indicator_of_notMem H]; simp
lemma int_zero (ht : ∑ w, t w = 0) (t0 : t ≠ 0) (h : ∀ ε : (𝓞 K)ˣ, cc t (lam (ε : K)) = 1) :
    ∫ h in UnitLatticeFundamentalDomain K, cc t h = 0 := by
  obtain ⟨w, hw⟩ := Function.ne_iff.1 t0
  obtain ⟨z, hz⟩ := (AA K).surjective (Pi.single w.1 (π / t w))
  have e : cc t z.2 = -1 := by
    rw [cc, ← el_AA_of_sum_eq_zero ht, hz, el, Finset.sum_eq_single w (fun v _ hv => by
      rw [Pi.single_eq_of_ne fun e => hv (Subtype.ext e), mul_zero]) (by simp), Pi.single_eq_same,
      mul_div_cancel₀ _ hw, mul_comm, exp_pi_mul_I]
  have F := ZLattice.isAddFundamentalDomain (basisUnitLattice K) volume
  have : VAddInvariantMeasure (unitLattice K) (logSpace K) volume :=
    inferInstanceAs (VAddInvariantMeasure (unitLattice K).toAddSubgroup (logSpace K) volume)
  have := F.setIntegral_eq (F.vadd_of_comm z.2) (f := cc t) (by
    rintro ⟨_, ε, -, rfl⟩ x
    exact (cc_add _ _).trans ((congrArg (· * _) (h ε.toMul)).trans (one_mul _)))
  rw [← image_vadd, (measurePreserving_vadd z.2 volume).setIntegral_image_emb (measurableEmbedding_const_vadd _)] at this
  simp only [vadd_eq_add, cc_add, e, integral_const_mul] at this
  change ∫ h in UnitLatticeFundamentalDomain K, cc t h = -1 * ∫ h in UnitLatticeFundamentalDomain K, cc t h at this
  linear_combination this / 2
theorem thetaT (K : Type) [Field K] [NumberField K] : ∃ c : ℂ, c ≠ 0 ∧
  ∀ (N : ℕ) (Φ : K → ℂ) (p : Finset (RealInfinitePlace₂ K)) (t : RealInfinitePlace₂ K → ℝ), Lev N Φ → ∑ w, t w = 0 →
  (∀ e ∈ IntegerUnitsSubgroup K, ∀ x, Φ (e * x) * sg p t (e : K) = Φ x) → ∃ f g : ℂ → ℂ, Differentiable ℂ f ∧ Differentiable ℂ g ∧
    HasQuadraticGrowthInStrips f ∧ HasQuadraticGrowthInStrips g ∧ (∀ s : ℂ, 1 < s.re → f s = s * (1 - s) * TwistedGammaFactor p t s * ∑' q, DtT p t Φ s q ∧
      g s = s * (1 - s) * TwistedGammaFactor p (-t) s * ∑' q, DtT p (-t) (FT N Φ) s q) ∧
    (∀ s, f s = Complex.I ^ p.card * g (1 - s)) ∧ f 1 = if p = ∅ ∧ t = 0 then c * FT N Φ 0 else 0 := by
  obtain ⟨J, J0, hJ⟩ := integral_comp_splittingInverse (K := K)
  set κ : ℂ := wK K * J * c0 K with hκ
  have κ0 : κ ≠ 0 := mul_ne_zero (mul_ne_zero (by exact_mod_cast torsionCount_pos.ne') (by exact_mod_cast J0.ne')) c0_ne
  refine ⟨-(volume.real (UnitLatticeFundamentalDomain K) : ℝ) / κ, div_ne_zero (neg_ne_zero.2 (by exact_mod_cast vol_pos)) κ0,
    fun N Φ p t h ht hi => ?_⟩
  have H := wt_ind (K := K)
  have hi' : ∀ e ∈ IntegerUnitsSubgroup K, ∀ x, FT N Φ (e * x) * sg p (-t) (e : K) = FT N Φ x := fun e he => by
    have := hi e he
    obtain ⟨ε, rfl⟩ := he
    exact FT_unit_mul_mul_inv_eq h (sg_mul_sg_neg p (Units.ne_zero _)) ε this
  have key {Ψ : K → ℂ} {γ} {t} (ht : ∑ w, t w = 0) (g : Good Ψ) (Hγ : Wt (IntegerUnitsSubgroup K) γ)
      (i : ∀ e ∈ IntegerUnitsSubgroup K, ∀ x, Ψ (e * x) * sg p t (e : K) = Ψ x) {s : ℂ} (hs : 1 < s.re) :
      κ⁻¹ * (s * (1 - s) * (∫ τ : ℝ, cexp (s * τ) * GsT p t Ψ γ τ)) =
        s * (1 - s) * TwistedGammaFactor p t s * ∑' q, DtT p t Ψ s q := by
    have := unfoldT g Hγ p ht i hJ hs
    rw [← this.tsum_eq, tsum_mul_left, ← hκ]; field_simp
  refine ⟨fun s => κ⁻¹ * ent (twistedThetaFEPair h H p t) s, fun s => κ⁻¹ * ent (twistedThetaFEPair h H p t).symm s, (ent_diff _).const_mul _,
    (ent_diff _).const_mul _, .mul (.const _) (PG_ent_weakFEPair _), .mul (.const _) (PG_ent_weakFEPair _), fun s hs => ⟨?_, ?_⟩, fun s => ?_, ?_⟩
  · rw [← key ht (HasLevel₃.good h) H hi hs, ← ent_eq (twistedThetaFEPair h H p t) rfl (fun r => add_sub_cancel_right _ _) hs]
  · rw [← key (t := -t) (by simp [ht]) (HasLevel₃.good_fourierTransform h) H.neg hi' hs,
      ← ent_eq (twistedThetaFEPair h H p t).symm rfl (fun r => add_sub_cancel_right _ _) hs]
  · simp only [entireCompletion_functional_equation (twistedThetaFEPair h H p t) rfl s, mul_left_comm κ⁻¹]; rfl
  · have e : ∫ h, cc (-t) h * ind (-h) = ∫ h in UnitLatticeFundamentalDomain K, cc t h := by
      rw [← int_ind, ← integral_neg_eq_self]; simp only [cc_neg, neg_neg]
    have e1 : ent (twistedThetaFEPair h H p t) 1 = -(I ^ p.card * F0T p (-t) (FT N Φ) fun h => ind (-h)) := by simp [ent, twistedThetaFEPair]
    simp only [e1, F0T, e]
    by_cases hp : p = ∅
    · by_cases t0 : t = 0
      · simp [hp, t0, cc, el]; ring
      · by_cases z : FT N Φ 0 = 0
        · simp [z]
        rw [int_zero ht t0 fun ε => ?_]
        · simp [t0]
        have := hi' _ ⟨ε, rfl⟩ 0
        rw [mul_zero, mul_eq_left₀ z, hp, sg, neg_neg, sgn, Finset.prod_empty, one_mul] at this
        rw [cc, splittingInverse_unit]; exact this
    · simp [hp]
end LocalCoefficients.GlobalHeckeLFunctions
end
end
