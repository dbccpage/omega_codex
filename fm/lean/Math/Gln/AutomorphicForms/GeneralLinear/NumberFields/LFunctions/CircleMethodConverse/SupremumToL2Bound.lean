import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.EigenformsTotal
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.ConvolutionAction
import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.CircleMethodConverse.MomentBound
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion

noncomputable section
namespace GeneralLinearForms.Arcs
open NumberField GaussianFoundations.Ideles RamanujanBound.Statement RamanujanBound.Cusp RamanujanBound.Change Automorphic.Tate Matrix Filter Topology Grand.Cusp
open MeasureTheory hiding integral
open Grand.Edge (Mat IsBruhat hat power)
open Grand.Jacquet (RealMat realMat cellTest Fits)
open scoped Classical ENNReal ComplexConjugate ContDiff Pointwise InnerProductSpace
variable {E : Type} [Field E] [NumberField E] {r n : ℕ}

namespace CuspThetaTotality
open Spectral EigenvectorTotality ActionOperators
open scoped FourierTransform
variable {𝒜 : Set (Place E → Fin r → ℂ)}

def prodsIn (P : (ℝ → ℂ) → Prop) (𝒜 : Set (Place E → Fin r → ℂ)) : Set (L2 r E) := {w | ∃ (η : ℝ → ℂ) (α : Place E → Fin r → ℂ) (f : _),
  P η ∧ HasCompactSupport η ∧ α ∈ 𝒜 ∧ InClass α f ∧ Spectral.Rep w fun g => η (detPos g) * f g}

def Twists (𝒜 : Set (Place E → Fin r → ℂ)) : Prop := ∀ α ∈ 𝒜, ∀ s : ℂ, s.re = 0 → (fun v i => placeNormNegPow v s * α v i) ∈ 𝒜

theorem norm_le_of_rep {w y : L2 r E} {φ ψ : GA r E → ℂ} (hw : Rep w φ) (hy : Rep y ψ) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ g, ‖φ g‖ ≤ c * ‖ψ g‖) : ‖w‖ ≤ c * ‖y‖ := by
  have h1 := (hy.smul (c : ℂ)).enorm
  have h2 : eLpNorm φ 2 (vol r E) ≤ eLpNorm (fun g => (c : ℂ) * ψ g) 2 (vol r E) :=
    eLpNorm_mono ((Lp.aestronglyMeasurable (toLp w)).congr hw.ae) fun g => by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hc]; exact h g
  rw [h1, hw.enorm, enorm_le_iff_norm_le, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc] at h2
  exact h2

theorem smooth_dense : prodsIn Continuous 𝒜 ⊆ closure (prodsIn (ContDiff ℝ ∞) 𝒜) := by
  rintro w ⟨η, α, f, hη, hs, hα, hf, hw⟩
  obtain ⟨T, hT0, hT⟩ := hs.isCompact.isBounded.subset_closedBall_lt 0 0
  let b : ContDiffBump (0 : ℝ) := ⟨T, T + 1, hT0, by linarith⟩
  have hb : ContDiff ℝ ∞ fun t => (b t : ℂ) := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hbs : HasCompactSupport fun t => (b t : ℂ) := b.hasCompactSupport.comp_left Complex.ofReal_zero
  obtain ⟨y, hy⟩ := exists_prod hb.continuous hbs hf
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hδ : 0 < ε / (‖y‖ + 1) := by positivity
  obtain ⟨u, hu, hd⟩ := (hs.uniformContinuous_of_continuous hη).exists_contDiff_dist_le hδ
  obtain ⟨z, hz⟩ := exists_prod (η := fun t => b t * u t) (hb.mul hu).continuous hbs.mul_right hf
  refine ⟨z, ⟨_, α, f, hb.mul hu, hbs.mul_right, hα, hf, hz⟩, ?_⟩
  have h1 := norm_le_of_rep (hw.add (hz.smul (-1))) hy hδ.le fun g => by
    have : η (detPos g) = b (detPos g) * η (detPos g) := by
      by_cases h : η (detPos g) = 0
      · rw [h, mul_zero]
      · rw [b.one_of_mem_closedBall (hT (subset_tsupport _ h))]; simp
    have e : η (detPos g) * f g + -1 * (b (detPos g) * u (detPos g) * f g) = (η (detPos g) - u (detPos g)) * (b (detPos g) * f g) := by
      conv_lhs => rw [this]
      ring
    rw [e, norm_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [← dist_eq_norm, dist_comm]; exact (hd _).le
  rw [dist_eq_norm, sub_eq_add_neg, ← neg_one_smul ℂ z]
  refine h1.trans_lt ?_
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith

theorem closure_smooth : (Submodule.span ℂ (prodsIn Continuous 𝒜)).topologicalClosure ≤
    (Submodule.span ℂ (prodsIn (ContDiff ℝ ∞) 𝒜)).topologicalClosure :=
  Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 (smooth_dense.trans (closure_mono Submodule.subset_span)))
    (Submodule.isClosed_topologicalClosure _)

def Fam (𝒜 : Set (Place E → Fin r → ℂ)) (A : ℝ) (F : ℝ → GA r E → ℂ) : Prop :=
  Continuous (Function.uncurry F) ∧ ∀ t, IsUniformlyBoundedBy (F t) A ∧ ∃ α ∈ 𝒜, InClass α (F t)

def mix (a : ℝ → ℂ) (F : ℝ → GA r E → ℂ) (g : GA r E) : ℂ := ∫ t, a t * F t g

theorem le_mix {A : ℝ} {F : ℝ → GA r E → ℂ} (hF : Fam 𝒜 A F) {a : ℝ → ℂ} (ha : Integrable a) : IsUniformlyBoundedBy (mix a F) ((∫ t, ‖a t‖) * A) := by
  intro g
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le (ha.norm.mul_const A) (.of_forall fun x => ?_)
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hF.2 _).1 _) (norm_nonneg _)

theorem isBoundedContinuous_mix {A : ℝ} {F : ℝ → GA r E → ℂ} (hF : Fam 𝒜 A F) {a : ℝ → ℂ} (ha : Integrable a) : Bc (mix a F) := by
  refine ⟨?_, _, le_mix hF ha⟩
  refine continuous_of_dominated (bound := fun x => ‖a x‖ * A)
    (fun g => ha.1.mul (hF.1.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    (fun g => .of_forall fun x => ?_) (ha.norm.mul_const A)
    (.of_forall fun x => continuous_const.mul (hF.1.comp (continuous_const.prodMk continuous_id)))
  rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hF.2 _).1 _) (norm_nonneg _)

theorem act_mix {A : ℝ} {F : ℝ → GA r E → ℂ} (hF : Fam 𝒜 A F) {a : ℝ → ℂ} (ha : Integrable a) {k : GA r E → ℂ}
    (hk : Integrable k .haar) : act k (mix a F) = mix a fun t => act k (F t) := by
  ext g
  have hi : Integrable (fun p : GA r E × ℝ => k p.1 * a p.2 * F p.2 (g * p.1)) (Measure.haar.prod volume) :=
    (hk.mul_prod ha).mul_bdd (c := A) (hF.1.comp (continuous_snd.prodMk (continuous_const.mul continuous_fst))).aestronglyMeasurable
      (.of_forall fun p => (hF.2 _).1 _)
  have := integral_integral_swap (f := fun x t => k x * a t * F t (g * x)) hi
  simp only [act, mix, ← integral_const_mul, ← mul_assoc]
  rw [this]
  congr 1; ext t; congr 1; ext x; ring

theorem fam_act (hc : St_class E) {A B : ℝ} {F : ℝ → GA r E → ℂ} (hF : Fam 𝒜 A F) {k : GA r E → ℂ} (h1 : Continuous k)
    (h2 : HasCompactSupport k) (h3 : ∃ m ≠ 0, ∀ κ ∈ Spectrum.principal r m E, ∀ x, k (κ * x) = k x)
    (hB : ∀ t, IsUniformlyBoundedBy (act k (F t)) B) : Fam 𝒜 B fun t => act k (F t) := by
  have hk : Integrable k .haar := h1.integrable_of_hasCompactSupport h2
  refine ⟨?_, fun t => ⟨hB t, ?_⟩⟩
  · refine continuous_of_dominated (F := fun (p : ℝ × GA r E) x => k x * F p.1 (p.2 * x)) (bound := fun x => ‖k x‖ * A)
      (fun g => hk.1.mul (hF.1.comp (continuous_const.prodMk (continuous_const.mul continuous_id))).aestronglyMeasurable)
      (fun g => .of_forall fun x => ?_) (hk.norm.mul_const A)
      (.of_forall fun x => continuous_const.mul (hF.1.comp (continuous_fst.prodMk (continuous_snd.mul continuous_const))))
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left ((hF.2 _).1 _) (norm_nonneg _)
  · obtain ⟨α, hα, h⟩ := (hF.2 t).2
    exact ⟨α, hα, hc.act r α k _ h1 h2 h3 h⟩

theorem exists_mix (hc : St_class E) (h𝒜 : Twists 𝒜) {w : L2 r E} (hw : w ∈ prodsIn (ContDiff ℝ ∞) 𝒜) :
    ∃ A > (0 : ℝ), ∃ F a, Fam 𝒜 A F ∧ Integrable a ∧ Rep w (mix a F) := by
  obtain ⟨η, α, f, hη, hs, hα, hf, hw⟩ := hw
  obtain ⟨hfc, A, hA⟩ := InClass.bc hf
  have hi : Integrable (𝓕 η) := by
    have := (𝓕 (hs.toSchwartzMap hη)).integrable (μ := volume)
    rwa [SchwartzMap.fourier_coe] at this
  have hinv := hη.continuous.fourierInv_fourier_eq (hη.continuous.integrable_of_hasCompactSupport hs) hi
  have hre : ∀ t : ℝ, (-((2 * Real.pi * t : ℝ) * Complex.I) : ℂ).re = 0 := fun t => by simp
  refine ⟨|A| + 1, by positivity, fun t g => power (-((2 * Real.pi * t : ℝ) * Complex.I)) g * f g, 𝓕 η, ⟨?_, fun t => ⟨fun g => ?_, _,
    h𝒜 α hα _ (hre t), hc.twist r α _ f (hre t) hf⟩⟩, hi, hw.congr fun g => ?_⟩
  · have := continuous_detPos (n := r) (E := E)
    unfold Function.uncurry power
    fun_prop
  · rw [norm_mul, power, Complex.norm_exp]
    simp only [neg_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero,
      Real.exp_zero, one_mul]
    linarith [hA g, le_abs_self A]
  · conv_lhs => rw [← hinv, Real.fourierInv_eq', ← integral_mul_const]
    unfold mix power
    congr 1; ext t
    rw [smul_eq_mul, mul_comm _ (𝓕 η t), mul_assoc]
    congr 3
    simp only [RCLike.inner_apply, conj_trivial]
    push_cast; ring

theorem thetas_total : (Submodule.span ℂ {y : L2 r E | ∃ κ, Bounded.IsKernel κ ∧ y = theta fun g => (κ g : ℂ)})ᗮ = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro w hw
  refine Rep.ext (rep_of_theta (φ := fun _ => 0) continuous_const.locallyIntegrable fun κ hκ => ?_) EigenvectorTotality.rep_zero
  rw [mem_orthogonal_span.1 hw _ ⟨κ, hκ, rfl⟩]; simp

theorem core (hc : St_class E) (h𝒜 : Twists 𝒜) {k : GA r E → ℂ} (h1 : Continuous k) (h2 : HasCompactSupport k)
    (h3 : ∃ m ≠ 0, ∀ κ ∈ Spectrum.principal r m E, ∀ x, k (κ * x) = k x ∧ k (x * κ) = k x) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hm : ∫ x, ‖k x‖ ∂.haar ≤ C) (h : ∀ α ∈ 𝒜, ∀ f, InClass α f → IsUniformlyBoundedBy f 1 → IsUniformlyBoundedBy (act k f) ε) :
    ∀ w ∈ (Submodule.span ℂ (prodsIn Continuous 𝒜)).topologicalClosure, ‖convolutionOperatorL2 k w‖ ≤ √(C * ε) * ‖w‖ := by
  have hk : Integrable k .haar := h1.integrable_of_hasCompactSupport h2
  obtain ⟨m, hm0, h3⟩ := h3
  have h' : ∀ α ∈ 𝒜, ∀ f, InClass α f → ∀ A > (0 : ℝ), IsUniformlyBoundedBy f A → IsUniformlyBoundedBy (act k f) (ε * A) := by
    intro α hα f hf A hA hle g
    have h4 := h α hα _ ((hc.lin r α ((A : ℂ)⁻¹) f 0).1 hf (hc.zero r α ∅).1) (fun g => by
      simp only [add_zero, Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA.le]
      rw [inv_mul_le_iff₀ hA, mul_one]; exact hle g) g
    have e : act k ((A : ℂ)⁻¹ • f + 0) g = (A : ℂ)⁻¹ * act k f g := by
      simp only [act, add_zero, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
      congr 1; ext x; ring
    rw [e, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hA.le, inv_mul_le_iff₀ hA] at h4
    linarith
  have hm' : ∫ x, ‖conj (k x⁻¹)‖ ∂.haar ≤ C := by
    simp only [Complex.norm_conj]
    rwa [integral_inv_eq_self (fun x => ‖k x‖)]
  intro w hw
  refine momentBound_holds _ (convolutionOperatorL2 k) (C * ε) _ _ (mul_pos hC hε) thetas_total ?_ w (closure_smooth hw)
  rintro y hy - ⟨κ, hκ, rfl⟩
  obtain ⟨A, hA, F, a, hF, ha, hy⟩ := exists_mix hc h𝒜 hy
  have key : ∀ i : ℕ, ∃ F, Fam 𝒜 ((C * ε) ^ i * A) F ∧ Rep (((star (convolutionOperatorL2 k) * convolutionOperatorL2 k) ^ i) y) (mix a F) := by
    intro i
    induction i with
    | zero => exact ⟨F, by simpa using hF, by simpa using hy⟩
    | succ i ih =>
      obtain ⟨F, hF, hy⟩ := ih
      have hF1 := fam_act hc hF h1 h2 ⟨m, hm0, fun κ hκ x => (h3 κ hκ x).1⟩ fun t =>
        h' _ (hF.2 t).2.choose_spec.1 _ (hF.2 t).2.choose_spec.2 _ (by positivity) (hF.2 t).1
      have hF2 := fam_act (B := (C * ε) ^ (i + 1) * A) hc hF1 (k := fun x => conj (k x⁻¹)) (Complex.continuous_conj.comp (h1.comp continuous_inv))
        ((h2.comp_homeomorph (Homeomorph.inv _)).comp_left (g := conj) (map_zero _))
        ⟨m, hm0, fun κ hκ x => by rw [_root_.mul_inv_rev, (h3 _ (inv_mem hκ) _).2]⟩ fun t g => by
          refine (le_act (int_flip hk) (hF1.2 t).1 g).trans ((mul_le_mul_of_nonneg_right hm' (by positivity)).trans (le_of_eq ?_))
          ring
      refine ⟨_, hF2, ?_⟩
      have r1 := rep_act hk (isBoundedContinuous_mix hF ha) hy
      rw [act_mix hF ha hk] at r1
      have r2 := rep_act (int_flip hk) (isBoundedContinuous_mix hF1 ha) r1
      rw [act_mix hF1 ha (int_flip hk), ← star_convolutionOperatorL2 hk] at r2
      rw [pow_succ']
      exact r2
  have hκi : Integrable κ .haar := hκ.1.integrable_of_hasCompactSupport hκ.2
  refine ⟨(∫ g, ‖κ g‖ ∂.haar) * ((∫ t, ‖a t‖) * A), fun i => ?_⟩
  obtain ⟨F, hF, hy⟩ := key i
  rw [(nice hκ).inner hy]
  refine (norm_integral_le_of_norm_le (hκi.norm.mul_const ((∫ t, ‖a t‖) * ((C * ε) ^ i * A))) (.of_forall fun g => ?_)).trans (le_of_eq ?_)
  · rw [norm_mul, Complex.norm_conj, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (le_mix hF ha g) (norm_nonneg _)
  · rw [integral_mul_const]; ring

end CuspThetaTotality

end GeneralLinearForms.Arcs
