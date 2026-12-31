import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.AnalyticNewvectors.DerivativeWords

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology FourierTransform

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Proofs₂.NearIdentityTestVectors
open GeneralLinearForms.ConverseTheoremPreliminaries (IsTrivialOffPlaces nm)
open GeneralLinearForms.WhittakerRays (act)
open GeneralLinearForms.DeterminantOperators (sS uS)
variable {k : Type} [Field k] [NumberField k] {m n : ℕ}

namespace Fam
open DerivativeWords
open SmoothVectorOrbitMap (Bump)
variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {b : Y → ℂ} {τ : Y → ArchimedeanMatrix₂ k n} {w : AdelicBoundedContinuous k n}

theorem cont {Z V : Type} [TopologicalSpace Z] [NormedAddCommGroup V] [NormedSpace ℂ V] {β : Z → ℂ} {F : Z → V} (h : Continuous β)
    (h' : ∀ z ∈ tsupport β, ContinuousAt F z) : Continuous fun z => β z • F z :=
  continuous_of_tsupport fun z hz => h.continuousAt.smul (h' z (tsupport_smul_subset_left _ _ hz))
theorem bump_d (h : Bump b τ) (e : Y) : Bump (fun x => fderiv ℝ b x e) τ :=
  ⟨(h.1.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const, h.2.1.fderiv_apply ℝ e, fun x hx => h.2.2 x (tsupport_fderiv_apply_subset ℝ e hx)⟩
theorem bump_mul (h : Bump b τ) {c : Y → ℂ} (hc : ∀ x ∈ tsupport b, ∀ r : ℕ, ContDiffAt ℝ r c x) : Bump (fun x => c x * b x) τ :=
  ⟨contDiff_infty.2 fun r => contMDiff_iff_contDiff.1 (contMDiff_of_tsupport fun x hx => ContDiffAt.contMDiffAt
    ((hc x (tsupport_mul_subset_right hx) r).mul (contDiff_infty.1 h.1 r).contDiffAt)), h.2.1.mul_left,
    fun x hx => h.2.2 x (tsupport_mul_subset_right hx)⟩
theorem bump_inv (h : Bump b τ) {x} (hx : x ∈ tsupport b) (r : ℕ) : ContDiffAt ℝ r (fun x => Ring.inverse (τ x)) x := by
  have := FiniteDimensional.complete ℝ (ArchimedeanMatrix₂ k n)
  obtain ⟨⟨g, e⟩, c⟩ := h.2.2 x hx
  exact ContDiffAt.comp (g := Ring.inverse) x (e ▸ contDiffAt_ringInverse ℝ g) (c r)
theorem at_unit {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {F : ArchimedeanMatrix₂ k n → V} (s : ContDiffOn ℝ ∞ F {y | IsUnit y}) {y} (h : IsUnit y) (r : ℕ) :
    ContDiffAt ℝ r F y := by
  obtain ⟨g, rfl⟩ := h
  exact (s.contDiffAt (SmoothVectorOrbitMap.nh g)).of_le (by exact_mod_cast le_top)
theorem orb_le (w : AdelicBoundedContinuous k n) (y) : ‖orb w y‖ ≤ ‖w‖ := by
  unfold orb; split_ifs
  exacts [norm_rightTranslate_le₄ _ _, by simp]

variable [MeasurableSpace Y] (μ : Measure Y)
def fam (b : Y → ℂ) (τ : Y → ArchimedeanMatrix₂ k n) (w : AdelicBoundedContinuous k n) : AdelicBoundedContinuous k n := ∫ x, b x • orb w (τ x) ∂μ
theorem mem {V : Submodule ℂ (AdelicBoundedContinuous k n)} (h : Spc V) (hw : w ∈ V) : fam μ b τ w ∈ V :=
  SmoothVectorOrbitMap.int_mem V h.1 fun x => V.smul_mem _ (by unfold orb; split_ifs; exacts [(h.2 w hw).2 _, V.zero_mem])
variable [FiniteDimensional ℝ Y] [BorelSpace Y] [μ.IsAddHaarMeasure]
theorem intg {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (h : Bump b τ) {F : Y → V} (h' : ∀ x ∈ tsupport b, ContinuousAt F x) :
    Integrable (fun x => b x • F x) μ := (cont h.1.continuous h').integrable_of_hasCompactSupport h.2.1.smul_right
theorem integrable_bump_smul_orb (h : Bump b τ) (s : IsSmoothVector₃ w) : Integrable (fun x => b x • orb w (τ x)) μ := intg μ h fun x hx =>
  ContinuousAt.comp (g := orb w) (at_unit s (h.2.2 x hx).1 0).continuousAt ((h.2.2 x hx).2 0).continuousAt
theorem int_le {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] (h : Bump b τ) {F : Y → V} {A : ℝ} (h' : ∀ x ∈ tsupport b, ‖F x‖ ≤ A) :
    ‖∫ x, b x • F x ∂μ‖ ≤ (∫ x, ‖b x‖ ∂μ) * A := by
  rw [← integral_mul_const]
  refine norm_integral_le_of_norm_le ((h.1.continuous.integrable_of_hasCompactSupport h.2.1).norm.mul_const A) (.of_forall fun x => ?_)
  by_cases c : b x = 0
  · simp [c]
  · rw [norm_smul]; exact mul_le_mul_of_nonneg_left (h' x (subset_tsupport _ c)) (norm_nonneg _)
theorem parts (h : Bump b τ) (s : IsSmoothVector₃ w) (e : Y) : Integrable (fun x => b x • fderiv ℝ (orb w) (τ x) (fderiv ℝ τ x e)) μ ∧
    ∫ x, b x • fderiv ℝ (orb w) (τ x) (fderiv ℝ τ x e) ∂μ = -fam μ (fun x => fderiv ℝ b x e) τ w := by
  have i : Integrable (fun x => b x • fderiv ℝ (orb w) (τ x) (fderiv ℝ τ x e)) μ := intg μ h fun x hx =>
    (ContinuousAt.comp (g := fderiv ℝ (orb w)) ((at_unit s (h.2.2 x hx).1 1).fderiv_right (m := 0) (by simp)).continuousAt
      ((h.2.2 x hx).2 0).continuousAt).clm_apply
      ((((h.2.2 x hx).2 1).fderiv_right (m := 0) (by simp)).continuousAt.clm_apply continuousAt_const)
  exact ⟨i, integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable (B := ContinuousLinearMap.lsmul ℝ ℂ) (f := b) (f' := fderiv ℝ b)
    (g := fun x => orb w (τ x)) (g' := fun x => (fderiv ℝ (orb w) (τ x)).comp (fderiv ℝ τ x)) (integrable_bump_smul_orb μ (bump_d h e) s) i (integrable_bump_smul_orb μ h s)
    (fun x _ => (h.1.differentiable (by simp) x).hasFDerivAt) fun x hx =>
      ((at_unit s (h.2.2 x hx).1 1).differentiableAt (by simp)).hasFDerivAt.comp x (((h.2.2 x hx).2 1).differentiableAt (by simp)).hasFDerivAt⟩

variable [AdeleTopologyProperties k] (H : St_lie k)
include H
theorem integrable_bump_smul_wd_orb (h : Bump b τ) (s : IsSmoothVector₃ w) (L) : Integrable (fun x => b x • wd L (orb w (τ x))) μ := intg μ h fun x hx =>
  ContinuousAt.comp (g := fun y => wd L (orb w y)) (at_unit ((H.sm n w s).2.2 L) (h.2.2 x hx).1 0).continuousAt ((h.2.2 x hx).2 0).continuousAt
theorem sm (h : Bump b τ) (s : IsSmoothVector₃ w) : IsSmoothVector₃ (fam μ b τ w) ∧ ∀ L, wd L (fam μ b τ w) = ∫ x, b x • wd L (orb w (τ x)) ∂μ := by
  have := H.int n Y μ (fun x => b x • orb w (τ x)) (fun x => smoothVector_smul₃ H (smooth_orb H s _) _) fun L => by
    simpa only [wd_smul H (smooth_orb H s _)] using integrable_bump_smul_wd_orb μ H h s L
  simpa only [fam, wd_smul H (smooth_orb H s _)] using this
theorem nb {τ : Y → ArchimedeanMatrix₂ k (m + 1)} {w r t A} (h : Bump b τ) (s : IsSmoothVector₃ w) (h' : ∀ x ∈ tsupport b, IsSobolevNormLe r t A (orb w (τ x))) :
    IsSobolevNormLe r t ((∫ x, ‖b x‖ ∂μ) * A) (fam μ b τ w) := fun L c d => by
  rw [(sm μ H h s).2]; exact int_le μ h fun x hx => h' x hx L c d
omit H in
theorem nbP (H : St_lie k) (N : SobolevNormRules k) {τ : Y → ArchimedeanMatrix₂ k (m + 1)} (h : Bump b τ) (hP : ∀ x, ∀ g : GL (Fin (m + 1)) (EE k), g.val = τ x → IsUnipotentFromRow m g) (r) :
    ∃ K, 0 ≤ K ∧ ∀ b', Bump b' τ → tsupport b' ⊆ tsupport b → ∀ w t A, IsSmoothVector₃ w → ‖t‖ ≤ 1 → IsSobolevNormLe r t A w →
      IsSobolevNormLe r t ((∫ x, ‖b' x‖ ∂μ) * (K * A)) (fam μ b' τ w) := by
  obtain ⟨K, hK⟩ := h.2.1.isCompact.exists_bound_of_continuousOn (f := fun x => (‖τ x‖ + ‖Ring.inverse (τ x)‖) ^ (2 * r)) fun x hx =>
    ((((h.2.2 x hx).2 0).continuousAt.norm.add (bump_inv h hx 0).continuousAt.norm).pow _).continuousWithinAt
  refine ⟨|K|, abs_nonneg _, fun b' h' sb w t A s ht a => nb μ H h' s fun x hx => ?_⟩
  obtain ⟨g, e⟩ := (h'.2.2 x hx).1
  have := hK x (sb hx)
  rw [← e, Ring.inverse_unit] at this
  rw [← e, orb_unit]
  exact wordNormBound_mono (N.mv m r t A w g s ht (.inl (hP x g e)) a) le_rfl
    (mul_le_mul_of_nonneg_right (((le_abs_self _).trans this).trans (le_abs_self K)) (nonneg_of_sobolevBound a))
end Fam

end GeneralLinearForms.Growth
