import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.WeylLemma.CauchyKernel
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.WeylLemma.KernelIntegral
import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.WeylLemma.Gluing

noncomputable section
namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff
open Abel.WeylCauchyKernel.CauchyKernel Abel.WeylCauchyKernel.KernelIntegral Abel.WeylCauchyKernel.Gluing

private theorem continuous_dzBar_of_contDiff {θ : ℂ → ℂ} (hθ : ContDiff ℝ ∞ θ) : Continuous (dzBar θ) :=
  continuous_iff_continuousAt.2 fun x =>
    (contDiffAt_dzBar (n := 0) (by simpa using (hθ.of_le (by simp) : ContDiff ℝ 1 θ).contDiffAt)).continuousAt

private theorem support_dzBar_subset_tsupport {θ : ℂ → ℂ} : Function.support (dzBar θ) ⊆ tsupport θ := fun _ hz => by
  by_contra h; exact hz (dzBar_eq_zero_of_notMem_tsupport h)

private theorem exists_bump (c : ℂ) {a b : ℝ} (ha : 0 < a) (hab : a < b) : ∃ η : ℂ → ℂ,
    ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ tsupport η ⊆ closedBall c b ∧ ∀ z ∈ closedBall c a, η z = 1 := by
  let η₀ : ContDiffBump c := ⟨a, b, ha, hab⟩
  refine ⟨fun z => ((η₀ z : ℝ) : ℂ), ofRealCLM.contDiff.comp η₀.contDiff,
    η₀.hasCompactSupport.comp_left (g := ((↑) : ℝ → ℂ)) (by simp), ?_, fun z hz => ?_⟩
  · exact (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) (by simp) η₀).trans η₀.tsupport_eq.subset
  · simp [η₀.one_of_mem_closedBall hz]

private theorem exists_differentiableOn_ae_eq_of_weak {k : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hk : LocallyIntegrableOn k (ball c R))
    (hw : ∀ θ : ℂ → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ ball c R →
      ∫ z, k z * dzBar θ z = 0) :
    ∃ H : ℂ → ℂ, DifferentiableOn ℂ H (ball c (R / 2)) ∧
      H =ᵐ[volume.restrict (ball c (R / 2))] k := by
  obtain ⟨η, hη, hηc, hηs, hη1⟩ := exists_bump c (a := 3 * R / 4) (b := 7 * R / 8) (by positivity) (by linarith)
  have hsub : closedBall c (7 * R / 8) ⊆ ball c R := closedBall_subset_ball (by linarith)
  have hki : IntegrableOn k (closedBall c (7 * R / 8)) :=
    hk.integrableOn_compact_subset hsub (isCompact_closedBall _ _)
  have hdη := continuous_dzBar_of_contDiff hη
  set G : ℂ → ℂ := fun w => k w * dzBar η w with hGd
  have hGs : Function.support G ⊆ closedBall c (7 * R / 8) := fun w hw' =>
    hηs (support_dzBar_subset_tsupport (Function.support_mul_subset_right _ _ hw'))
  have hG : Integrable G :=
    (integrableOn_iff_integrable_of_support_subset hGs).1 (hki.mul_continuousOn hdη.continuousOn
      (isCompact_closedBall _ _))
  have hG0 : ∀ w ∈ ball c (3 * R / 4), G w = 0 := fun w hw' => by
    have : η =ᶠ[𝓝 w] fun _ => 1 := Filter.mem_of_superset (isOpen_ball.mem_nhds hw') fun y hy =>
      hη1 y (ball_subset_closedBall hy)
    simp [G, dzBar_congr this, dzBar_const]
  set H : ℂ → ℂ := fun z => ∫ w, G w * PlaneK (z - w) with hHd
  have hH : DifferentiableOn ℂ H (ball c (3 * R / 4)) := differentiableOn_integral_mul_kernel hG hG0
  have hhalf : ball c (R / 2) ⊆ ball c (3 * R / 4) := ball_subset_ball (by linarith)
  have hcl : closedBall c (R / 2) ⊆ ball c (3 * R / 4) := closedBall_subset_ball (by linarith)
  refine ⟨H, hH.mono hhalf, ?_⟩
  have hloc : LocallyIntegrableOn (fun z => k z - H z) (ball c (R / 2)) :=
    (hk.mono_set (ball_subset_ball (by linarith))).sub
      ((hH.continuousOn.mono hhalf).locallyIntegrableOn measurableSet_ball)
  have key := isOpen_ball.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
  · exact (ae_restrict_iff' measurableSet_ball).2 (key.mono fun x hx hxm => (sub_eq_zero.1 (hx hxm)).symm)
  intro ψ hψ hψc hψs
  set ψc : ℂ → ℂ := fun z => (ψ z : ℂ) with hψcd
  have hψc' : ContDiff ℝ ∞ ψc := ofRealCLM.contDiff.comp hψ
  have hψcc : HasCompactSupport ψc := hψc.comp_left (g := ((↑) : ℝ → ℂ)) (by simp)
  have hψcs : tsupport ψc ⊆ ball c (R / 2) :=
    (tsupport_comp_subset (g := ((↑) : ℝ → ℂ)) (by simp) ψ).trans hψs
  set v : ℂ → ℂ := fun w => ∫ z, PlaneK (w - z) * ψc z with hvd
  have hv : ContDiff ℝ ∞ v := contDiff_integral_kernel_mul hψc' hψcc
  have hdv : ∀ w, dzBar v w = ψc w := dzBar_integral_cauchyKernel_mul hψc' hψcc
  have hηψ : ∀ z, η z * ψc z = ψc z := fun z => by
    by_cases hz : z ∈ tsupport ψc
    · rw [hη1 z (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) (hψcs hz)), one_mul]
    · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
  have hθ := hw (fun w => η w * v w) (hη.mul hv) hηc.mul_right
    ((tsupport_mul_subset_left).trans (hηs.trans hsub))
  have hd1 : ContDiff ℝ 1 η := hη.of_le (by simp)
  have hd2 : ContDiff ℝ 1 v := hv.of_le (by simp)
  have hexp : ∀ z, k z * dzBar (fun w => η w * v w) z = k z * ψc z + G z * v z := fun z => by
    rw [dzBar_mul ((hd1.differentiable one_ne_zero) z) ((hd2.differentiable one_ne_zero) z), hdv, hηψ]
    simp only [G]; ring
  simp_rw [hexp] at hθ
  have hkψ : Integrable fun z => k z * ψc z := by
    refine (integrableOn_iff_integrable_of_support_subset (s := closedBall c (7 * R / 8)) ?_).1
      (hki.mul_continuousOn hψc'.continuous.continuousOn (isCompact_closedBall _ _))
    intro z hz
    exact (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)))
      (hψcs (subset_tsupport _ (Function.support_mul_subset_right _ _ hz)))
  have hGv : Integrable fun z => G z * v z := by
    refine (integrableOn_iff_integrable_of_support_subset (s := closedBall c (7 * R / 8)) ?_).1
      ((hG.integrableOn).mul_continuousOn hv.continuous.continuousOn (isCompact_closedBall _ _))
    exact fun z hz => hGs (Function.support_mul_subset_left _ _ hz)
  rw [integral_add hkψ hGv, integral_mul_integral_kernel (c := c) (r₀ := R / 2) (r₁ := 3 * R / 4)
    (by linarith) hG hG0 hψc'.continuous hψcs] at hθ
  have hψH : Integrable fun z => ψc z * H z := by
    refine (integrableOn_iff_integrable_of_support_subset (s := closedBall c (R / 2)) ?_).1
      ((hψc'.continuous.continuousOn.mul (hH.continuousOn.mono hcl)).integrableOn_compact
        (isCompact_closedBall _ _))
    exact fun z hz => ball_subset_closedBall (hψcs (subset_tsupport _ (Function.support_mul_subset_left _ _ hz)))
  have hsm : ∀ x, ψ x • (k x - H x) = k x * ψc x - ψc x * H x := fun x => by
    simp only [ψc, Complex.real_smul]; ring
  simp_rw [hsm]
  rw [integral_sub hkψ hψH]
  linear_combination hθ

private theorem exists_local_solution {U : Set ℂ} {f g : ℂ → ℂ} (hf : LocallyIntegrableOn f U)
    (hg : ContDiffOn ℝ ∞ g U) (hU : IsOpen U)
    (hw : ∀ χ : ℂ → ℂ, ContDiff ℝ ∞ χ → HasCompactSupport χ → tsupport χ ⊆ U →
      ∫ z, f z * dzBar χ z = -∫ z, g z * χ z)
    {c : ℂ} {R : ℝ} (hR : 0 < R) (hc : ball c R ⊆ U) :
    ∃ h : ℂ → ℂ, ContDiffOn ℝ ∞ h (ball c (R / 4)) ∧
      h =ᵐ[volume.restrict (ball c (R / 4))] f ∧ ∀ z ∈ ball c (R / 4), dzBar h z = g z := by
  obtain ⟨χ, hχ, hχc, hχs, hχ1⟩ := exists_bump c (a := R / 2) (b := 3 * R / 4) (by positivity) (by linarith)
  have hχU : tsupport χ ⊆ U := hχs.trans ((closedBall_subset_ball (by linarith)).trans hc)
  have hφ : ContDiff ℝ ∞ (fun z => χ z * g z) := contDiff_mul_of_tsupport_subset hU hχ hχU hg
  obtain ⟨u, hu, hdu, -⟩ := cauchy_transform hφ hχc.mul_right
  set k : ℂ → ℂ := fun z => f z - u z with hkd
  have hhalf : ball c (R / 2) ⊆ U := (ball_subset_ball (by linarith)).trans hc
  have hk : LocallyIntegrableOn k (ball c (R / 2)) :=
    (hf.mono_set hhalf).sub (hu.continuous.continuousOn.locallyIntegrableOn measurableSet_ball)
  have hweak : ∀ θ : ℂ → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ → tsupport θ ⊆ ball c (R / 2) →
      ∫ z, k z * dzBar θ z = 0 := by
    intro θ hθ hθc hθs
    have hdθ := continuous_dzBar_of_contDiff hθ
    have hf1 : Integrable fun z => f z * dzBar θ z :=
      (integrableOn_iff_integrable_of_support_subset (s := tsupport θ)
        fun z hz => support_dzBar_subset_tsupport (Function.support_mul_subset_right _ _ hz)).1
        ((hf.integrableOn_compact_subset (hθs.trans hhalf) hθc.isCompact).mul_continuousOn
          hdθ.continuousOn hθc.isCompact)
    have hcd : HasCompactSupport (dzBar θ) := hθc.mono' support_dzBar_subset_tsupport
    have hu1 : Integrable fun z => u z * dzBar θ z :=
      (hu.continuous.mul hdθ).integrable_of_hasCompactSupport hcd.mul_left
    have e1 : ∫ z, k z * dzBar θ z = (∫ z, f z * dzBar θ z) - ∫ z, u z * dzBar θ z := by
      have hs : ∫ z, (f z * dzBar θ z - u z * dzBar θ z) = (∫ z, f z * dzBar θ z) - ∫ z, u z * dzBar θ z :=
        integral_sub hf1 hu1
      rw [← hs]
      exact integral_congr_ae (Eventually.of_forall fun z => by simp only [k]; ring)
    have h1 : ∫ z, f z * dzBar θ z = -∫ z, g z * θ z := hw θ hθ hθc (hθs.trans hhalf)
    have h2 : ∫ z, u z * dzBar θ z = -∫ z, dzBar u z * θ z :=
      integral_mul_dzBar_eq_neg (hu.of_le (by simp)) (hθ.of_le (by simp)) hθc
    have e2 : ∀ z, dzBar u z * θ z = g z * θ z := fun z => by
      rw [hdu]
      by_cases hz : z ∈ tsupport θ
      · rw [hχ1 z (ball_subset_closedBall (hθs hz)), one_mul]
      · rw [image_eq_zero_of_notMem_tsupport hz, mul_zero, mul_zero]
    have h3 : ∫ z, dzBar u z * θ z = ∫ z, g z * θ z := integral_congr_ae (Eventually.of_forall e2)
    rw [e1]
    linear_combination h1 - h2 + h3
  obtain ⟨H, hH, hHk⟩ := exists_differentiableOn_ae_eq_of_weak (by positivity : 0 < R / 2) hk hweak
  rw [show R / 2 / 2 = R / 4 by ring] at hH hHk
  refine ⟨fun z => u z + H z, hu.contDiffOn.add ((hH.contDiffOn isOpen_ball).restrict_scalars ℝ), ?_,
    fun z hz => ?_⟩
  · filter_upwards [hHk] with z hz
    simp only [hz, k]; ring
  · have hHz : DifferentiableAt ℂ H z := hH.differentiableAt (isOpen_ball.mem_nhds hz)
    rw [dzBar_add ((hu.differentiable (by simp)) z) (hHz.restrictScalars ℝ), hdu, dzBar_eq_zero_of_holomorphic hHz,
      hχ1 z (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hz)]
    ring

theorem Abel.weyl_proof [UptoEnergy] : Weyl := by
  intro U f g hU hf hg hw
  refine exists_smooth_of_locally hU fun z hz => ?_
  obtain ⟨R, hR, hRU⟩ := Metric.isOpen_iff.1 hU z hz
  exact ⟨R / 4, by positivity, exists_local_solution hf hg hU hw hR hRU⟩

end AbcNumberFields.Torelli
