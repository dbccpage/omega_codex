import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.SliceDerivatives.OneParameterSubgroup
set_option autoImplicit false
open NumberField MeasureTheory Filter Topology
open scoped Classical
set_option linter.style.haveILetI false
noncomputable section
namespace ArtinGaloisProofs.SliceDerivativeRegularity
open ArtinGalois.AdelicMeasuresSpectralDensities
variable {k : Type} [Field k] [NumberField k] {r : ℕ}

def Dom (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) : Prop :=
  ∀ g₀ : RamanujanSelberg.G k r, ∃ V ∈ 𝓝 g₀, ∃ B : AdelicUpperUnipotent k r → ℝ, IntegrableOn B Z.DU Z.μU ∧ ∀ᵐ u ∂(Z.μU.restrict Z.DU), ∃ b : RationalGeneralLinear k r → ℝ,
    Summable b ∧ ∑' a, b a ≤ B u ∧ ∀ (a : RationalGeneralLinear k r) (g : RamanujanSelberg.G k r), g ∈ V → ‖f (u.1⁻¹ * a.1 * g)‖ ≤ b a

theorem chi_cont (Z : Fix k r) : Continuous (fun u : AdelicUpperUnipotent k r => Z.χ u.1) := by
  unfold Fix.χ
  have h1 : Continuous (fun u : AdelicUpperUnipotent k r => ∑ i, ∑ j, if i.val + 1 = j.val then (u.1 : RamanujanSelberg.G k r).val i j else 0) := by
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    split_ifs
    · exact (Units.continuous_val.comp continuous_subtype_val).matrix_elem i j
    · exact continuous_const
  exact (continuous_subtype_val : Continuous (fun z : Circle => (z : ℂ))).comp (Z.cont.comp h1)

theorem norm_chi (Z : Fix k r) (u : RamanujanSelberg.G k r) : ‖Z.χ u‖ = 1 := by
  unfold Fix.χ; exact Circle.norm_coe _

theorem term_cont {f : RamanujanSelberg.G k r → ℂ} (hf : Continuous f) (a : RationalGeneralLinear k r) (g : RamanujanSelberg.G k r) :
    Continuous (fun u : AdelicUpperUnipotent k r => f (u.1⁻¹ * a.1 * g)) :=
  hf.comp ((continuous_subtype_val.inv.mul continuous_const).mul continuous_const)

theorem P_meas (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (hf : Continuous f) (hD : Dom Z f) (g : RamanujanSelberg.G k r) :
    AEStronglyMeasurable (fun u : AdelicUpperUnipotent k r => (∑' a : RationalGeneralLinear k r, f (u.1⁻¹ * a.1 * g)) * Z.χ u.1) (Z.μU.restrict Z.DU) := by
  haveI := borelSpace_unipotentAdelic (k := k) (r := r)
  obtain ⟨V, hV, B, hB, hb⟩ := hD g
  have hsum : ∀ᵐ u ∂(Z.μU.restrict Z.DU), Summable (fun a : RationalGeneralLinear k r => f (u.1⁻¹ * a.1 * g)) := by
    filter_upwards [hb] with u hu
    obtain ⟨b, hbs, -, hbb⟩ := hu
    exact Summable.of_norm_bounded hbs (fun a => hbb a g (mem_of_mem_nhds hV))
  refine AEStronglyMeasurable.mul ?_ (chi_cont Z).aestronglyMeasurable
  refine aestronglyMeasurable_of_tendsto_ae (atTop : Filter (Finset (RationalGeneralLinear k r)))
    (f := fun s u => ∑ a ∈ s, f (u.1⁻¹ * a.1 * g)) (fun s => ?_) ?_
  · exact (continuous_finsetSum _ fun a _ => term_cont hf a g).aestronglyMeasurable
  · filter_upwards [hsum] with u hu
    exact hu.hasSum

theorem P_cont (Z : Fix k r) (f : RamanujanSelberg.G k r → ℂ) (hf : Continuous f) (hD : Dom Z f) : Continuous (Z.P f) := by
  refine continuous_iff_continuousAt.2 fun g₀ => ?_
  obtain ⟨V, hV, B, hB, hb⟩ := hD g₀
  show ContinuousAt (fun g => ∫ u in Z.DU, (∑' a : RationalGeneralLinear k r, f (u.1⁻¹ * a.1 * g)) * Z.χ u.1 ∂Z.μU) g₀
  refine continuousAt_of_dominated (bound := B) ?_ ?_ hB ?_
  · exact Eventually.of_forall fun g => P_meas Z f hf hD g
  · filter_upwards [hV] with g hg
    filter_upwards [hb] with u hu
    obtain ⟨b, hbs, hbB, hbb⟩ := hu
    rw [norm_mul, norm_chi, mul_one]
    exact (tsum_of_norm_bounded hbs.hasSum fun a => hbb a g hg).trans hbB
  · filter_upwards [hb] with u hu
    obtain ⟨b, hbs, hbB, hbb⟩ := hu
    refine ContinuousAt.mul ?_ continuousAt_const
    refine (continuousOn_tsum (fun a => ?_) hbs (fun a g hg => hbb a g hg)).continuousAt hV
    exact (hf.comp ((continuous_const.mul continuous_const).mul continuous_id)).continuousOn

variable [IsTotallyComplex k]

theorem hasDeriv_shift {f f' : RamanujanSelberg.G k r → ℂ} (a : LieAlgebraBasisIndex k r)
    (hd : ∀ x, HasDerivAt (fun s => f (x * ec a s)) (f' x) 0) (x : RamanujanSelberg.G k r) (s₀ : ℝ) :
    HasDerivAt (fun s => f (x * ec a s)) (f' (x * ec a s₀)) s₀ := by
  have h1 : HasDerivAt (fun s => f (x * ec a s₀ * ec a s)) (f' (x * ec a s₀)) (s₀ - s₀) := by
    rw [sub_self]; exact hd _
  have h2 := h1.comp_sub_const s₀ s₀
  refine h2.congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  simp only [mul_assoc, ← oneParameterSubgroup_add, add_sub_cancel]

theorem P_hasDeriv (Z : Fix k r) (a' : LieAlgebraBasisIndex k r) (f f' : RamanujanSelberg.G k r → ℂ)
    (hf : Continuous f) (hf' : Continuous f') (hD : Dom Z f) (hD' : Dom Z f')
    (hd : ∀ x, HasDerivAt (fun s => f (x * ec a' s)) (f' x) 0) (g : RamanujanSelberg.G k r) :
    HasDerivAt (fun s => Z.P f (g * ec a' s)) (Z.P f' g) 0 := by
  obtain ⟨V, hV, B, hB, hb⟩ := hD g
  obtain ⟨V', hV', B', hB', hb'⟩ := hD' g
  have hc : Continuous (fun s => g * ec a' s) := continuous_const.mul (continuous_ec₃ a')
  have hW : (fun s => g * ec a' s) ⁻¹' (V ∩ V') ∈ 𝓝 (0 : ℝ) := by
    refine hc.continuousAt.preimage_mem_nhds ?_
    rw [oneParameterSubgroup_zero₂, mul_one]; exact inter_mem hV hV'
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hW
  have hin : ∀ s ∈ Metric.ball (0 : ℝ) δ, g * ec a' s ∈ V ∧ g * ec a' s ∈ V' := fun s hs => hball hs
  have h0 : (0 : ℝ) ∈ Metric.ball (0 : ℝ) δ := Metric.mem_ball_self hδ
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := Z.μU.restrict Z.DU) (𝕜 := ℝ) (x₀ := 0)
    (bound := B') (s := Metric.ball (0 : ℝ) δ)
    (F := fun s u => (∑' a : RationalGeneralLinear k r, f (u.1⁻¹ * a.1 * (g * ec a' s))) * Z.χ u.1)
    (F' := fun s u => (∑' a : RationalGeneralLinear k r, f' (u.1⁻¹ * a.1 * (g * ec a' s))) * Z.χ u.1)
    (Metric.ball_mem_nhds 0 hδ) (Eventually.of_forall fun s => P_meas Z f hf hD _) ?_ (P_meas Z f' hf' hD' _) ?_ hB' ?_
  · have e : Z.P f' g = Z.P f' (g * ec a' 0) := by rw [oneParameterSubgroup_zero₂, mul_one]
    rw [e]; exact key.2
  · refine Integrable.mono' hB (P_meas Z f hf hD _) ?_
    filter_upwards [hb] with u hu
    obtain ⟨b, hbs, hbB, hbb⟩ := hu
    rw [norm_mul, norm_chi, mul_one]
    exact (tsum_of_norm_bounded hbs.hasSum fun a => hbb a _ (hin 0 h0).1).trans hbB
  · filter_upwards [hb'] with u hu
    obtain ⟨b, hbs, hbB, hbb⟩ := hu
    intro s hs
    rw [norm_mul, norm_chi, mul_one]
    exact (tsum_of_norm_bounded hbs.hasSum fun a => hbb a _ (hin s hs).2).trans hbB
  · filter_upwards [hb, hb'] with u hu hu'
    obtain ⟨b, hbs, -, hbb⟩ := hu
    obtain ⟨b', hbs', -, hbb'⟩ := hu'
    intro s hs
    refine HasDerivAt.mul_const ?_ _
    refine hasDerivAt_tsum_of_isPreconnected hbs' Metric.isOpen_ball (convex_ball 0 δ).isPreconnected
      (fun a y _ => ?_) (fun a y hy => hbb' a _ (hin y hy).2) h0
      (Summable.of_norm_bounded hbs fun a => hbb a _ (hin 0 h0).1) hs
    have := hasDeriv_shift a' hd (u.1⁻¹ * a.1 * g) y
    simpa only [mul_assoc] using this

end ArtinGaloisProofs.SliceDerivativeRegularity
