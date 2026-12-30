import Gln.AbelianVarieties.MumfordTate.TateForms.AutomorphicForms.ModularLambda.SeriesInverses

open Matrix Topology Filter Complex
open UpperHalfPlane hiding I
open PowerSeries hiding exp sin cos
open scoped MatrixGroups Real
noncomputable section
namespace MumfordTateTateForms.Q.Le
open MumfordTateTateForms.V (UniversalCover₂)
variable {K : IntermediateField ℚ ℂ} {n : ℕ}

theorem holomorphic_on_cover_identity_theorem {S : Finset ℂ} {x : Pl S} {F : UniversalCover₂ x → ℂ} (hF : Hol F) {κ : ℂ → UniversalCover₂ x} {r : ℝ}
    (hr : 0 < r) (l : Lifts κ fun q => r * q) (a : ∀ w, 0 < w.im → F (κ w) = 0) : F = 0 := by
  haveI : PathConnectedSpace (UniversalCover₂ x) := universalCover_pathConnected_locallyCompact_t2.1
  have hproj : Continuous fun y : UniversalCover₂ x => y.1.1 := continuous_subtype_val.comp MumfordTateTateForms.V.universalCover_continuous_fst
  have hopen : IsOpen {y : UniversalCover₂ x | F =ᶠ[𝓝 y] 0} :=
    isOpen_iff_mem_nhds.2 fun y hy => hy.eventually_nhds
  have hclosed : IsClosed {y : UniversalCover₂ x | F =ᶠ[𝓝 y] 0} := by
    refine isClosed_of_closure_subset fun y hy => ?_
    obtain ⟨g, hg, hFg⟩ := hF y
    rcases hg.eventually_eq_zero_or_eventually_ne_zero with hz | hne
    · have h2 : ∀ᶠ y' in 𝓝 y, g y'.1.1 = 0 := (hproj.continuousAt (x := y)).eventually hz
      show F =ᶠ[𝓝 y] 0
      filter_upwards [hFg, h2] with y' h1 h2
      rw [h1, h2]; rfl
    · exfalso
      have hev : ∀ᶠ y' in 𝓝 y, (∀ᶠ z in 𝓝 y', F z = g z.1.1) ∧ (y'.1.1 ≠ y.1.1 → g y'.1.1 ≠ 0) :=
        hFg.eventually_nhds.and ((hproj.continuousAt (x := y)).eventually (eventually_nhdsWithin_iff.1 hne))
      obtain ⟨y', h3, h1, h2⟩ := ((mem_closure_iff_frequently.1 hy).and_eventually hev).exists
      have h3' : ∀ᶠ z in 𝓝 y', F z = (fun _ : ℂ => (0 : ℂ)) z.1.1 := h3
      have hg0 : g =ᶠ[𝓝 y'.1.1] fun _ => 0 := lmW6_germ h1 h3'
      by_cases e : y'.1.1 = y.1.1
      · rw [e] at hg0
        obtain ⟨z, hz1, hz2⟩ := (hne.and (hg0.filter_mono nhdsWithin_le_nhds)).exists
        exact hz1 hz2
      · exact h2 e hg0.self_of_nhds
  have hI : (0 : ℝ) < I.im := by simp
  have hH : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have y0 : κ I ∈ {y : UniversalCover₂ x | F =ᶠ[𝓝 y] 0} := by
    obtain ⟨g, hg, hFg⟩ := hF (κ I)
    have hκ : ContinuousAt κ I := l.1.continuousAt (hH.mem_nhds hI)
    have hw : ∀ᶠ w in 𝓝 I, g ((r : ℂ) * exp (I * w)) = 0 := by
      filter_upwards [hκ.eventually hFg, hH.mem_nhds hI] with w h1 h2
      have e : (κ w).1.1 = (r : ℂ) * exp (I * w) := l.2 w h2
      rw [← e, ← h1, a w h2]
    have hφ : AnalyticAt ℂ (fun w => (r : ℂ) * exp (I * w)) I :=
      analyticAt_const.mul ((analyticAt_const.mul analyticAt_id).cexp)
    rcases hφ.eventually_constant_or_nhds_le_map_nhds with hc | hle
    · exfalso
      have hd : HasDerivAt (fun w => (r : ℂ) * exp (I * w)) ((r : ℂ) * (exp (I * I) * (I * 1))) I :=
        (((hasDerivAt_id' I).const_mul I).cexp).const_mul (r : ℂ)
      have hc' : (fun w => (r : ℂ) * exp (I * w)) =ᶠ[𝓝 I] fun _ => (r : ℂ) * exp (I * I) := hc
      have : (r : ℂ) * (exp (I * I) * (I * 1)) = 0 := by
        rw [← hd.deriv, hc'.deriv_eq, deriv_const]
      simp [Complex.exp_ne_zero, hr.ne', I_ne_zero] at this
    · have hg0 : ∀ᶠ z in 𝓝 ((r : ℂ) * exp (I * I)), g z = 0 := hle hw
      have e : (κ I).1.1 = (r : ℂ) * exp (I * I) := l.2 I hI
      rw [← e] at hg0
      show F =ᶠ[𝓝 (κ I)] 0
      filter_upwards [hFg, (hproj.continuousAt (x := κ I)).eventually hg0] with y h1 h2
      rw [h1, h2]; rfl
  have hall := (IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨_, y0⟩)
  funext y
  have : y ∈ {y : UniversalCover₂ x | F =ᶠ[𝓝 y] 0} := hall ▸ Set.mem_univ y
  exact this.self_of_nhds

set_option backward.isDefEq.respectTransparency.types false in
open ModularForm SlashInvariantForm in
theorem level_one_cusp_form_of_transformation (k : ℕ) (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F LambdaComplexDomain) (hT : ∀ τ ∈ LambdaComplexDomain, F (τ + 1) = F τ)
    (hS : ∀ τ ∈ LambdaComplexDomain, F (-1 / τ) = τ ^ k * F τ) (l : Tendsto (fun τ : ℍ => F τ) atImInfty (𝓝 0)) :
    ∃ f : CuspForm 𝒮ℒ (k : ℤ), ∀ τ : ℍ, f τ = F τ := by
  have hSf : ((fun τ : ℍ => F τ) ∣[(k : ℤ)] ModularGroup.S) = fun τ : ℍ => F τ := by
    ext τ
    have e : F (-(τ : ℂ)⁻¹) * ((τ : ℂ) ^ k)⁻¹ = F τ := by
      have := hS τ τ.im_pos
      rw [neg_div, one_div] at this
      rw [this]; field_simp [τ.ne_zero]
    rw [SL_slash_apply, UpperHalfPlane.modular_S_smul]
    simpa [denom, ModularGroup.S] using e
  have hTf : ((fun τ : ℍ => F τ) ∣[(k : ℤ)] ModularGroup.T) = fun τ : ℍ => F τ := by
    ext τ
    rw [SL_slash_apply, denom, UpperHalfPlane.modular_T_smul, ModularGroup.T]
    have := hT τ τ.im_pos
    simp [add_comm, this]
  refine ⟨{ toFun := fun τ : ℍ => F τ
            slash_action_eq' := fun A hA => by
              obtain ⟨A, rfl⟩ := hA
              exact slash_action_generators_SL2Z hSf hTf A
            holo' := by
              rw [UpperHalfPlane.mdifferentiable_iff]
              refine hF.congr fun z hz => ?_
              simp [ofComplex_apply_of_im_pos hz]
            zero_at_cusps' := fun {c} hc => by
              rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
              rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
              intro γ _
              rw [slash_action_generators_SL2Z hSf hTf]
              exact l }, fun τ => rfl⟩

end MumfordTateTateForms.Q.Le
