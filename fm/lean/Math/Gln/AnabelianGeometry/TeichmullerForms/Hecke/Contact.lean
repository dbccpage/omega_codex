import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Bautin
import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Lines

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix Asymptotics
open scoped Matrix.Norms.Elementwise

namespace Contact
variable {g : ℕ} {τ₀ : Pt g} {F : Pt g → ℂ}

theorem exists_bound_nhds (h₀ : τ₀ ∈ siegel g) (hF : AnalyticAt ℂ F τ₀) :
    ∃ N : ℕ, ∀ᶠ τ in 𝓝 τ₀, ∀ᶠ B in 𝓝 (0 : Pt g), (fun s : ℂ => F (siegelChartInverse τ (s • B))) =O[𝓝 0] (· ^ N) →
      ∀ᶠ s in 𝓝 (0 : ℂ), F (siegelChartInverse τ (s • B)) = 0 := by
  let p₀ : ((Pt g × Pt g) × Pt g) × ℂ := (((τ₀, bar τ₀), 0), 0)
  have hw : AnalyticAt ℂ (·.1) p₀ := analyticAt_fst
  have hτ : AnalyticAt ℂ (·.1.1.1) p₀ := analyticAt_fst.comp (analyticAt_fst.comp hw)
  have hρ : AnalyticAt ℂ (·.1.1.2) p₀ := analyticAt_snd.comp (analyticAt_fst.comp hw)
  have hB : AnalyticAt ℂ (fun p => p.2 • p.1.2) p₀ := analyticAt_snd.smul (analyticAt_snd.comp hw)
  have hd := Lines.det_sub_bar_ne_zero h₀ h₀
  have hG : AnalyticAt ℂ (fun p => p.1.1.2 + ((p.1.1.1 - p.1.1.2)⁻¹ + p.2 • p.1.2)⁻¹) p₀ :=
    hρ.add (analyticAt_inv ((analyticAt_inv (hτ.fun_sub hρ) hd).fun_add hB) (by simpa [p₀] using hd))
  obtain ⟨N, hN⟩ := Bautin.exists_bound (hF.comp_of_eq hG (by simpa [p₀, siegelChartInverse] using Lines.siegelChartInverse_zero h₀))
  have hc : Continuous fun τ : Pt g => (τ, bar τ) :=
    continuous_id.prodMk (continuous_id.matrix_map Complex.continuous_conj)
  exact ⟨N, (hc.tendsto τ₀).eventually hN.curry_nhds⟩

theorem exists_bound (h₀ : τ₀ ∈ siegel g) (hF : AnalyticAt ℂ F τ₀) :
    ∃ N : ℕ, ∀ᶠ τ in 𝓝 τ₀, ∀ B : Pt g, (fun s : ℂ => F (siegelChartInverse τ (s • B))) =O[𝓝 0] (· ^ N) →
      ∀ᶠ s in 𝓝 (0 : ℂ), F (siegelChartInverse τ (s • B)) = 0 := by
  obtain ⟨N, hN⟩ := exists_bound_nhds h₀ hF
  refine ⟨N, hN.mono fun τ hτ B hO => ?_⟩
  obtain ⟨c, hc, hc₀ : c ≠ 0⟩ := ((((Lines.tendsto_smul B).eventually hτ).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin).exists
  have ht (c : ℂ) : Tendsto (· * c) (𝓝 0) (𝓝 0) := (continuous_mul_const c).tendsto' _ _ (zero_mul c)
  simp only [smul_smul] at hc
  have hpow : (fun s => (s * c) ^ N) =O[𝓝 0] fun s : ℂ => s ^ N :=
    (isBigO_const_mul_self (c ^ N) _ _).congr_left fun s => by ring
  simpa [hc₀] using (ht c⁻¹).eventually (hc ((hO.comp_tendsto (ht c)).trans hpow))

end Contact

theorem boundedContact : BoundedContact := by
  rintro X _ g P f x ⟨τ, F, hτ, hF, hf⟩
  obtain ⟨N, hN⟩ := Contact.exists_bound (PeriodMap.mem_siegel hτ.mem) hF
  refine ⟨N, ?_⟩
  filter_upwards [hτ.continuousAt.eventually hN, hτ.eventually, hf.eventually_nhds] with y hN hτ hf
  rintro φ hφ rfl hO
  obtain ⟨B, -, hB⟩ := hφ.eventually_eq hτ
  have e : f ∘ φ =ᶠ[𝓝 0] fun s => F (siegelChartInverse (τ (φ 0)) (s • B)) := by
    filter_upwards [hφ.1.eventually hf, hB] with s h₁ h₂ using h₁.trans (congrArg F h₂)
  exact e.trans (hN B (e.symm.trans_isBigO hO))

end MainClauses.AnabelianReciprocity.Forms.Hecke
