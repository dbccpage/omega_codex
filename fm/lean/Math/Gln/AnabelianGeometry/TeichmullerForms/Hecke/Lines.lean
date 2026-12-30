import Gln.AnabelianGeometry.TeichmullerForms.Hecke.Branches
import Gln.ZilberPink.Siegel.WeaklySpecial.BoundedModel

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Hecke
open SiegelZilberPink Filter Topology Matrix
open scoped Matrix.Norms.Elementwise

variable {g : ℕ}

namespace Lines
variable {τ₀ τ ρ B : Pt g}

theorem det_sub_bar_ne_zero (h₀ : τ₀ ∈ siegel g) (h : τ ∈ siegel g) : (τ - bar τ₀).det ≠ 0 := by
  obtain ⟨h₁, h₂, -⟩ := L6_holds g τ₀ h₀
  simpa [co] using (h₂ _ (h₁ τ h).1).2.2

theorem siegelChartInverse_zero (h₀ : τ₀ ∈ siegel g) : siegelChartInverse τ₀ 0 = τ₀ := by
  simpa [co] using ((L6_holds g τ₀ h₀).1 τ₀ h₀).2

theorem zero_mem_disc (h₀ : τ₀ ∈ siegel g) : 0 ∈ disc τ₀ := by
  simpa [co] using ((L6_holds g τ₀ h₀).1 τ₀ h₀).1

theorem tendsto_smul (B : Pt g) : Tendsto (fun s : ℂ => s • B) (𝓝 0) (𝓝 0) :=
  Continuous.tendsto' (by fun_prop) _ _ (zero_smul ℂ B)

theorem eventually_smul_mem_disc (h₀ : τ₀ ∈ siegel g) (hB : B.IsSymm) :
    ∀ᶠ s in 𝓝 (0 : ℂ), s • B ∈ disc τ₀ := by
  obtain ⟨-, -, -, -, ⟨O, hO, e⟩, -⟩ := L6_holds g τ₀ h₀
  filter_upwards [tendsto_smul B (hO.mem_nhds (e.le (zero_mem_disc h₀)).1)] with s hs
  exact e.ge ⟨hs, hB.smul s⟩

theorem analyticAt_siegelChartInverse (h₀ : τ₀ ∈ siegel g) : AnalyticAt ℂ (siegelChartInverse τ₀) 0 :=
  analyticAt_const.add (analyticAt_inv (A := fun s => (τ₀ - bar τ₀)⁻¹ + s)
    (analyticAt_const.add analyticAt_id) (by simpa using det_sub_bar_ne_zero h₀ h₀))

theorem tendsto_siegelChartInverse_smul (h₀ : τ₀ ∈ siegel g) (B : Pt g) :
    Tendsto (fun s : ℂ => siegelChartInverse τ₀ (s • B)) (𝓝 0) (𝓝 τ₀) := by
  have := (analyticAt_siegelChartInverse h₀).continuousAt.tendsto.comp (tendsto_smul B)
  rwa [siegelChartInverse_zero h₀] at this

def num (γ : Mat g ℤ) (τ : Pt g) : Pt g :=
  (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₁ * τ + (γ.map (Int.cast : ℤ → ℂ)).toBlocks₁₂

theorem act_mul_den (γ : Sp g) (h : τ ∈ siegel g) : act γ.1 τ * den γ.1 τ = num γ.1 τ :=
  nonsing_inv_mul_cancel_right _ _ ((((L2_holds g).2.1 γ).2 τ h).1).isUnit

theorem bar_act_mul_den (γ : Sp g) (h : τ ∈ siegel g) :
    bar (act γ.1 τ) * den γ.1 (bar τ) = num γ.1 (bar τ) := by
  ext i j
  simpa [bar, den, num, mul_apply, toBlocks₁₁, toBlocks₁₂, toBlocks₂₁, toBlocks₂₂]
    using congr(starRingEnd ℂ ($(act_mul_den γ h) i j))

theorem den_mul_num_sub (γ : Sp g) (ρ τ : Pt g) :
    (den γ.1 ρ)ᵀ * num γ.1 τ - (num γ.1 ρ)ᵀ * den γ.1 τ = τ - ρᵀ := by
  set G := γ.1.map (Int.cast : ℤ → ℂ)
  have hG : Gᵀ * J (Fin g) ℂ * G = J (Fin g) ℂ :=
    SymplecticGroup.mem_iff'.1 (SymplecticGroup.map_mem γ.2 (Int.castRingHom ℂ))
  have e (σ : Pt g) : G * omR σ = fromRows (num γ.1 σ) (den γ.1 σ) := by
    rw [← fromBlocks_toBlocks G, omR, fromBlocks_mul_fromRows, mul_one, mul_one]
    rfl
  have : (G * omR ρ)ᵀ * J (Fin g) ℂ * (G * omR τ) = (omR ρ)ᵀ * J (Fin g) ℂ * omR τ := by
    conv_rhs => rw [← hG]
    simp only [transpose_mul, Matrix.mul_assoc]
  rw [e, e] at this
  simpa [omR, J, transpose_fromRows, fromCols_mul_fromBlocks, fromCols_mul_fromRows, sub_eq_add_neg]
    using this

theorem inv_act_sub_bar (γ : Sp g) (h₀ : τ₀ ∈ siegel g) (h : τ ∈ siegel g) :
    (act γ.1 τ - bar (act γ.1 τ₀))⁻¹ = den γ.1 τ * (τ - bar τ₀)⁻¹ * (den γ.1 (bar τ₀))ᵀ := by
  have hs {σ : Pt g} (hσ : σ ∈ siegel g) : (bar σ)ᵀ = bar σ := hσ.1.map _
  have e := den_mul_num_sub γ (bar τ₀) τ
  rw [← act_mul_den γ h, ← bar_act_mul_den γ h₀, transpose_mul, hs h₀, hs (act_mem γ h₀), mul_assoc,
    ← mul_sub, ← sub_mul] at e
  refine inv_eq_right_inv ?_
  rw [← mul_assoc, mul_eq_one_comm, ← mul_assoc _ (den γ.1 τ), ← mul_assoc, e]
  exact mul_nonsing_inv _ (det_sub_bar_ne_zero h₀ h).isUnit

theorem co_act (γ : Sp g) (h₀ : τ₀ ∈ siegel g) (h : τ ∈ siegel g) :
    co (act γ.1 τ₀) (act γ.1 τ) = den γ.1 (bar τ₀) * co τ₀ τ * (den γ.1 (bar τ₀))ᵀ := by
  let C := (γ.1.map (Int.cast : ℤ → ℂ)).toBlocks₂₁
  have e {σ : Pt g} (hσ : σ ∈ siegel g) :
      den γ.1 σ * (σ - bar τ₀)⁻¹ = C + den γ.1 (bar τ₀) * (σ - bar τ₀)⁻¹ := by
    have : den γ.1 σ = C * (σ - bar τ₀) + den γ.1 (bar τ₀) := by
      simp only [den, C, mul_sub]
      abel
    rw [this, add_mul, mul_nonsing_inv_cancel_right _ _ (det_sub_bar_ne_zero h₀ hσ).isUnit]
  rw [co, inv_act_sub_bar γ h₀ h, inv_act_sub_bar γ h₀ h₀, e h, e h₀, co]
  noncomm_ring

theorem act_siegelChartInverse (γ : Sp g) (h₀ : τ₀ ∈ siegel g) (h : B ∈ disc τ₀) :
    act γ.1 (siegelChartInverse τ₀ B) = siegelChartInverse (act γ.1 τ₀) (den γ.1 (bar τ₀) * B * (den γ.1 (bar τ₀))ᵀ) := by
  obtain ⟨h₁, h₂, -⟩ := (L6_holds g τ₀ h₀).2.1 B h
  rw [← ((L6_holds g _ (act_mem γ h₀)).1 _ (act_mem γ h₁)).2, co_act γ h₀ h₁, h₂]

end Lines

open Lines in
theorem PeriodMap.IsLine.eventually_eq {X : Type} [TopologicalSpace X] {P : PeriodMap X g} {φ : ℂ → X}
    {τ : X → Pt g} (hφ : P.IsLine φ) (h : P.IsBranch (φ 0) τ) :
    ∃ B : Pt g, B.IsSymm ∧ ∀ᶠ s in 𝓝 (0 : ℂ), τ (φ s) = siegelChartInverse (τ (φ 0)) (s • B) := by
  obtain ⟨hc, σ, hσ, B, hB, hp⟩ := hφ
  have h₀ : σ ∈ P.periods (φ 0) := by simpa [siegelChartInverse_zero hσ] using hp.self_of_nhds
  obtain ⟨γ, hγ, e⟩ := (PeriodMap.mem_periods_iff h₀).1 h.mem
  let M := den γ.1 (bar σ)
  refine ⟨M * B * Mᵀ, by simp [Matrix.IsSymm, hB.eq, mul_assoc], ?_⟩
  have ht := hc.tendsto.prodMk_nhds (tendsto_siegelChartInverse_smul (PeriodMap.mem_siegel h.mem) (M * B * Mᵀ))
  filter_upwards [ht.eventually h.eventually_eq, hp, eventually_smul_mem_disc hσ hB] with s hs hp hd
  refine (hs ((PeriodMap.mem_periods_iff hp).2 ⟨γ, hγ, ?_⟩)).symm
  rw [act_siegelChartInverse γ hσ hd, e, Matrix.mul_smul, Matrix.smul_mul]

end MainClauses.AnabelianReciprocity.Forms.Hecke
