import Gln.AbcConjecture.NumberFields.Torelli.Curve.Tensors.LocalInverses

noncomputable section
namespace AbcNumberFields.Torelli
open Complex MeasureTheory Set Filter Metric
open scoped Manifold ContDiff InnerProductSpace Topology ComplexConjugate Real

theorem dz_eq_zero_of_not_differentiableAt {f : ℂ → ℂ} {z : ℂ} (h : ¬ DifferentiableAt ℝ f z) : dz f z = 0 := by
  simp [dz, fderiv_zero_of_not_differentiableAt h]

theorem dzBar_zero_of_not_differentiableAt {f : ℂ → ℂ} {z : ℂ} (h : ¬ DifferentiableAt ℝ f z) : dzBar f z = 0 := by
  simp [dzBar, fderiv_zero_of_not_differentiableAt h]

namespace Surf
variable {S : Surf} {ψ : ℂ → S.C} {U : Set ℂ} {z : ℂ} {P : S.C} {a b : S.C → ℂ} {p q p' q' : ℤ} {n : ℕ}

theorem Param.pull_del (h : S.Param ψ U) (hz : z ∈ U) : S.pull 1 q (S.del q a) ψ z = dz (S.pull 0 q a ψ) z := by
  have hQ : ψ z ∈ (chartAt ℂ (ψ z)).source := mem_chart_source ℂ _
  have hτ := h.analyticAt_chart_comp_param hz hQ
  have h0 := basic_deriv_ne h hz _ hQ
  rw [wirtingerDz_congr (basic_pull_ev h hz _ hQ (p := 0) (q := q) (a := a))]
  have hG : DifferentiableAt ℝ (fun u => deriv (chartAt ℂ (ψ z) ∘ ψ) u ^ (0:ℤ) *
      conj (deriv (chartAt ℂ (ψ z) ∘ ψ) u ^ q)) z := (contDiffAt_deriv_zpow_mul_conj_zpow hτ h0 0 q (m := 1)).differentiableAt one_ne_zero
  by_cases hf : DifferentiableAt ℝ (S.rd 0 q a (ψ z)) ((chartAt ℂ (ψ z) ∘ ψ) z)
  · have hf' : DifferentiableAt ℝ (fun u => S.rd 0 q a (ψ z) ((chartAt ℂ (ψ z) ∘ ψ) u)) z :=
      hf.comp z (hτ.differentiableAt.restrictScalars ℝ)
    rw [dz_mul hf' hG]
    have hdG : dz (fun u => deriv (chartAt ℂ (ψ z) ∘ ψ) u ^ (0:ℤ) *
        conj (deriv (chartAt ℂ (ψ z) ∘ ψ) u ^ q)) z = 0 := by
      simp only [zpow_zero, one_mul]
      rw [wirtingerDz_conj, dzBar_eq_zero_of_holomorphic (f := fun u => deriv (chartAt ℂ (ψ z) ∘ ψ) u ^ q)
        ((hτ.deriv.zpow h0).differentiableAt)]
      simp
    rw [hdG, dz_comp_holomorphic hf hτ.differentiableAt]
    show dz (S.rd 0 q a (ψ z)) ((chartAt ℂ (ψ z) ∘ ψ) z) * deriv (chartAt ℂ (ψ z) ∘ ψ) z ^ (1:ℤ) *
      conj (deriv (chartAt ℂ (ψ z) ∘ ψ) z) ^ q = _
    rw [map_zpow₀]
    simp only [zpow_one, zpow_zero]
    ring
  · have hn := (basic_diff_comp_iff (f := S.rd 0 q a (ψ z)) hτ h0 hG (basic_g_ne h0 0 q)).not.2 hf
    rw [dz_eq_zero_of_not_differentiableAt hn]
    show dz (S.rd 0 q a (ψ z)) ((chartAt ℂ (ψ z) ∘ ψ) z) * _ * _ = _
    rw [dz_eq_zero_of_not_differentiableAt hf]
    ring

theorem Param.pull_delBar (h : S.Param ψ U) (hz : z ∈ U) : S.pull p 1 (S.delBar₂ p a) ψ z = dzBar (S.pull p 0 a ψ) z := by
  have hQ : ψ z ∈ (chartAt ℂ (ψ z)).source := mem_chart_source ℂ _
  have hτ := h.analyticAt_chart_comp_param hz hQ
  have h0 := basic_deriv_ne h hz _ hQ
  rw [dzBar_congr (basic_pull_ev h hz _ hQ (p := p) (q := 0) (a := a))]
  have hG : DifferentiableAt ℝ (fun u => deriv (chartAt ℂ (ψ z) ∘ ψ) u ^ p *
      conj (deriv (chartAt ℂ (ψ z) ∘ ψ) u ^ (0:ℤ))) z := (contDiffAt_deriv_zpow_mul_conj_zpow hτ h0 p 0 (m := 1)).differentiableAt one_ne_zero
  by_cases hf : DifferentiableAt ℝ (S.rd p 0 a (ψ z)) ((chartAt ℂ (ψ z) ∘ ψ) z)
  · have hf' : DifferentiableAt ℝ (fun u => S.rd p 0 a (ψ z) ((chartAt ℂ (ψ z) ∘ ψ) u)) z :=
      hf.comp z (hτ.differentiableAt.restrictScalars ℝ)
    rw [dzBar_mul hf' hG]
    have hdG : dzBar (fun u => deriv (chartAt ℂ (ψ z) ∘ ψ) u ^ p *
        conj (deriv (chartAt ℂ (ψ z) ∘ ψ) u ^ (0:ℤ))) z = 0 := by
      simp only [zpow_zero, map_one, mul_one]
      exact dzBar_eq_zero_of_holomorphic (f := fun u => deriv (chartAt ℂ (ψ z) ∘ ψ) u ^ p) ((hτ.deriv.zpow h0).differentiableAt)
    rw [hdG, dzBar_comp_holomorphic hf hτ.differentiableAt]
    show dzBar (S.rd p 0 a (ψ z)) ((chartAt ℂ (ψ z) ∘ ψ) z) * deriv (chartAt ℂ (ψ z) ∘ ψ) z ^ p *
      conj (deriv (chartAt ℂ (ψ z) ∘ ψ) z) ^ (1:ℤ) = _
    simp only [zpow_one, zpow_zero, map_one]
    ring
  · have hn := (basic_diff_comp_iff (f := S.rd p 0 a (ψ z)) hτ h0 hG (basic_g_ne h0 p 0)).not.2 hf
    rw [dzBar_zero_of_not_differentiableAt hn]
    show dzBar (S.rd p 0 a (ψ z)) ((chartAt ℂ (ψ z) ∘ ψ) z) * _ * _ = _
    rw [dzBar_zero_of_not_differentiableAt hf]
    ring

theorem Param.pull_lap (h : S.Param ψ U) (hz : z ∈ U) : S.pull 1 1 (S.lap a) ψ z = dzBar (dz fun u => a (ψ u)) z := by
  unfold lap
  rw [h.pull_delBar hz]
  apply dzBar_congr
  filter_upwards [h.isOpen.mem_nhds hz] with u hu
  rw [h.pull_del hu, pull_zero]

theorem Param.res_eq (h : S.Param ψ U) (hz : z ∈ U) (ha : S.IsMeromorphicTensorAt 1 a (ψ z)) :
    S.res a (ψ z) = planeResidue (S.pull 1 0 a ψ) z := by
  have hQ : ψ z ∈ (chartAt ℂ (ψ z)).source := mem_chart_source ℂ _
  have hτ := h.analyticAt_chart_comp_param hz hQ
  have h0 := basic_deriv_ne h hz _ hQ
  have e := basic_pull_ev h hz _ hQ (p := 1) (q := 0) (a := a)
  have e' : S.pull 1 0 a ψ =ᶠ[𝓝[≠] z] fun u => S.rd 1 0 a (ψ z) ((chartAt ℂ (ψ z) ∘ ψ) u) *
      deriv (chartAt ℂ (ψ z) ∘ ψ) u := by
    filter_upwards [e.filter_mono (nhdsWithin_le_nhds (s := {z}ᶜ))] with u hu
    rw [hu]; simp
  have ha' : MeromorphicAt (S.rd 1 0 a (ψ z)) ((chartAt ℂ (ψ z) ∘ ψ) z) := ha
  rw [planeResidue_congr e', planeResidue_comp_mul_deriv ha' hτ h0]
  rfl

theorem Param.pull_mul (h : S.Param ψ U) (hz : z ∈ U) :
    S.pull (p + p') (q + q') (fun Q => a Q * b Q) ψ z = S.pull p q a ψ z * S.pull p' q' b ψ z := by
  have hj := h.jac_ne hz
  have hj' : conj (S.jac ψ z) ≠ 0 := (map_ne_zero _).2 hj
  simp only [pull, zpow_add₀ hj, zpow_add₀ hj']
  ring

theorem pull_add : S.pull p q (fun Q => a Q + b Q) ψ z = S.pull p q a ψ z + S.pull p q b ψ z := by
  simp only [pull]; ring

theorem pull_fun_mul : S.pull p q (fun Q => a Q * b Q) ψ z = a (ψ z) * S.pull p q b ψ z := by
  simp only [pull]; ring

theorem pull_conj : S.pull q p (fun Q => conj (a Q)) ψ z = conj (S.pull p q a ψ z) := by
  simp only [pull, map_mul, map_zpow₀, Complex.conj_conj]; ring

theorem pull_inv : S.pull (-p) (-q) (fun Q => (a Q)⁻¹) ψ z = (S.pull p q a ψ z)⁻¹ := by
  simp only [pull, zpow_neg, mul_inv]

theorem chartCoeff_mul : S.rd (p + p') (q + q') (fun Q => a Q * b Q) P =ᶠ[𝓝 (S.pt P)] S.rd p q a P * S.rd p' q' b P := by
  filter_upwards [(chartAt ℂ P).open_target.mem_nhds (pt_mem P)] with u hu using (param_loc P).pull_mul hu

theorem eventuallyEq_of_chartCoeff (h : S.rd p q a P =ᶠ[𝓝 (S.pt P)] S.rd p q b P) : a =ᶠ[𝓝 P] b := by
  show ∀ᶠ x in 𝓝 P, a x = b x
  rw [← map_loc_nhds P, eventually_map]
  filter_upwards [h, (chartAt ℂ P).open_target.mem_nhds (pt_mem P)] with u hu hu'
  have hj := (param_loc P).jac_ne hu'
  have hj' : conj (S.jac (S.loc P) u) ≠ 0 := (map_ne_zero _).2 hj
  simp only [rd, pull] at hu
  have := mul_right_cancel₀ (zpow_ne_zero q hj') hu
  exact mul_right_cancel₀ (zpow_ne_zero p hj) this

theorem chartCoeff_del_eventuallyEq_dz : S.rd 1 q (S.del q a) P =ᶠ[𝓝 (S.pt P)] dz (S.rd 0 q a P) := by
  filter_upwards [(chartAt ℂ P).open_target.mem_nhds (pt_mem P)] with u hu using (param_loc P).pull_del hu

theorem chartCoeff_delBar : S.rd p 1 (S.delBar₂ p a) P =ᶠ[𝓝 (S.pt P)] dzBar (S.rd p 0 a P) := by
  filter_upwards [(chartAt ℂ P).open_target.mem_nhds (pt_mem P)] with u hu using (param_loc P).pull_delBar hu

end Surf
end AbcNumberFields.Torelli
