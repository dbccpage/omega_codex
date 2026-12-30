import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Characters.RadialIntegrand

open Filter Complex Matrix MeasureTheory Set
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CharacterPolarCoordinates
open GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittakerIntegrals

theorem main : St_rc → ModulusCharacterKernelRules → UnitsIntegralIsHaar → St_pol := by
  intro _ hch hhu 𝕜 _ _ _ μ hμ
  have := hμ
  obtain ⟨hB, ν, hν, hk⟩ := hhu 𝕜 μ hμ
  have := hB
  have := hν
  obtain ⟨hmul, hpos, hmc, hx, hadd, hw0, hw1, _⟩ := hch 𝕜
  refine ⟨μ.real (Metric.ball 0 1), cpos μ, fun i F => ⟨?_, ?_⟩⟩
  · split_ifs with hw
    · have h1 : (fun t : 𝕜ˣ => ch (i, 0) t * F (md t.val)) = fun u : 𝕜ˣ => F (md u.val) := by
        funext t; rw [hw0 i t hw, one_mul]
      rw [h1]; unfold UnitsIntegral; rw [integrand F]; exact rad μ (fun r => F r / r)
    · obtain ⟨u, hu1, hu2⟩ := hw1 i hw
      rw [(hk _).2]
      have h := integral_mul_left_eq_self (μ := ν) (fun t : 𝕜ˣ => ch (i, 0) t * F (md t.val)) u
      have hu3 : md u.val = 1 := by simp [md, hu1]
      have h2 : (fun t : 𝕜ˣ => ch (i, 0) (u * t) * F (md (u * t).val))
          = fun t : 𝕜ˣ => ch (i, 0) u * (ch (i, 0) t * F (md t.val)) := by
        funext t
        rw [((hx (i, 0)).2.2 u t).1, Units.val_mul, hmul, hu3, one_mul, mul_assoc]
      rw [h2, integral_const_mul] at h
      have h3 : (ch (i, 0) u - 1) * ∫ t : 𝕜ˣ, ch (i, 0) t * F (md t.val) ∂ν = 0 := by linear_combination h
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd (sub_eq_zero.1 h4) hu2
      · exact h4
  · intro hc hi
    rw [(hk _).1]
    have hcont : Continuous (fun t : 𝕜ˣ => ch (i, 0) t * F (md t.val)) := by
      refine (hx (i, 0)).1.mul ?_
      exact hc.comp_continuous (hmc.comp Units.continuous_val) (fun t => hpos t.val t.ne_zero)
    have hI : Integrable (fun t : 𝕜ˣ => ((‖F (md t.val)‖ : ℝ) : ℂ)) ν := by
      rw [← (hk _).1]; unfold IUc
      rw [integrand (fun r => ((‖F r‖ : ℝ) : ℂ))]
      refine integrable_comp_modulus_of_integrableOn_Ioi μ (fun r => ((‖F r‖ : ℝ) : ℂ) / r) ?_
      refine IntegrableOn.congr_fun (f := fun r => ((‖F r / r‖ : ℝ) : ℂ)) (hi.norm.ofReal (𝕜 := ℂ)) (fun r hr => ?_) measurableSet_Ioi
      have hr' : (0 : ℝ) < r := hr
      simp [abs_of_pos hr']
    refine hI.mono hcont.aestronglyMeasurable (ae_of_all _ fun t => ?_)
    have h5 := ((hx (i, 0)).2.2 t t).2.2.2.2.1
    rw [norm_mul, h5]
    simp
end GeneralLinearForms.Proofs₂.CharacterPolarCoordinates
