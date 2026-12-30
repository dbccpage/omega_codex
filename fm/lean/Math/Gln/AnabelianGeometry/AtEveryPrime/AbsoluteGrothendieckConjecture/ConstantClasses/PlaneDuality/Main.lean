import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.Main
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.PlaneLeibnizRule
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.ConstantClasses.PlaneDuality.FormOnAxis

namespace AbsoluteGrothendieck.ConstantClassPlane.Dual
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.ProPSurfaceGroupDuality AbsoluteGrothendieck.W71.Du Matrix

noncomputable section

theorem planeDuality_holds_atEveryPrime (p : ℕ) [Fact p.Prime] : Dual_Cut_atEveryPrime p := by
  intro hA hD hBC hCL _ X M z s H b ho hP
  obtain ⟨Q⟩ := nonempty_markedGeneratorSystem_atEveryPrime M hP
  obtain ⟨j, hj, -⟩ := ho.1
  have hj' : s.onP = j := funext fun f => (hj f).symm
  obtain ⟨θ, hθ⟩ : ∃ θ : padicIntMvPowerSeries p M.h →+* IteratedPowerSeries s.G.CC, θ = j.comp (MvPowerSeries.map (GaussFieldAbelConverse.zc p)) := ⟨_, rfl⟩
  have hθ' : s.iwasawaToPlane = θ := funext fun f => by rw [hθ]; exact (hj _).symm
  have hth : ∀ a, θ (th p a) = ex (s.β a) (s.γ a) := by
    rw [← hθ']
    exact ho.2.1
  have hd : ∀ v, dP s.β s.γ s.δ v = v ⬝ᵥ (θ ∘ basisDifferentialValueAtEveryPrime M) := fun v =>
    Finset.sum_congr rfl fun r _ => by rw [Function.comp_apply, map_sub, map_one, hth]; rfl
  have hι : ∀ f, θ (integralInversionRingHom f) = io2 (θ f) := fun f => by
    rw [hθ, RingHom.comp_apply, RingHom.comp_apply, ← inversion_map_zc, ← hj']
    exact ho.2.2.2.1 _
  let uP : Gen Q.g Q.n → (IteratedPowerSeries s.G.CC)ˣ := fun t => Units.map (θ : padicIntMvPowerSeries p M.h →* IteratedPowerSeries s.G.CC) (Q.u0 t)
  have huP : ∀ t, θ (Q.u0 t) = uP t := fun _ => rfl
  have hr : ∃ r0, θ (basisDifferentialValueAtEveryPrime M r0) ≠ 0 := by
    by_contra h
    have h0 : θ ∘ basisDifferentialValueAtEveryPrime M = 0 := funext fun r => not_not.1 fun hr => h ⟨r, hr⟩
    have e := ringHom_comp_mulVec₂ θ (basisDifferentialValueAtEveryPrime M) Q.Dm
    rw [h0, mulVec_zero, Q.hφ] at e
    have e1 := congrFun e (gx ⟨0, Q.mark.1⟩)
    rw [Function.comp_apply, bd, Q.hu, map_sub, map_one, hth, Pi.zero_apply, sub_eq_zero] at e1
    have e2 := co_ex (s.β (M.ab (Q.s (gx ⟨0, Q.mark.1⟩)))) (s.γ (M.ab (Q.s (gx ⟨0, Q.mark.1⟩)))) 1 0
    rw [e1] at e2
    have e3 : s.β (M.ab (Q.s (gx ⟨0, Q.mark.1⟩))) = 0 := by
      simpa [co, PowerSeries.coeff_one] using e2.symm
    obtain ⟨c, hc, hl⟩ := b.β_low
    have e4 := hl (M.ab (Q.s (gx ⟨0, Q.mark.1⟩)))
    rw [e3, norm_zero] at e4
    exact absurd e4 (not_le.2 (mul_pos hc (norm_pos_iff.2 (Q.ne _))))
  obtain ⟨r1, hr1⟩ := hr
  refine ⟨formMatrixInBasis Q.u0 Q.N integralInversionRingHom, fun v v' hv hv' => ?_, ⟨Q.n, fun c => M.ab (Q.s (gx c)), Q.ne, fun kk r0 => ?_⟩,
    axisForm_swap_and_eq_zero_of_constantCoeff_atEveryPrime hD hBC hCL b.hFun s ho Q hP _ rfl⟩
  · rw [hd] at hv hv'
    exact planeEulerOperator_form_leibniz_atEveryPrime hA s ho Q j hj' θ hθ r1 hr1 _ (by rw [hθ']) v v' hv hv'
  · obtain ⟨η, h1, h2⟩ := exists_cycle_formMatrixInBasis_eq_mul_coord θ integralInversionRingHom io2 hι planeInvolution_planeInvolution huP
      (fun t => by rw [← huP, ← hι, Q.inv, ringHom_map_inv_units_apply θ huP]) Q.rel Q.hN Q.hρ (Q.ker _ θ) Q.hφ
      (∏ c, (th p ((p : ℤ_[p]) ^ kk c • M.ab (Q.s (gx c))) - 1))
      (fun c => by
        rw [bd, Q.hu]
        exact (groupLike_sub_one_dvd_prime_pow_smul_sub_one _ (kk c)).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ c))) r0
    refine ⟨η, ?_, fun v hv => ?_⟩
    · rw [hd, hθ']
      exact h1
    · rw [hd] at hv
      have e := h2 v hv
      simp only [map_prod, map_sub, map_one, hth] at e
      rw [hθ']
      exact e

end

end AbsoluteGrothendieck.ConstantClassPlane.Dual
