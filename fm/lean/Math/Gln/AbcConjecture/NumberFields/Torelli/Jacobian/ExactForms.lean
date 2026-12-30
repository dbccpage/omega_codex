import Gln.AbcConjecture.NumberFields.Torelli.Jacobian.Statements
import Gln.AbcConjecture.NumberFields.Torelli.Curve.Corollaries

namespace AbcNumberFields.Torelli

open Complex MeasureTheory Set Filter Metric
open scoped InnerProductSpace Topology ComplexConjugate Real ContDiff

private lemma exists_local_primitive (hL : LocalPrim) {S : Surf} {a b : S.C → ℂ} (hab : S.IsClosedForm a b)
    (Q : S.C) :
    ∃ F : ℂ → ℂ, ∃ r > 0, ContDiffOn ℝ ∞ F (ball (S.pt Q) r) ∧ dz F (S.pt Q) = a Q ∧
      dzBar F (S.pt Q) = b Q ∧ ∀ w ∈ ball (S.pt Q) r,
        S.Joins Q (S.loc Q w) (S.seg (S.loc Q) (S.pt Q) w) ∧
          S.seg (S.loc Q) (S.pt Q) w a b = F w - F (S.pt Q) := by
  obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (chartAt ℂ Q).open_target (S.pt Q) (Surf.pt_mem Q)
  have hψ : S.Param (S.loc Q) (ball (S.pt Q) r) :=
    ⟨isOpen_ball, (Surf.param_loc Q).inj.mono hsub, (Surf.param_loc Q).cont.mono hsub,
      fun z hz => (Surf.param_loc Q).an z (hsub hz)⟩
  obtain ⟨F, hF, hd⟩ := hL S a b (S.loc Q) (S.pt Q) r hab hψ
  have hc : S.pt Q ∈ ball (S.pt Q) r := mem_ball_self hr
  obtain ⟨h1, h2, h3⟩ := hd (S.pt Q) hc
  refine ⟨F, r, hr, hF, ?_, ?_, fun w hw => ⟨?_, h3 w hw⟩⟩
  · rw [h1]; exact Surf.chartCoeff_center 1 0 a Q
  · rw [h2]; exact Surf.chartCoeff_center 0 1 b Q
  · have hj := Surf.Joins.step (S := S) hψ hc hw
    rwa [Surf.loc_pt] at hj

private lemma smoothAt_of_eq_on_ball {S : Surf} {u : S.C → ℂ} {Q : S.C} {G : ℂ → ℂ} {r : ℝ}
    (hr : 0 < r) (hG : ContDiffOn ℝ ∞ G (ball (S.pt Q) r))
    (hu : ∀ w ∈ ball (S.pt Q) r, u (S.loc Q w) = G w) :
    S.SmoothAt 0 0 u Q ∧ S.del 0 u Q = dz G (S.pt Q) ∧ S.delBar₂ 0 u Q = dzBar G (S.pt Q) := by
  have hev : ∀ z ∈ ball (S.pt Q) r, S.rd 0 0 u Q =ᶠ[𝓝 z] G := fun z hz => by
    rw [Surf.chartCoeff_type_zero_zero]
    exact Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hu
  refine ⟨?_, wirtingerDz_congr (hev _ (mem_ball_self hr)), dzBar_congr (hev _ (mem_ball_self hr))⟩
  exact Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_self hr)) fun z hz =>
    (hG.contDiffAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq (hev z hz)

theorem Abel.exact_proof [UptoEnergy] : LocalPrim → JoinLaws → Exact := by
  intro hL hJ S a b hab
  obtain ⟨P₀⟩ : Nonempty S.C := inferInstance
  choose I hI using (hJ S).1 P₀
  have loop : ∀ Q J, S.Joins P₀ Q J → S.Joins P₀ P₀ (J + -I Q) := fun Q J hQ =>
    hQ.trans ((hJ S).2 P₀ Q (I Q) (hI Q)).1
  have local_eq : ∀ Q, ∃ F : ℂ → ℂ, ∃ r > 0, ContDiffOn ℝ ∞ F (ball (S.pt Q) r) ∧
      dz F (S.pt Q) = a Q ∧ dzBar F (S.pt Q) = b Q ∧ ∀ w ∈ ball (S.pt Q) r,
        S.Joins P₀ (S.loc Q w) (I Q + S.seg (S.loc Q) (S.pt Q) w) ∧
          (I Q + S.seg (S.loc Q) (S.pt Q) w) a b = I Q a b + (F w - F (S.pt Q)) := by
    intro Q
    obtain ⟨F, r, hr, hF, h1, h2, h3⟩ := exists_local_primitive hL hab Q
    refine ⟨F, r, hr, hF, h1, h2, fun w hw => ⟨(hI Q).trans (h3 w hw).1, ?_⟩⟩
    rw [Pi.add_apply, Pi.add_apply, (h3 w hw).2]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have wd : ∀ Q J, S.Joins P₀ Q J → J a b = I Q a b := by
      intro Q J hQ
      have h0 := h P₀ _ (loop Q J hQ)
      simp only [Pi.add_apply, Pi.neg_apply] at h0
      linear_combination h0
    have key : ∀ Q, S.SmoothAt 0 0 (fun R => I R a b) Q ∧ S.del 0 (fun R => I R a b) Q = a Q ∧
        S.delBar₂ 0 (fun R => I R a b) Q = b Q := by
      intro Q
      obtain ⟨F, r, hr, hF, h1, h2, h3⟩ := local_eq Q
      have hG : ContDiffOn ℝ ∞ (fun w => I Q a b + (F w - F (S.pt Q))) (ball (S.pt Q) r) :=
        contDiffOn_const.add (hF.sub contDiffOn_const)
      obtain ⟨hs, hd, hdb⟩ := smoothAt_of_eq_on_ball (u := fun R => I R a b) hr hG fun w hw => by
        rw [← wd _ _ (h3 w hw).1, (h3 w hw).2]
      refine ⟨hs, ?_, ?_⟩
      · rw [hd, ← h1]
        simp only [dz, fderiv_const_add, fderiv_sub_const]
      · rw [hdb, ← h2]
        simp only [dzBar, fderiv_const_add, fderiv_sub_const]
    exact ⟨fun R => I R a b, fun Q => (key Q).1, funext fun Q => (key Q).2.1,
      funext fun Q => (key Q).2.2⟩
  · have wd : ∀ Q J, S.Joins P₀ Q J → exp (J a b) = exp (I Q a b) := by
      intro Q J hQ
      have h0 := h P₀ _ (loop Q J hQ)
      simp only [Pi.add_apply, Pi.neg_apply, ← sub_eq_add_neg, Complex.exp_sub] at h0
      exact (div_eq_one_iff_eq (exp_ne_zero _)).1 h0
    have key : ∀ Q, S.SmoothAt 0 0 (fun R => exp (I R a b)) Q ∧
        S.del 0 (fun R => exp (I R a b)) Q = exp (I Q a b) * a Q ∧
        S.delBar₂ 0 (fun R => exp (I R a b)) Q = exp (I Q a b) * b Q := by
      intro Q
      obtain ⟨F, r, hr, hF, h1, h2, h3⟩ := local_eq Q
      set g : ℂ → ℂ := fun w => F w - F (S.pt Q) with hg_def
      have hg : ContDiffOn ℝ ∞ g (ball (S.pt Q) r) := hF.sub contDiffOn_const
      have hG : ContDiffOn ℝ ∞ (fun w => exp (I Q a b) * exp (g w)) (ball (S.pt Q) r) :=
        contDiffOn_const.mul hg.cexp
      obtain ⟨hs, hd, hdb⟩ :=
        smoothAt_of_eq_on_ball (u := fun R => exp (I R a b)) hr hG fun w hw => by
        rw [← wd _ _ (h3 w hw).1, (h3 w hw).2, Complex.exp_add]
      have hgd : DifferentiableAt ℝ g (S.pt Q) :=
        (hg.contDiffAt (isOpen_ball.mem_nhds (mem_ball_self hr))).differentiableAt (by simp)
      have hexp : DifferentiableAt ℝ exp (g (S.pt Q)) :=
        (Complex.differentiable_exp (𝕜 := ℝ)).differentiableAt
      have hexpC : ∀ z, DifferentiableAt ℂ exp z := fun z =>
        Complex.differentiable_exp.differentiableAt
      have e1 := wirtingerDz_comp (f := exp) (g := g) hexp hgd
      have e2 := dzBar_comp (f := exp) (g := g) hexp hgd
      have hg0 : g (S.pt Q) = 0 := sub_self _
      have hdzg : dz g (S.pt Q) = a Q := by rw [← h1]; simp only [hg_def, dz, fderiv_sub_const]
      have hdzbg : dzBar g (S.pt Q) = b Q := by rw [← h2]; simp only [hg_def, dzBar, fderiv_sub_const]
      rw [dz_eq_deriv_of_holomorphic (hexpC _), dzBar_eq_zero_of_holomorphic (hexpC _), Complex.deriv_exp, hg0, Complex.exp_zero]
        at e1 e2
      refine ⟨hs, ?_, ?_⟩
      · rw [hd, wirtingerDz_const_mul, e1, hdzg]; ring
      · rw [hdb, dzBar_const_mul, e2, hdzbg]; ring
    refine ⟨fun R => exp (I R a b), fun Q => (key Q).1, fun R => exp_ne_zero _,
      funext fun Q => ?_, funext fun Q => ?_⟩
    · rw [Pi.div_apply, (key Q).2.1, mul_div_cancel_left₀ _ (exp_ne_zero _)]
    · rw [Pi.div_apply, (key Q).2.2, mul_div_cancel_left₀ _ (exp_ne_zero _)]

end AbcNumberFields.Torelli
