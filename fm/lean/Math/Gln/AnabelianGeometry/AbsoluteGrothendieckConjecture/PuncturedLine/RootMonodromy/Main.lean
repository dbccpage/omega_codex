import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.RootMonodromy.LogarithmBranch
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.MarkingStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FundamentalGroupGenerators.Gluing.HalfPlanes

namespace AbsoluteGrothendieck.PuncturedLineGroup.RootMonodromy
open Complex AbsoluteGrothendieck.CurveFundamentalGroupGenerators AbsoluteGrothendieck.CurveFundamentalGroupGenerators.GeneratorGluing
noncomputable section

theorem root_monodromy : Root_Cut := by
  intro R _ _ G _ ρ x D d κ g M r hS hL _ hr
  obtain ⟨ε, sL, sT, sR, sB, hε, hsL, hsT, hsR, hsB, h⟩ := hL
  have hM : (M : ℕ) ≠ 0 := M.ne_zero
  have cb := convex_ball d ε
  have kR : ∀ z : ℂ, 0 < z.re → 0 < z.re * Real.cos 0 + z.im * Real.sin 0 := fun z q => by simpa using q
  have kT : ∀ z : ℂ, 0 < z.im → 0 < z.re * Real.cos (Real.pi / 2) + z.im * Real.sin (Real.pi / 2) :=
    fun z q => by simpa using q
  have kL : ∀ z : ℂ, z.re < 0 → 0 < z.re * Real.cos Real.pi + z.im * Real.sin Real.pi := fun z q => by simpa using q
  have kB : ∀ z : ℂ, z.im < 0 →
      0 < z.re * Real.cos (Real.pi + Real.pi / 2) + z.im * Real.sin (Real.pi + Real.pi / 2) :=
    fun z q => by simpa [Real.cos_add, Real.sin_add] using q
  have kE : ∀ z : ℂ, 0 < z.re → 0 < z.re * Real.cos (2 * Real.pi) + z.im * Real.sin (2 * Real.pi) :=
    fun z q => by simpa using q
  have p1 : ∀ u : ℂ, d.re < u.re → 0 < (u - d).re := fun u q => by rw [sub_re]; linarith
  have p2 : ∀ u : ℂ, d.im < u.im → 0 < (u - d).im := fun u q => by rw [sub_im]; linarith
  have p3 : ∀ u : ℂ, u.re < d.re → (u - d).re < 0 := fun u q => by rw [sub_re]; linarith
  have p4 : ∀ u : ℂ, u.im < d.im → (u - d).im < 0 := fun u q => by rw [sub_im]; linarith
  obtain ⟨cR, eR⟩ := exists_const_mul_exp_rotatedLog x r d κ M hM hr 0 _ (cb.inter (convex_halfSpace_re_gt d.re)) sR hsR
    fun u hu => kR _ (p1 u hu.2)
  obtain ⟨cT, eT⟩ := exists_const_mul_exp_rotatedLog x r d κ M hM hr (Real.pi / 2) _ (cb.inter (convex_halfSpace_im_gt d.im)) sT hsT
    fun u hu => kT _ (p2 u hu.2)
  obtain ⟨cL, eL⟩ := exists_const_mul_exp_rotatedLog x r d κ M hM hr Real.pi _ (cb.inter (convex_halfSpace_re_lt d.re)) sL hsL
    fun u hu => kL _ (p3 u hu.2)
  obtain ⟨cB, eB⟩ := exists_const_mul_exp_rotatedLog x r d κ M hM hr (Real.pi + Real.pi / 2) _
    (cb.inter (convex_halfSpace_im_lt d.im)) sB hsB fun u hu => kB _ (p4 u hu.2)
  have a1 : |ε / 4| = ε / 4 := abs_of_pos (by positivity)
  have a2 : |-(ε / 4)| = ε / 4 := by rw [abs_neg, a1]
  have lp : ∀ a : ℝ, a < a + ε / 4 := fun a => by linarith
  have lm : ∀ a : ℝ, a + -(ε / 4) < a := fun a => by linarith
  have q1 : cT = cR := by
    have m := mem_ball_mk d (ε / 4) (ε / 4) ε (by rw [a1]; linarith)
    have e := eT _ ⟨m, lp _⟩
    rw [(h _ m).2.1 (lp _) (lp _), eR _ ⟨m, lp _⟩,
      rotatedLog_eq_of_add_pi_div_two 0 (Real.pi / 2) _ (kR _ (p1 _ (lp _))) (kT _ (p2 _ (lp _))) (by ring)] at e
    exact (mul_right_cancel₀ (exp_ne_zero _) e).symm
  have q2 : cL = cT := by
    have m := mem_ball_mk d (-(ε / 4)) (ε / 4) ε (by rw [a1, a2]; linarith)
    have e := eL _ ⟨m, lm _⟩
    rw [(h _ m).1 (lm _) (lp _), eT _ ⟨m, lp _⟩,
      rotatedLog_eq_of_add_pi_div_two (Real.pi / 2) Real.pi _ (kT _ (p2 _ (lp _))) (kL _ (p3 _ (lm _))) (by ring)] at e
    exact (mul_right_cancel₀ (exp_ne_zero _) e).symm
  have q3 : cB = cL := by
    have m := mem_ball_mk d (-(ε / 4)) (-(ε / 4)) ε (by rw [a2]; linarith)
    have e := eL _ ⟨m, lm _⟩
    rw [(h _ m).2.2.1 (lm _) (lm _), eB _ ⟨m, lm _⟩,
      rotatedLog_eq_of_add_pi_div_two Real.pi (Real.pi + Real.pi / 2) _ (kL _ (p3 _ (lm _))) (kB _ (p4 _ (lm _))) rfl] at e
    exact mul_right_cancel₀ (exp_ne_zero _) e
  rw [← sub_eq_zero]
  apply hS.red
  have ho : IsOpen (Metric.ball d ε ∩ ({u : ℂ | d.re < u.re} ∩ {u : ℂ | u.im < d.im})) :=
    Metric.isOpen_ball.inter ((isOpen_lt continuous_const continuous_re).inter
      (isOpen_lt continuous_im continuous_const))
  have m := mem_ball_mk d (ε / 4) (-(ε / 4)) ε (by rw [a1, a2]; linarith)
  refine (infinite_of_mem_nhds _ (ho.mem_nhds ⟨m, lp _, lm _⟩)).mono ?_
  rintro u ⟨hu, u1, u2⟩
  refine ⟨sR u, hsR.1 u ⟨hu, u1⟩, ?_⟩
  rw [map_sub, map_smul, ← (h u hu).2.2.2 u1 u2 r, eB u ⟨hu, u2⟩, eR u ⟨hu, u1⟩,
    rotatedLog_eq_of_add_pi_div_two (Real.pi + Real.pi / 2) (2 * Real.pi) _ (kB _ (p4 u u2)) (kE _ (p1 u u1)) (by ring), rotatedLog_two_pi,
    q3, q2, q1, add_div, exp_add, eC, smul_eq_mul]
  ring

end
end AbsoluteGrothendieck.PuncturedLineGroup.RootMonodromy
