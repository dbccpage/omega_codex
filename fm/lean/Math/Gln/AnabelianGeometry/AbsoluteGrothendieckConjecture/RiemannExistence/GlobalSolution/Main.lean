import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RiemannExistence.GlobalSolution.Gluing

namespace AbsoluteGrothendieck.RiemannExistenceFunctionRing.GlobalSolution
open Filter Topology

theorem so_sol : BanachHolomorphicSplitting.BirkhoffFactorisationAnnulus → Log_Cut → Strip_Cut → Far_Cut → Sol_Cut := by
  intro hA hL hS hF E _ _ _ G _ _ φ m a g ha
  obtain ⟨R, hR, hD⟩ : ∃ R : ℝ, 0 < R ∧ ∀ i : Fin m, ‖a i‖ < R := by
    refine ⟨(∑ i : Fin m, ‖a i‖) + 1, by positivity, fun i => ?_⟩
    have := Finset.single_le_sum (f := fun i : Fin m => ‖a i‖) (fun j _ => norm_nonneg (a j)) (Finset.mem_univ i)
    linarith
  have re : ∀ (u : ℂ) (r : ℝ), ‖u‖ < r → -r < u.re ∧ u.re < r := fun u r hu =>
    abs_lt.1 ((Complex.abs_re_le_norm u).trans_lt hu)
  obtain ⟨Ph, hPh, hb⟩ := hS E m a (fun i : Fin m => φ (g i)) (-(R + 3)) (R + 3) ha
    (fun i => re _ _ (by linarith [hD i]))
    (fun i => hL E _ (orderOf (g i)) (orderOf_pos _) (by rw [← map_pow, pow_orderOf_eq_one, map_one]))
  obtain ⟨Ps, l, C, hPs⟩ := hF E G φ m a g R ha hR hD
  refine glue hA (fun u : ℂ => φ (jmp a g u)) (fun u => (Group.isUnit _).map φ) (Set.range a) R hR ?_ Ph Ps l C ?_ ?_ hPs
  · rintro _ ⟨i, rfl⟩
    exact hD i
  · intro u hu hd
    have h := hPh u (re u _ hu).1 (re u _ hu).2 hd
    rw [jump_map₂] at h
    exact h
  · rintro _ ⟨i, rfl⟩
    exact hb i

end AbsoluteGrothendieck.RiemannExistenceFunctionRing.GlobalSolution
