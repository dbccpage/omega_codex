import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.VanishingCriterion.DiagonalMaps

namespace AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
noncomputable section
variable {p : ℕ} [hp : Fact p.Prime]

def threeGeometricEigenvalues : Fin 3 → ℤ_[p] := ![1, wzγ, wzγ ^ 2]

theorem u3_U2 : ∀ j, threeGeometricEigenvalues (p := p) j ∈ U2 p := by
  intro j; fin_cases j
  · exact one_U2
  · exact gamma_mem_U2
  · exact gamma_sq_mem_U2

theorem u3_inj : Function.Injective (threeGeometricEigenvalues (p := p)) := by
  intro i j h
  have a := gamma_ne_one (p := p)
  have b := gamma_sq_ne_one (p := p)
  have c := gamma_sq_ne_gamma (p := p)
  fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (Ne.symm a) | exact absurd h a | exact absurd h (Ne.symm b) | exact absurd h b | exact absurd h (Ne.symm c) | exact absurd h c

theorem u3_norm (i : Fin 3) : ‖threeGeometricEigenvalues (p := p) i‖ = 1 := norm_U2 _ (u3_U2 i)

theorem Φ3_close (x : Lat p (Fin 3)) (i : Fin 3) : ‖latticeDiagonalMap threeGeometricEigenvalues x i - x i‖ < 1 := by
  rw [latticeDiagonalMap_apply, show threeGeometricEigenvalues i * x i - x i = (threeGeometricEigenvalues i - 1) * x i by ring]
  exact U2_norm_lt _ (u3_U2 i) _

theorem linearMap_proj_ne_zero {ι : Type} [DecidableEq ι] (j : ι) :
    (LinearMap.proj j : Lat p ι →ₗ[ℤ_[p]] ℤ_[p]) ≠ 0 := by
  intro h
  have := LinearMap.congr_fun h (fun _ => 1)
  simp at this

theorem padicDigits_zero (n : ℕ) : padicDigits (p := p) n 0 = 0 := by
  have := padicDigits_natCast_eq_mod (p := p) n 0
  simpa using this

theorem orderTwoGrowth_counterexample : CounterexampleWithoutOrderTwoGrowth p := by
  have hr : 1 < p ^ 1 := by simpa using hp.out.one_lt
  let r1 : Fin 3 → Fin (p ^ 1) := fun _ => ⟨1, hr⟩
  refine ⟨haarDistribution, 1, latticeDiagonalMap threeGeometricEigenvalues, fun j => LinearMap.proj j, threeGeometricEigenvalues, Φ3_close,
    fun j x => rfl, u3_U2, u3_inj, fun ψ h0 hm => H_char ψ h0 hm,
    fun f S hS => H_rat f (rat_ind f S hS),
    haarDistribution_invariant _ (iso_scale threeGeometricEigenvalues u3_norm),
    fun b hb => haarDistribution_invariant _ (iso_scale (fun _ => b) (fun _ => norm_U2 b hb)),
    residueCellIndicator₂ 1 r1, ?_, ?_⟩
  · rintro x ⟨j, hj⟩
    simp only [χL_apply]
    rw [if_neg]
    intro h
    have := congrArg (fun r => ((r j : Fin (p ^ 1)) : ℕ)) h
    simp only [latticeResidues, r1] at this
    rw [show x j = 0 from hj, padicDigits_zero] at this
    exact zero_ne_one this
  · rw [H_χL]
    exact inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 hp.out.ne_zero))

end
end AbsoluteGrothendieck.SecondMomentDistributions.DigitCellVanishingCriterion
