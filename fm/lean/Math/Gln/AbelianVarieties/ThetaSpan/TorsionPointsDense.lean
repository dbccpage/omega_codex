import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaMap.EvenLevels

noncomputable section

namespace AbcNumberFields.ThetaHeights.TorusJoin

open Complex Matrix AnalyticThetaSeries.K ThetaBound MvPolynomial

theorem eval_theta_eq_zero_of_torsion_points (g N k : ℕ) (hN : 0 < N) (hN2 : 2 ∣ N) (τ : Matrix (Fin g) (Fin g) ℂ)
    (G : MvPolynomial (Characteristic g N) ℂ) (hτ : Siegel τ) (hG : G.IsHomogeneous k)
    (hvan : ∀ p q, eval (thetaFunctionVector N τ (torsionPoint τ (N * k.factorial) p q)) G = 0) (z : Fin g → ℂ) :
    eval (thetaFunctionVector N τ z) G = 0 := by
  have h : InSiegelHalfSpace₂ τ := hτ
  by_contra hz
  set G' : MvPolynomial (Characteristic g N) ℂ :=
    bind₁ (fun c => C (ex (characteristicFirst N c ⬝ᵥ characteristicSecond N c)) * X c) G with hG'def
  have hG' : G'.IsHomogeneous k := by
    simpa using hG.aeval (fun c => C (ex (characteristicFirst N c ⬝ᵥ characteristicSecond N c)) * X c)
      (fun c => (isHomogeneous_X ℂ c).C_mul _)
  have ev : ∀ a : V (Fin g), eval (point N τ a) G' =
      ex (cx a.1 ⬝ᵥ per τ a) ^ k * eval (thetaFunctionVector N τ (per τ a)) G := by
    intro a
    rw [← eval_smul_of_isHomogeneous hG, hG'def]
    change eval₂Hom (RingHom.id ℂ) (point N τ a) (bind₁ _ G) = _
    rw [eval₂Hom_bind₁]
    change eval (fun c => eval (point N τ a)
      (C (ex (characteristicFirst N c ⬝ᵥ characteristicSecond N c)) * X c)) G = _
    refine congrArg (fun x => eval x G) ?_
    funext c
    simp only [eval_mul, eval_C, eval_X, Pi.smul_apply, smul_eq_mul, thetaFunctionVector, point_eq h,
      ← mul_assoc, ← ex_add₂]
    congr 2
    ring
  obtain ⟨a0, rfl⟩ := exists_per_eq h z
  set H : MvPolynomial (Fin 1 × ThetaIndex (Fin g) N) ℂ := rename (fun c : Characteristic g N => ((0 : Fin 1), c)) G'
    with hHdef
  have hw : H.IsWeightedHomogeneous (fun v : Fin 1 × ThetaIndex (Fin g) N => (Pi.single v.1 1 : Fin 1 → ℕ)) fun _ => k := by
    intro d hd
    have hH : H.IsHomogeneous k := hG'.rename_isHomogeneous
    have := hH hd
    funext j
    simp only [Finsupp.weight_apply, Finsupp.sum, Pi.one_apply, smul_eq_mul, mul_one] at this
    rw [← this, Finsupp.weight_apply, Finsupp.sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Pi.smul_apply, Subsingleton.elim v.1 j, Pi.single_eq_same, smul_eq_mul, mul_one]
  obtain ⟨l, hl⟩ := torsionDense g N (N * k.factorial) k 1 τ {H} h (even_iff_two_dvd.2 hN2)
    (Nat.mul_pos hN (Nat.factorial_pos k)).ne' dvd_rfl
    (by rw [Finset.sum_singleton]; exact (totalDegree_rename_le _ _).trans hG'.totalDegree_le)
    (by
      intro H' hH'
      rw [Finset.mem_singleton] at hH'
      subst hH'
      refine ⟨⟨fun _ => k, hw⟩, fun _ => a0, ?_⟩
      rw [hHdef, eval_rename]
      change eval (point N τ a0) G' ≠ 0
      rw [ev]
      exact mul_ne_zero (pow_ne_zero _ (ex_ne_zero₂ _)) hz)
  have hl0 := hl H (Finset.mem_singleton_self _)
  rw [hHdef, eval_rename] at hl0
  change eval (point N τ (torsion (N * k.factorial) (l 0))) G' ≠ 0 at hl0
  rw [ev, per_torsion, hvan, mul_zero] at hl0
  exact hl0 rfl

end AbcNumberFields.ThetaHeights.TorusJoin
