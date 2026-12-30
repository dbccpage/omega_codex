import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.LeadingTerms.LeadingCoefficient
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.PowerSeries.EulerOperatorSolutions
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.GenusOneOnePuncture.PowerSeries.Divisibility

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.E
open AbsoluteGrothendieck PowerSeries
open scoped Classical
attribute [local instance 100] LieRing.ofAssociativeRing
variable {p : ℕ} [Fact p.Prime] {Y : Fr p} {M : OnePunctureMarking Y} {o : Fin M.C.g} (L : LineCharacters M o)
theorem exists_ev_eq_smul_and_constantCoeff_eq (sk : LeadingTermCalculus) (x y : ℚ_[p]) : ∃ w, ev w L.l = x • L.l ∧ constantCoeff (L.α 1 w) = algebraMap _ _ y := by
  obtain rfl : o = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨l1, l2, l3, l4⟩ := lineAdditive_spec L
  let A : Matrix M.C.I M.C.I ℚ_[p] := .fromBlocks (x • 1) (y • 1) 0 (-x • 1)
  have d := (sk p Y M).2.1 A (by
    rw [LieAlgebra.Symplectic.sp, mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    show A.transpose * _ = _ * (-A)
    simp [A, Matrix.J, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, Matrix.fromBlocks_multiply]) (fun i => ∑ k, A (M.e.symm i) k • M.ι k) (by simp)
  obtain ⟨w, s⟩ := d.1
  have k := fun i => ev_coeff_generator_eq_triangular_lift (ch := 1) (c := fun q => C (L.l q)) (α := 0) (by simp [l2]) (by simp) (fun _ => continuous_coeff_C_comp (continuous_of_Ac l1) _) (by simp) (fun _ => rfl) s d (M.e i) 0 one_pos
  have h := (isContinuousAdditiveFunction_map unipotent_an_holds ⟨continuous_of_Ac l1, l2⟩).2 _ ((unipotent_k0_holds p Y).2.2.1 w)
  change L.l (Y.z (M.e _)) = _ at l3 l4
  refine ⟨w, sub_eq_zero.1 (two_sided_cocycle_eq_zero_of_generators (M := M) (0 : Fin 1) (η := 1) (χ := 1) (isClosed_eq (h.1.sub ((continuous_of_Ac l1).const_smul x)) continuous_const) (fun a b => by simp [h.2, l2]; ring)
    (by simp [show L.l 1 = 0 by simpa using l2 1 1, show ev w L.l 1 = 0 by simpa using h.2 1 1]) ?_ ?_), ?_⟩
  · simpa [A, l3, l4, sub_eq_zero] using k (.inl (0 : Fin 1))
  · simpa [A, l3, l4] using k (.inr (0 : Fin 1))
  · simpa [A, Algebra.algebraMap_eq_smul_one] using leading_coeff_eq_freeAlgebra_lift L s d 0 one_pos
theorem exists_form_at_one_ne_zero (n1 : N1) : ∃ w ∈ L.W, L.α 1 w ≠ 0 := by
  obtain rfl : o = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  have s := Nat.nth_strictMono (n1 p Y M)
  choose δ d e _ using fun i => (Nat.nth_mem_of_infinite (n1 p Y M) i).2
  generalize Nat.nth _ = N at s d e
  choose w sy using fun i => (d i).1
  have y (i j) (u : j < N i + 1) : coeff j (L.α 1 (w i)) = if j = N i then 1 else 0 := by
    rw [leading_coeff_eq_freeAlgebra_lift L (sy i) (d i) j u, e]
    generalize hφ : FreeAlgebra.lift ℚ_[p] (A := Matrix (Fin 2) (Fin 2) ℂ_[p]) _ = φ
    have a : φ (M.ι (.inl (0 : Fin 1))) = !![1, 0; 0, 0] := by simp [← hφ]
    have (n : ℕ) : φ ((fun t => ⁅M.ι (.inl (0 : Fin 1)), t⁆)^[n] (M.ι (.inr (0 : Fin 1)))) = !![0, 1; 0, 0] := by
      induction n with
      | zero => simp [← hφ]
      | succ n i => rw [Function.iterate_succ_apply', Ring.lie_def, map_sub, map_mul, map_mul, i, a]; ext a b; fin_cases a <;> fin_cases b <;> simp
    rw [this]; simp [coeff_X_pow]
  obtain ⟨S, g, ne, m, f⟩ := exists_nontrivial_combination_mem L w
  have ⟨n1, n2⟩ := Nat.find_spec ne
  refine ⟨_, m, fun z => n2 ?_⟩
  have := congrArg (coeff (N (Nat.find ne))) ((f 1).symm.trans z)
  rw [map_sum, Finset.sum_eq_single_of_mem _ n1 fun i b q => ?_, coeff_C_mul, y _ _ (by omega)] at this
  · simpa using this
  rcases lt_or_gt_of_ne q with q | q
  · simp [not_not.1 fun z => Nat.find_min ne q ⟨b, z⟩]
  · have := s q
    rw [coeff_C_mul, y _ _ (by omega), if_neg (by omega), mul_zero]
theorem form_nonzero_of_leadingTermCalculus : LeadingTermCalculus → ChangeOfCentre → LA → N1 → NP := by
  intro sk tl la n1 p _ Y M o L ζ ζ' r s ne hp
  by_contra r0
  obtain ⟨A, τ, t⟩ := tl p Y M o L
  choose m t using fun w => (t _ (fun _ => Iff.rfl) (M.z (.inl o)) w).2.1 ⟨.inr o, Sum.inr_ne_inl⟩
  change ∀ w ζ η, _ = L.α (η * ζ) w at t
  obtain ⟨u, mu, u1⟩ := exists_form_at_one_ne_zero L n1
  obtain ⟨η, hη⟩ : ∃ η, η = ζ⁻¹ * ζ' := ⟨_, rfl⟩
  have u2 : L.α η u ≠ 0 := fun z => u1 (by rw [← inv_mul_cancel η, ← t, show (⟨_, m u η⟩ : A) = 0 from Subtype.ext z, map_zero]; rfl)
  have cr : ∀ w ∈ L.W, L.α 1 w * L.α η u = L.α 1 u * L.α η w := fun w mw => by
    have : (⟨_, m w ζ⟩ * ⟨_, m u ζ'⟩ : A) = ⟨_, m u ζ⟩ * ⟨_, m w ζ'⟩ := Subtype.ext (mul_left_cancel₀ r0 (show r * (L.α ζ w * L.α ζ' u) = r * (L.α ζ u * L.α ζ' w) by
      linear_combination L.α ζ' u * hp w mw - L.α ζ' w * hp u mu))
    simpa only [map_mul, MulMemClass.coe_mul, t, inv_mul_cancel, ← hη] using congrArg (fun a => (τ ζ⁻¹ a).1) this
  have η1 : (η.1 : ℂ_[p]) - 1 ≠ 0 := fun e => ne (inv_mul_eq_one.1 (hη ▸ Subtype.ext (Units.ext (sub_eq_zero.1 e))))
  clear hη hp t m
  obtain ⟨h, h1, -⟩ := exists_ev_eq_smul_and_constantCoeff_eq L sk 1 0
  obtain ⟨e, e1, e2⟩ := exists_ev_eq_smul_and_constantCoeff_eq L sk 0 1
  rw [one_smul] at h1
  choose b hb using fun w => (unipotent_k0_holds p Y).2.2.2.2.1 w h
  have br := fun ε w a => bracket_acts_as_euler_operator L ε (sk p Y M).2.2.2.2.2 a h1 (hb w)
  have s1 : rootTwistSubOne (1 : rootsOfUnity p ℂ_[p]) = X := by simp [rootTwistSubOne]
  have b1 := br 1
  have ds : PowerSeries.derivative (R := ℂ_[p]) (rootTwistSubOne η) = C (η.1 : ℂ_[p]) := by simp [rootTwistSubOne]
  simp only [s1, OneMemClass.coe_one, Units.val_one, map_one] at b1
  obtain ⟨U, l1, l2⟩ := exists_unit_eq_X_mul (constantCoeff_log (A := ℂ_[p])) lineSeries_log
  have x0 : X * rootTwistSubOne η ≠ 0 := mul_ne_zero X_ne_zero (rootTwistSubOne_ne_zero η)
  obtain ⟨ρ, ρ0, q⟩ := proportional_of_wronskian_eq_zero (mul_ne_zero u1 (pow_ne_zero 2 (rootTwistSubOne_ne_zero η))) (mul_ne_zero u2 (pow_ne_zero 2 X_ne_zero)) (mul_left_cancel₀ (a := log ℂ_[p] * (1 + X))
    (mul_ne_zero (l1 ▸ mul_ne_zero X_ne_zero U.ne_zero) fun z => by simpa using congrArg constantCoeff z) (by
      obtain ⟨a, c⟩ := commutator_mem_and_ev_eq_zero L mu (hb u)
      simp only [Derivation.leibniz, sq, smul_eq_mul, ds, derivative_X]
      linear_combination X ^ 2 * rootTwistSubOne η ^ 2 * cr _ a - X * rootTwistSubOne η ^ 2 * L.α η u * b1 u c + X ^ 2 * rootTwistSubOne η * L.α 1 u * br η u c))
  obtain ⟨μ, hμ⟩ : ∃ μ : WordCombination Y → ℂ_[p]⟦X⟧, ∀ w, μ w = L.α η w * X ^ 2 - C ρ * (L.α 1 w * rootTwistSubOne η ^ 2) := ⟨_, fun _ => rfl⟩
  obtain ⟨V, v⟩ : IsUnit (rootTwistSubOne η : ℂ_[p]⟦X⟧) := isUnit_iff_constantCoeff.2 (by simpa [rootTwistSubOne] using η1)
  have k (n : ℕ) : ev (b^[n] e) L.l = 0 ∧ log ℂ_[p] ^ 2 * μ (b^[n] e) = (X * rootTwistSubOne η) ^ 2 * (eulerOperatorAdd (log ℂ_[p]) (-2))^[n] ((U * V⁻¹ : ℂ_[p]⟦X⟧ˣ) ^ 2 * μ e) := by
    induction n with
    | zero => exact ⟨by simpa using e1, by rw [Function.iterate_zero_apply (eulerOperatorAdd _ _), l1, ← v, ← mul_assoc, ← mul_pow, mul_assoc X, ← Units.val_mul, mul_mul_inv_cancel'_right]; rfl⟩
    | succ n i =>
      simp only [Function.iterate_succ_apply']
      generalize b^[n] e = w, (eulerOperatorAdd (log ℂ_[p]) _)^[n] _ = N at i
      refine ⟨by rw [hb w _ (lineAdditive_spec L).1, h1, i.1]; simpa using (ev_ev unipotent_an_holds h).smul 0 0 (zero_mem _), mul_left_cancel₀ x0 ?_⟩
      have j := congrArg (PowerSeries.derivative (R := ℂ_[p])) i.2
      simp only [hμ, eulerOperatorAdd, map_sub, map_neg, Derivation.leibniz, sq, smul_eq_mul, ds, derivative_X, derivative_C, map_ofNat] at i j ⊢
      linear_combination log ℂ_[p] ^ 2 * X ^ 3 * br η w i.1 - log ℂ_[p] ^ 2 * C ρ * rootTwistSubOne η ^ 3 * b1 w i.1 + X * rootTwistSubOne η * log ℂ_[p] * (1 + X) * j
        - 2 * (X * rootTwistSubOne η + log ℂ_[p] * (1 + X) * (rootTwistSubOne η + X * C (η.1 : ℂ_[p]))) * i.2 - 2 * X * rootTwistSubOne η * log ℂ_[p] ^ 2 * (L.α η w * X ^ 2 - C ρ * (L.α 1 w * rootTwistSubOne η ^ 2)) * lineSeries_log (p := p)
  obtain ⟨S, g, ⟨i, i1, i2⟩, mw, f⟩ := exists_nontrivial_combination_mem L fun n => b^[n] e
  obtain ⟨Q, hQ⟩ := exists_eq_aeval_of_euler_operator_equation constantCoeff_log lineSeries_log S (fun i => algebraMap ℚ_[p] ℂ_[p] (g i)) ⟨i, i1, by simpa using i2⟩ (-2) ((U * V⁻¹ : ℂ_[p]⟦X⟧ˣ) ^ 2 * μ e) (mul_left_cancel₀ (pow_ne_zero 2 x0) (by
    have z : μ (∑ i ∈ S, g i • b^[i] e) = 0 := mul_left_cancel₀ u1 (by rw [hμ]; linear_combination L.α 1 (∑ i ∈ S, g i • b^[i] e) * q - X ^ 2 * cr _ mw)
    rw [mul_zero, ← mul_zero (log ℂ_[p] ^ 2), ← z, hμ (∑ i ∈ S, _), f, f, mul_sub]
    simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [mul_left_comm, ← (k i).2, hμ]; ring))
  have gx : (X : ℂ_[p]⟦X⟧) ∈ B.openPolydiscSubalgebra p Unit := B.gw_of_norm_coeff_le_one (SurfaceGroupOuterActions.M.s3_X ())
  have gl : (log ℂ_[p] : ℂ_[p]⟦X⟧) ∈ B.openPolydiscSubalgebra p Unit := gw_of_norm_coeff_le_quadratic fun n => (bound_of_one_add_X_mul_derivative (c := 1) zero_le_one lineSeries_log (by simp) (fun n => by rw [coeff_one]; split_ifs <;> simp; positivity) n).trans (le_add_of_nonneg_right zero_le_one)
  have cs : (((Polynomial.X * (.C (η.1 : ℂ_[p]) * (1 + .X) - 1)) ^ 2 : Polynomial ℂ_[p]) : ℂ_[p]⟦X⟧) = (X * rootTwistSubOne η) ^ 2 := by simp [rootTwistSubOne]
  have := la p (log _) (log _ * μ e) _ Q constantCoeff_log lineSeries_log (show _ ∈ B.openPolydiscSubalgebra p Unit from mul_mem gl (hμ e ▸ sub_mem (mul_mem (gw_alpha L η e) (pow_mem gx 2)) (mul_mem (B.gw_C ρ) (mul_mem (gw_alpha L 1 e)
    (pow_mem (sub_mem (mul_mem (B.gw_C _) (add_mem (one_mem _) gx)) (one_mem _)) 2))))) (fun z => pow_ne_zero 2 x0 (cs.symm.trans (Polynomial.coe_eq_zero_iff.2 z))) (by rw [cs, ← hQ, ← mul_assoc, ← sq]; exact (k 0).2)
  obtain ⟨P, rfl⟩ := Polynomial.X_dvd_iff.2 this
  replace hQ := congrArg constantCoeff hQ
  rw [← Units.val_pow_eq_pow_val, map_mul, map_mul, map_mul, Polynomial.aeval_X, constantCoeff_log, zero_mul, (IsUnit.map _ (Units.isUnit _)).mul_right_eq_zero] at hQ
  simp [hμ, e2, ρ0, rootTwistSubOne, η1] at hQ
end ProPGrothendieck.SurfaceGroupOuterActions.K.E
