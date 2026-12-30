import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.RationalCurves.TorusDiagonalEntries

open Matrix Polynomial

namespace MumfordTateTateForms

variable {n : ℕ} {L : Type} [Field L] [Algebra ℚ L]

theorem tensor_ev_map_algebraMap {J : Type} [Fintype J] [DecidableEq J] (w : (J → Fin n) → ℚ)
    (R : Matrix (Fin n) (Fin n) ℚ) :
    (fun I => algebraMap ℚ L (ev w R I)) =
      ev (fun i => algebraMap ℚ L (w i)) (R.map (algebraMap ℚ L)) := by
  funext I
  simp only [ev, map_sum, map_mul, map_prod, Matrix.map_apply]

theorem tensor_der_map_algebraMap {J : Type} [Fintype J] [DecidableEq J] (Y : Matrix (Fin n) (Fin n) ℚ)
    (w : (J → Fin n) → ℚ) :
    (fun I => algebraMap ℚ L (der Y w I)) =
      der (Y.map (algebraMap ℚ L)) (fun i => algebraMap ℚ L (w i)) := by
  funext I
  simp only [der, map_sum, map_mul, Matrix.map_apply]

theorem tensor_der_iterate_map_algebraMap {J : Type} [Fintype J] [DecidableEq J] (Y : Matrix (Fin n) (Fin n) ℚ)
    (w : (J → Fin n) → ℚ) (k : ℕ) :
    (fun I => algebraMap ℚ L ((der Y)^[k] w I)) =
      (der (Y.map (algebraMap ℚ L)))^[k] (fun i => algebraMap ℚ L (w i)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', tensor_der_map_algebraMap, ih]

theorem exists_isCurve_of_aeval_prod_X_sub_C_eq_zero [DecidableEq L] [FiniteDimensional ℚ L] [IsGalois ℚ L] (S : Finset L)
    (hS : ∀ σ : L ≃ₐ[ℚ] L, ∀ s ∈ S, σ s ∈ S) (Y : Matrix (Fin n) (Fin n) ℚ)
    (hZ : aeval (Y.map (algebraMap ℚ L)) (∏ r ∈ S, (X - C r)) = 0) :
    ∃ P q c, c ≠ 0 ∧ IsCurve Y P q c := by
  obtain ⟨D, hD, N, K0, hK0⟩ := exists_nat_eq_mul_rat_add (fun p : S × S => nodeSectionGaloisAverage S hS (p.1 : L) p.2)
  obtain ⟨K, hKdef⟩ : ∃ K : S → S → ℕ, K = fun a r => K0 (a, r) := ⟨_, rfl⟩
  have hK : ∀ a r, (K a r : ℚ) = D * nodeSectionGaloisAverage S hS a r + N := by
    intro a r
    rw [hKdef]
    exact hK0 (a, r)
  choose Pm hPm using fun i j =>
    exists_rat_polynomial_map_eq_of_galois_fixed (torusPolynomialCurve S (Y.map (algebraMap ℚ L)) K i j)
      (fun σ => torusPolynomialCurve_map_algEquiv S hS Y D N K hK σ i j)
  obtain ⟨q, hq⟩ := exists_rat_polynomial_map_eq_of_galois_fixed (torusCurveScalarFactor S N) (torusCurveScalarFactor_map S hS N)
  have hcard : (Fintype.card (L ≃ₐ[ℚ] L) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hinj := (algebraMap ℚ L).injective
  have hone : ∀ i j, algebraMap ℚ L ((1 : Matrix (Fin n) (Fin n) ℚ) i j) =
      (1 : Matrix (Fin n) (Fin n) L) i j := by
    intro i j
    rw [Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  refine ⟨Matrix.of Pm, q, -((D : ℚ) * Fintype.card (L ≃ₐ[ℚ] L)),
    neg_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hD.ne') hcard), ?_⟩
  have hform : ∀ (J : Type) [Fintype J] [DecidableEq J] (t : ℚ), ∃ cs : ℕ → ℚ, ∃ m : ℕ,
      0 < m ∧ cs 0 = q.eval t ^ Fintype.card J ∧ ∀ w : (J → Fin n) → ℚ,
        ev w ((Matrix.of Pm).map (eval t)) = ∑ k ∈ Finset.range m, cs k • (der Y)^[k] w := by
    intro J _ _ t
    obtain ⟨G, hG0, hGw⟩ :=
      lmC15_key S hS (Y.map (algebraMap ℚ L)) hZ D N K hK J (algebraMap ℚ L t)
    let ℓ : L →ₗ[ℚ] ℚ := ((Module.finrank ℚ L : ℚ)⁻¹) • Algebra.trace ℚ L
    have hℓ : ∀ x : ℚ, ℓ (algebraMap ℚ L x) = x := by
      intro x
      have h0 : (Module.finrank ℚ L : ℚ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
      simp only [ℓ, LinearMap.smul_apply, Algebra.trace_algebraMap, smul_eq_mul, nsmul_eq_mul]
      field_simp
    have hPt : ((Matrix.of Pm).map (eval t)).map (algebraMap ℚ L) =
        (torusPolynomialCurve S (Y.map (algebraMap ℚ L)) K).map (eval (algebraMap ℚ L t)) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.of_apply]
      rw [← hPm i j, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    have hqt : algebraMap ℚ L (q.eval t) = (torusCurveScalarFactor S N).eval (algebraMap ℚ L t) := by
      rw [← hq, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    refine ⟨fun k => ℓ (G.coeff k), G.natDegree + 1, Nat.succ_pos _, ?_, fun w => ?_⟩
    · simp only
      rw [Polynomial.coeff_zero_eq_eval_zero, hG0, ← hqt, ← map_pow, hℓ]
    · funext I
      have h1 := hGw (fun i => algebraMap ℚ L (w i))
      rw [← hPt, ← tensor_ev_map_algebraMap] at h1
      simp_rw [← tensor_der_iterate_map_algebraMap] at h1
      have h2 := congrFun h1 I
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
      have h3 := congrArg ℓ h2
      rw [hℓ, map_sum] at h3
      rw [h3]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_comm, ← Algebra.smul_def, LinearMap.map_smul, smul_eq_mul, mul_comm]
  unfold IsCurve
  refine ⟨?_, ?_, ?_, fun J _ _ => ⟨?_, ?_⟩⟩
  · apply hinj
    rw [← Polynomial.coeff_map, hq, (torusCurveScalarFactor_coeff S N).1, map_one]
  · ext i j
    apply hinj
    simp only [Matrix.map_apply, Matrix.of_apply]
    rw [← Polynomial.coeff_map, hPm, hone]
    have h1 := congrFun (congrFun (torusPolynomialCurve_map_coeff S (Y.map (algebraMap ℚ L)) K 0) i) j
    have hs : ∑ a : S, (torusCurveDiagonalEntry S K a).coeff 0 • lagrangeIdempotent S (Y.map (algebraMap ℚ L)) a = 1 := by
      simp only [(torusCurveDiagonalEntry_coeff S K _).1, one_smul]
      exact sum_lagrangeIdempotent S _ hZ
    rw [hs] at h1
    simpa only [Matrix.map_apply] using h1
  · obtain ⟨c1, hc1⟩ : ∃ c1, c1 = algebraMap ℚ L ((D : ℚ) * Fintype.card (L ≃ₐ[ℚ] L)) :=
      ⟨_, rfl⟩
    obtain ⟨T, hT⟩ : ∃ T : L, T = ∑ r : S, (r : L) := ⟨_, rfl⟩
    have hp1 : ∀ a : S, (torusCurveDiagonalEntry S K a).coeff 1 = -(c1 * a + (N : L) * T) := by
      intro a
      rw [(torusCurveDiagonalEntry_coeff S K a).2]
      congr 1
      have hKL : ∀ r, (K a r : L) =
          algebraMap ℚ L D * algebraMap ℚ L (nodeSectionGaloisAverage S hS a r) + N := by
        intro r
        rw [← map_natCast (algebraMap ℚ L), hK]
        simp only [map_add, map_mul, map_natCast]
      simp_rw [hKL, add_mul, Finset.sum_add_distrib, mul_assoc]
      rw [← Finset.mul_sum, ← Finset.mul_sum, sum_nodeSectionGaloisAverage_mul S hS a, hc1, hT, map_mul]
      ring
    have hq1 : (torusCurveScalarFactor S N).coeff 1 = -((N : L) * T) := by
      rw [(torusCurveScalarFactor_coeff S N).2, hT]
    have hM : (∑ a : S, (torusCurveDiagonalEntry S K a).coeff 1 • lagrangeIdempotent S (Y.map (algebraMap ℚ L)) a) -
        (torusCurveScalarFactor S N).coeff 1 • (1 : Matrix (Fin n) (Fin n) L) =
        algebraMap ℚ L (-((D : ℚ) * Fintype.card (L ≃ₐ[ℚ] L))) • Y.map (algebraMap ℚ L) := by
      rw [hq1]
      simp_rw [hp1]
      have hs : ∑ a : S, (-(c1 * a + (N : L) * T)) • lagrangeIdempotent S (Y.map (algebraMap ℚ L)) a =
          -(c1 • ∑ a : S, (a : L) • lagrangeIdempotent S (Y.map (algebraMap ℚ L)) a) -
            ((N : L) * T) • ∑ a : S, lagrangeIdempotent S (Y.map (algebraMap ℚ L)) a := by
        rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_neg_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [neg_add, add_smul, neg_smul, neg_smul, mul_smul, sub_eq_add_neg]
      rw [hs, sum_smul_lagrangeIdempotent S _ hZ, sum_lagrangeIdempotent S _ hZ, map_neg, ← hc1, neg_smul, neg_smul]
      abel
    ext i j
    apply hinj
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply,
      smul_eq_mul, map_sub, map_mul]
    rw [← Polynomial.coeff_map, hPm, ← Polynomial.coeff_map, hq, hone]
    have h1 := congrFun (congrFun hM i) j
    rw [← torusPolynomialCurve_map_coeff S (Y.map (algebraMap ℚ L)) K 1] at h1
    simpa only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] using h1
  · intro w hw t
    obtain ⟨cs, m, hm, hc0, hcw⟩ := hform J t
    rw [hcw w, Finset.sum_eq_single 0]
    · rw [hc0, Function.iterate_zero, id]
    · intro k _ hk
      obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      rw [Function.iterate_succ_apply, hw,
        Function.iterate_fixed (show der Y (0 : (J → Fin n) → ℚ) = 0 from map_zero (weightDerivationLinear Y)),
        smul_zero]
    · intro h0
      exact absurd (Finset.mem_range.mpr hm) h0
  · intro W hW w hwW t
    obtain ⟨cs, m, _, _, hcw⟩ := hform J t
    have hit : ∀ k : ℕ, (der Y)^[k] w ∈ W := by
      intro k
      induction k with
      | zero => exact hwW
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact hW _ ih
    rw [hcw w]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hit k)

end MumfordTateTateForms
