import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.RationalCurves.LagrangeIdempotents

open Matrix Polynomial

namespace MumfordTateTateForms

variable {n : ℕ} {L : Type} [Field L] [Algebra ℚ L] [DecidableEq L] (S : Finset L)

noncomputable def torusCurveDiagonalEntry (K : S → S → ℕ) (a : S) : L[X] :=
  ∏ r : S, (1 - C (r : L) * X) ^ K a r

noncomputable def torusCurveScalarFactor (N : ℕ) : L[X] :=
  ∏ r : S, (1 - C (r : L) * X) ^ N

noncomputable def torusPolynomialCurve (Z : Matrix (Fin n) (Fin n) L) (K : S → S → ℕ) :
    Matrix (Fin n) (Fin n) L[X] :=
  fun i j => ∑ a : S, C (lagrangeIdempotent S Z a i j) * torusCurveDiagonalEntry S K a

theorem torusCurveDiagonalEntry_coeff (K : S → S → ℕ) (a : S) :
    (torusCurveDiagonalEntry S K a).coeff 0 = 1 ∧ (torusCurveDiagonalEntry S K a).coeff 1 = -∑ r : S, (K a r : L) * r := by
  have h := coeff_zero_one_prod_of_coeff_zero_eq_one Finset.univ (fun r : S => (1 - C (r : L) * X) ^ K a r)
    (fun r _ => (coeff_zero_one_pow_of_coeff_zero_eq_one _ (coeff_zero_one_one_sub_C_mul_X (r : L)).1 _).1)
  refine ⟨h.1, ?_⟩
  rw [torusCurveDiagonalEntry, h.2, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(coeff_zero_one_pow_of_coeff_zero_eq_one _ (coeff_zero_one_one_sub_C_mul_X (r : L)).1 _).2, (coeff_zero_one_one_sub_C_mul_X (r : L)).2, mul_neg]

theorem torusCurveScalarFactor_coeff (N : ℕ) :
    (torusCurveScalarFactor S N).coeff 0 = 1 ∧ (torusCurveScalarFactor S N).coeff 1 = -((N : L) * ∑ r : S, (r : L)) := by
  have h := coeff_zero_one_prod_of_coeff_zero_eq_one Finset.univ (fun r : S => (1 - C (r : L) * X) ^ N)
    (fun r _ => (coeff_zero_one_pow_of_coeff_zero_eq_one _ (coeff_zero_one_one_sub_C_mul_X (r : L)).1 _).1)
  refine ⟨h.1, ?_⟩
  rw [torusCurveScalarFactor, h.2, Finset.mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [(coeff_zero_one_pow_of_coeff_zero_eq_one _ (coeff_zero_one_one_sub_C_mul_X (r : L)).1 _).2, (coeff_zero_one_one_sub_C_mul_X (r : L)).2, mul_neg]

theorem torusPolynomialCurve_map_eval (Z : Matrix (Fin n) (Fin n) L) (K : S → S → ℕ) (t : L) :
    (torusPolynomialCurve S Z K).map (eval t) = ∑ a : S, (torusCurveDiagonalEntry S K a).eval t • lagrangeIdempotent S Z a := by
  ext i j
  simp only [torusPolynomialCurve, Matrix.map_apply, eval_finset_sum, eval_mul, eval_C, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

theorem torusPolynomialCurve_map_coeff (Z : Matrix (Fin n) (Fin n) L) (K : S → S → ℕ) (k : ℕ) :
    (torusPolynomialCurve S Z K).map (fun p => p.coeff k) =
      ∑ a : S, (torusCurveDiagonalEntry S K a).coeff k • lagrangeIdempotent S Z a := by
  ext i j
  simp only [torusPolynomialCurve, Matrix.map_apply, finset_sum_coeff, coeff_C_mul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => mul_comm _ _

section Galois

variable (hS : ∀ σ : L ≃ₐ[ℚ] L, ∀ s ∈ S, σ s ∈ S) [FiniteDimensional ℚ L]

theorem torusCurve_exponent_galois_invariant (D N : ℕ) (K : S → S → ℕ)
    (hK : ∀ a r, (K a r : ℚ) = D * nodeSectionGaloisAverage S hS a r + N) (σ : L ≃ₐ[ℚ] L) (a r : S) :
    K (nodeGaloisAction S hS σ a) (nodeGaloisAction S hS σ r) = K a r := by
  have h3 : nodeSectionGaloisAverage S hS ((nodeGaloisAction S hS σ a : S) : L) (nodeGaloisAction S hS σ r) =
      nodeSectionGaloisAverage S hS a r := nodeSectionGaloisAverage_invariant S hS σ a r
  apply Nat.cast_injective (R := ℚ)
  rw [hK, hK, h3]

theorem torusCurveDiagonalEntry_map (D N : ℕ) (K : S → S → ℕ)
    (hK : ∀ a r, (K a r : ℚ) = D * nodeSectionGaloisAverage S hS a r + N) (σ : L ≃ₐ[ℚ] L) (a : S) :
    (torusCurveDiagonalEntry S K a).map (σ : L →+* L) = torusCurveDiagonalEntry S K (nodeGaloisAction S hS σ a) := by
  unfold torusCurveDiagonalEntry
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X]
  refine Fintype.prod_bijective _ (nodeGaloisAction_bijective S hS σ) _ _ (fun r => ?_)
  rw [torusCurve_exponent_galois_invariant S hS D N K hK σ a r]
  rfl

include hS in
theorem torusCurveScalarFactor_map (N : ℕ) (σ : L ≃ₐ[ℚ] L) :
    (torusCurveScalarFactor S N).map (σ : L →+* L) = torusCurveScalarFactor S N := by
  unfold torusCurveScalarFactor
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X]
  exact Fintype.prod_bijective _ (nodeGaloisAction_bijective S hS σ) _ _ (fun r => rfl)

theorem torusPolynomialCurve_map_algEquiv (Y : Matrix (Fin n) (Fin n) ℚ) (D N : ℕ) (K : S → S → ℕ)
    (hK : ∀ a r, (K a r : ℚ) = D * nodeSectionGaloisAverage S hS a r + N) (σ : L ≃ₐ[ℚ] L) (i j : Fin n) :
    (torusPolynomialCurve S (Y.map (algebraMap ℚ L)) K i j).map (σ : L →+* L) =
      torusPolynomialCurve S (Y.map (algebraMap ℚ L)) K i j := by
  unfold torusPolynomialCurve
  rw [Polynomial.map_sum]
  simp only [Polynomial.map_mul, Polynomial.map_C]
  refine Fintype.sum_bijective _ (nodeGaloisAction_bijective S hS σ) _ _ (fun a => ?_)
  have he := congrArg (fun M : Matrix (Fin n) (Fin n) L => M i j) (lagrangeIdempotent_map S hS Y σ a)
  simp only [Matrix.map_apply] at he
  rw [torusCurveDiagonalEntry_map S hS D N K hK σ a, ← he]
  rfl

theorem exists_rat_polynomial_map_eq_of_galois_fixed [IsGalois ℚ L] (f : L[X]) (hf : ∀ σ : L ≃ₐ[ℚ] L, f.map (σ : L →+* L) = f) :
    ∃ g : ℚ[X], g.map (algebraMap ℚ L) = f := by
  rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
  intro k
  have hk : f.coeff k ∈ (⊥ : IntermediateField ℚ L) := by
    rw [IsGalois.mem_bot_iff_fixed]
    intro σ
    have := congrArg (fun p : L[X] => p.coeff k) (hf σ)
    simpa [Polynomial.coeff_map] using this
  exact IntermediateField.mem_bot.mp hk

theorem lmC15_key (Z : Matrix (Fin n) (Fin n) L) (hZ : aeval Z (∏ r ∈ S, (X - C r)) = 0)
    (D N : ℕ) (K : S → S → ℕ) (hK : ∀ a r, (K a r : ℚ) = D * nodeSectionGaloisAverage S hS a r + N)
    (J : Type) [Fintype J] [DecidableEq J] (t : L) :
    ∃ G : L[X], G.eval 0 = (torusCurveScalarFactor S N).eval t ^ Fintype.card J ∧
      ∀ w : (J → Fin n) → L, ev w ((torusPolynomialCurve S Z K).map (eval t)) =
        ∑ k ∈ Finset.range (G.natDegree + 1), G.coeff k • (der Z)^[k] w := by
  classical
  set lam : (J → S) → L := fun f => ∑ j, ((f j : S) : L) with hlam
  set c : (J → S) → L := fun f => ∏ j, (torusCurveDiagonalEntry S K (f j)).eval t with hcdef
  have hc : ∀ f, c f = ∏ r : S, (1 - (r : L) * t) ^ (∑ j, K (f j) r) := by
    intro f
    simp only [hcdef, torusCurveDiagonalEntry, eval_prod, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rw [Finset.prod_comm]
    exact Finset.prod_congr rfl fun r _ => Finset.prod_pow_eq_pow_sum _ _ _
  have hE : ∀ f r, ((∑ j, K (f j) r : ℕ) : ℚ) =
      D * nodeSectionGaloisAverage S hS (lam f) r + Fintype.card J * N := by
    intro f r
    push_cast
    simp_rw [hK]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, nodeSectionGaloisAverage_sum S hS (fun j => ((f j : S) : L)) r]
    simp [hlam, Finset.sum_const, Finset.card_univ]
  have hsame : ∀ f f', lam f = lam f' → c f = c f' := by
    intro f f' h
    rw [hc, hc]
    refine Finset.prod_congr rfl fun r _ => ?_
    have : (∑ j, K (f j) r) = (∑ j, K (f' j) r) := by
      apply Nat.cast_injective (R := ℚ)
      rw [hE, hE, h]
    rw [this]
  have hzero : ∀ f, lam f = 0 → c f = (torusCurveScalarFactor S N).eval t ^ Fintype.card J := by
    intro f h
    have hN : ∀ r, ∑ j, K (f j) r = Fintype.card J * N := by
      intro r
      apply Nat.cast_injective (R := ℚ)
      rw [hE, h, nodeSectionGaloisAverage_zero]
      push_cast
      ring
    rw [hc]
    simp only [torusCurveScalarFactor, eval_prod, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [hN r, pow_mul']
  set h : L → L := fun v => if hv : ∃ f, lam f = v then c (Classical.choose hv)
    else (torusCurveScalarFactor S N).eval t ^ Fintype.card J with hhdef
  have hh : ∀ f, h (lam f) = c f := by
    intro f
    have hv : ∃ f', lam f' = lam f := ⟨f, rfl⟩
    simp only [hhdef, dif_pos hv]
    exact hsame _ _ (Classical.choose_spec hv)
  have hh0 : h 0 = (torusCurveScalarFactor S N).eval t ^ Fintype.card J := by
    by_cases hv : ∃ f, lam f = 0
    · simp only [hhdef, dif_pos hv]
      exact hzero _ (Classical.choose_spec hv)
    · simp only [hhdef, dif_neg hv]
  set V : Finset L := insert 0 (Finset.univ.image lam) with hV
  obtain ⟨G, hGdef⟩ : ∃ G, G = Lagrange.interpolate V id h := ⟨_, rfl⟩
  have hG : ∀ v ∈ V, G.eval v = h v := fun v hv => by
    rw [hGdef]
    exact Lagrange.eval_interpolate_at_node (r := h) (Set.injOn_id _) hv
  refine ⟨G, by rw [hG 0 (Finset.mem_insert_self _ _), hh0], fun w => ?_⟩
  have hev := tensorEval_sum_smul_eq_sum_tensorSlotPart w (fun a : S => (torusCurveDiagonalEntry S K a).eval t) (lagrangeIdempotent S Z)
  rw [torusPolynomialCurve_map_eval, hev, ← sum_eval_smul_tensorSlotPart Z (fun a : S => (a : L)) (lagrangeIdempotent S Z)
    (sum_lagrangeIdempotent S Z hZ) (lagrangeIdempotent_mul S Z hZ) w G]
  refine Finset.sum_congr rfl fun f _ => ?_
  rw [hG _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ f))), hh]

end Galois

end MumfordTateTateForms
