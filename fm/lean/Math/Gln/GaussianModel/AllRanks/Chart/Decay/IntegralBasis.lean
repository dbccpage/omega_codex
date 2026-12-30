import Gln.GaussianModel.AllRanks.Chart.Decay.ShortAtomMultiples
import Gln.GaussianModel.AllRanks.Chart.Admissible

noncomputable section
namespace Grand.Tube.Multiplies
open 𝔸 Filter Topology
open Matrix hiding vec single

variable {n j ℓ : ℕ} {κ : Type} [Fintype κ] {X : Matrix (Fin n) κ 𝔸}

theorem form_le {g : Matrix (Fin n) (Fin j) ℝ} {q ρ : Matrix (Fin j) (Fin j) ℝ} {q' B : Matrix (Fin n) (Fin n) ℝ} {s K : ℝ} (p : q.PosSemidef) (p' : q'.PosSemidef)
    (u : IsUnit B) (l : s ≤ K) (norm : ∀ x, (B *ᵥ x) ⬝ᵥ (B *ᵥ x) ≤ K * (x ⬝ᵥ x)) (hg : g * ρ = B * g) (hq : ρᵀ * q * ρ = s • q) (hq' : B * q' * Bᵀ = s • q') (t) :
    quad (form g q q') (ρ *ᵥ t) ≤ K * quad (form g q q') t := by
  obtain ⟨ξ, a, b⟩ := exists_quad_form g q p' t
  obtain ⟨w, rfl⟩ := mulVec_surjective_iff_isUnit.2 ((isUnit_transpose B).2 u) ξ
  have e : q' *ᵥ s • w = B *ᵥ q' *ᵥ Bᵀ *ᵥ w := by rw [mulVec_mulVec, mulVec_mulVec, hq', smul_mulVec, mulVec_smul]
  have f : quad q' (s • w) = s * quad q' (Bᵀ *ᵥ w) := by rw [← quad_conj, transpose_transpose, hq', quad_smul, quad_smul_vec]; ring
  refine (quad_form_le g q p' _ (s • w)).trans ?_
  rw [← quad_conj, hq, quad_smul, mulVec_mulVec, hg, ← mulVec_mulVec, a, e, mulVec_add, add_sub_cancel_right, f, b]
  linarith [norm (Bᵀ *ᵥ w), mul_le_mul_of_nonneg_right l (add_nonneg (quad_nonneg p t) (quad_nonneg p' (Bᵀ *ᵥ w)))]

variable (n) [HasField n]

theorem exists_den : ∃ D : ℤ, D ≠ 0 ∧ ∀ i, ∃ A : Matrix (Fin n) (Fin n) ℤ, A.map Int.cast = D • mult n (fieldBasis n i) := by
  obtain ⟨D, h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : _ × _ × _ => mult n (fieldBasis n p.1) p.2.1 p.2.2
  choose A h using h
  exact ⟨D, nonZeroDivisors.coe_ne_zero D, fun i => ⟨of fun a b => A (i, a, b), Matrix.ext fun a b => h (i, a, b)⟩⟩

def den : ℤ := (exists_den n).choose
def basis (i : Fin (fdeg n)) : Matrix (Fin n) (Fin n) ℤ := ((exists_den n).choose_spec.2 i).choose

theorem den_ne_zero : den n ≠ 0 := (exists_den n).choose_spec.1

theorem map_basis (R : Type) [CommRing R] [Algebra ℚ R] (i) : (basis n i).map Int.cast = multIn n R (den n • fieldBasis n i) := by
  rw [multIn_eq, map_zsmul, ← show (basis n i).map Int.cast = den n • _ from ((exists_den n).choose_spec.2 i).choose_spec]; ext; simp

variable {n}

theorem regular (h : RegularAt ℓ X) {y} (l : Chain.IsLocal ℓ y) (z : ∀ i, ((basis n i)ᵀ.map Int.cast *ᵥ y) ᵥ* X.map Prod.snd = 0) : y = 0 := h y l fun a => by
  replace z (i) : y ᵥ* (multIn n 𝔸f (fieldBasis n i) * X.map Prod.snd) = 0 := (smul_eq_zero_iff_right (Int.cast_ne_zero (α := ℚ) |>.2 (den_ne_zero n))).1 <| by
    rw [← z i, transpose_map, mulVec_transpose, map_basis, vecMul_vecMul, map_zsmul, Matrix.smul_mul, vecMul_smul, Int.cast_smul_eq_zsmul]
  rw [← (fieldBasis n).sum_repr a]
  simp only [map_sum, map_smul, Matrix.sum_mul, Matrix.smul_mul, vecMul_sum, vecMul_smul, z, smul_zero, Finset.sum_const_zero]

omit [Fintype κ] in
theorem twist_vecMul {R : Type} [CommRing R] [Algebra ℚ R] (f : 𝔸 →+* R) (X : Matrix (Fin n) κ 𝔸) (y a) :
    ((twistIn n R).1 *ᵥ y) ᵥ* (multIn n R a * ((twist n).1 * -X).map f) = -((multIn n R a *ᵥ y) ᵥ* X.map f) := by
  rw [Matrix.map_mul, Matrix.map_neg _ f.map_neg, show (twist n).1.map f = _ from congrArg Units.val (map_twistIn n f)]
  simp only [← vecMul_transpose, transpose_multIn, transpose_twistIn, vecMul_vecMul, Matrix.mul_neg, vecMul_neg, Matrix.mul_assoc]

theorem dual (h : RegularAt ℓ ((twist n).1 * -X)) {y} (l : Chain.IsLocal ℓ y) (z : ∀ i, ((basis n i).map Int.cast *ᵥ y) ᵥ* X.map Prod.snd = 0) : y = 0 := by
  refine mulVec_injective_of_isUnit (twistIn n 𝔸f).isUnit ((regular h ?_ fun i => ?_).trans (mulVec_zero _).symm)
  · exact (((continuous_const.matrix_mulVec continuous_id).tendsto' 0 0 (mulVec_zero (twistIn n 𝔸f).1)).comp l).congr fun _ => mulVec_smul ..
  rw [transpose_map, mulVec_transpose, map_basis, vecMul_vecMul]
  exact (twist_vecMul (.snd ..) X ..).trans (neg_eq_zero.2 (map_basis n 𝔸f i ▸ z i))

variable (n κ) in
theorem exists_flat (C : ℝ) : ∃ D > 0, ∀ X : Matrix (Fin n) κ 𝔸, SpansBy C (((twist n).1 * -X).map Prod.fst) →
    ∀ e, ∃ i, max ‖e‖ ‖ofInt (basis n i) *ᵥ e‖ ≤ D * ‖(ofInt (basis n i) *ᵥ e) ᵥ* X.map Prod.fst‖ := by
  obtain ⟨K, k⟩ := Finite.exists_le fun i => ‖(ofInt (basis n i)).mulVecLin.toContinuousLinearMap‖
  refine ⟨max 1 K * max 1 C, by positivity, fun X h e => (h ((twistIn n ℝ).1 *ᵥ e)).imp fun i h => ?_⟩
  have a : ‖(twistIn n ℝ).1 *ᵥ e‖ = ‖e‖ := eq_of_forall_ge_iff fun r => by
    have := HasField.neZero n
    simp [pi_norm_le_iff_of_nonempty, twistIn_mulVec]
  rw [a, show _ ᵥ* (_ * Matrix.map _ Prod.fst) = _ from twist_vecMul (.fst ..) X .., norm_neg] at h
  have b : ‖e‖ ≤ max 1 C * ‖(ofInt (basis n i) *ᵥ e) ᵥ* X.map Prod.fst‖ := by
    rw [ofInt, map_basis, map_zsmul, smul_mulVec, smul_vecMul, norm_zsmul ℝ]
    exact h.trans (mul_le_mul (le_max_right ..) (le_mul_of_one_le_left (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact_mod_cast Int.one_le_abs (den_ne_zero n)))
      (norm_nonneg _) (by positivity))
  grw [mul_assoc, ← b, max_mul_of_nonneg _ _ (norm_nonneg e), one_mul]
  exact max_le_max le_rfl (ContinuousLinearMap.le_of_opNorm_le _ (k i) e)

end Grand.Tube.Multiplies
