import Gln.AnabelianGeometry.Foundations.Statements.BaseChange.Part02
import Gln.AnabelianGeometry.Foundations.TraceFormula.LatticeCounting.PlaceCycle
import Gln.AnabelianGeometry.Foundations.TraceFormula.OrbitalIntegrals.TwistedRepresentative
noncomputable section
open Classical Matrix Polynomial
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {Om : Type} [Field Om]

variable {V : P ka K}
theorem lw_pow_apply (j : ℕ) (a b : Fin k) : (lw k K ^ j) a b = if (a : ℕ) = b + j then 1 else 0 := by
  induction j generalizing a b with
  | zero => simp [one_apply, Fin.ext_iff]
  | succ j ih =>
    rw [pow_succ, mul_apply]
    by_cases h : (b : ℕ) + 1 < k
    · rw [Finset.sum_eq_single ⟨_, h⟩ (fun c _ e => by simp [lw, Fin.val_ne_of_ne e]) (by simp), ih]
      simp [lw, add_left_comm, add_comm]
    · rw [if_neg (by omega)]
      exact Finset.sum_eq_zero fun c _ => by rw [lw, of_apply, if_neg (by omega), mul_zero]

theorem boundedValuationMatrices_mono {g h} (e : g ≤ h) {y} (hy : y ∈ BoundedValuationMatrices k V g) : y ∈ BoundedValuationMatrices k V h := fun a b => (hy a b).trans e

theorem pow_sub_pow_mem_boundedValuationMatrices {g y z} (hy : y ∈ BoundedValuationMatrices k V 1) (hz : z ∈ BoundedValuationMatrices k V 1) (h : y - z ∈ BoundedValuationMatrices k V g) (j : ℕ) : y ^ j - z ^ j ∈ BoundedValuationMatrices k V g := by
  induction j with
  | zero => simp
  | succ j ih =>
    have a := mul_mem_boundedValuationMatrices ih hy
    have b := mul_mem_boundedValuationMatrices (pow_mem_boundedValuationMatrices hz j) h
    simp only [one_pow, one_mul, mul_one] at a b
    convert add_mem a b using 1
    rw [pow_succ, pow_succ]; noncomm_ring

theorem valuation_det_sub_det_le {s : K} {y z} (hy : y ∈ BoundedValuationMatrices k V 1) (hz : z ∈ BoundedValuationMatrices k V 1) (hs : s ∈ V.1) (h : y - z ∈ BoundedValuationMatrices k V (V.1.valuation s)) :
    V.1.valuation (y.det - z.det) ≤ V.1.valuation s := by
  obtain ⟨y, rfl⟩ := exists_mapMatrix_eq_of_mem_boundedValuationMatrices hy
  obtain ⟨z, rfl⟩ := exists_mapMatrix_eq_of_mem_boundedValuationMatrices hz
  lift s to V.1 using hs
  have key : ∀ a b : V.1, Ideal.Quotient.mk (Ideal.span {s}) a = Ideal.Quotient.mk _ b ↔ V.1.valuation ((a : K) - b) ≤ V.1.valuation s := fun a b => by
    rw [Ideal.Quotient.eq, Ideal.mem_span_singleton', V.1.valuation_le_iff]
    exact exists_congr fun c => Subtype.ext_iff
  rw [← RingHom.map_det, ← RingHom.map_det]
  refine (key _ _).1 ?_
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext a b
  exact (key _ _).2 (h a b)

theorem minpoly_eq_charpoly_of_aeval_ne_zero {A : Matrix (Fin k) (Fin k) K} (h : ∀ p : K[X], p.natDegree < k → aeval A p = 0 → p = 0) : minpoly K A = A.charpoly := by
  have hm := minpoly.monic (Algebra.IsIntegral.isIntegral (R := K) A)
  refine (eq_of_monic_of_dvd_of_natDegree_le hm A.charpoly_monic (minpoly_dvd_charpoly A) ?_).symm
  rw [charpoly_natDegree_eq_dim, Fintype.card_fin]
  by_contra e
  exact hm.ne_zero (h _ (not_le.1 e) (minpoly.aeval K A))

theorem liftedWeights_two_holds : LiftedWeightSecondClaim := by
  intro ka K _ _ _ k m V t g₀ γ ht t0 hm hg hc
  have tp := valuation_unif_pos₃ ht
  have t1 := ht.1
  have l1 : lw k K ∈ BoundedValuationMatrices k V 1 := fun a b => by rw [lw, of_apply]; split_ifs <;> simp
  have l2 := add_mem (one_mem_boundedValuationMatrices (k := k) V) l1
  have l3 : t • (1 + lw k K) ∈ BoundedValuationMatrices k V (V.1.valuation t) := fun a b => by
    rw [Matrix.smul_apply, smul_eq_mul, map_mul]; exact mul_le_of_le_one_right' (l2 a b)
  have e0 : g₀.val - 1 - lw k K = t • (1 + lw k K) := by rw [hg, add_smul, one_smul]; abel
  have g1 : g₀.val ∈ BoundedValuationMatrices k V 1 := by rw [hg, add_smul, one_smul]; exact add_mem l2 (boundedValuationMatrices_mono t1.le l3)
  have g2 : γ.val - 1 - (g₀.val - 1) ∈ BoundedValuationMatrices k V (V.1.valuation t ^ m) := by
    have := mul_mem_boundedValuationMatrices g1 ((cong_iff_sub_one_mem_boundedValuationMatrices ht _ _).1 hc).2
    rwa [one_mul, zpow_natCast, mul_sub, ← Units.val_mul, mul_inv_cancel_left, mul_one, ← sub_sub_sub_cancel_right _ _ 1] at this
  obtain ⟨A, hA⟩ : ∃ A, A = γ.val - 1 := ⟨_, rfl⟩
  rw [← hA] at g2
  have a1 : A - lw k K ∈ BoundedValuationMatrices k V (V.1.valuation t) := by
    have := add_mem (boundedValuationMatrices_mono (pow_le_of_le_one tp.le t1.le (by omega)) g2) (e0 ▸ l3)
    convert this using 1; abel
  have a2 : A ∈ BoundedValuationMatrices k V 1 := by simpa using add_mem (boundedValuationMatrices_mono t1.le a1) l1
  have a3 := pow_sub_pow_mem_boundedValuationMatrices a2 l1 a1
  have ev : ∀ p : K[X], aeval A (p.comp (X + C 1)) = aeval γ.val p := fun p => by rw [aeval_comp]; simp [hA]
  have c1 : ∀ p : K[X], p.natDegree < k → aeval γ.val p = 0 → p = 0 := fun p hp h0 => by
    let z : Fin k := ⟨0, by omega⟩
    let M : Matrix (Fin k) (Fin k) K := of fun a j => (A ^ j.1) a z
    have hM : M - 1 ∈ BoundedValuationMatrices k V (V.1.valuation t) := fun a j => by
      have := a3 j a z
      rw [Matrix.sub_apply, lw_pow_apply] at this
      simpa [M, z, one_apply, Fin.ext_iff] using this
    obtain ⟨u, -, hu⟩ := exists_mem_Kx_eq_one_add_of_pow_valuation_lt_one (boundedValuationMatrices_mono t1.le hM) (m := 1) fun a b => by rw [pow_one]; exact (hM a b).trans_lt t1
    rw [← ev] at h0
    have hd : (p.comp (X + C 1)).natDegree < k := by rwa [← taylor_apply, natDegree_taylor]
    refine taylor_injective 1 ?_
    rw [map_zero, taylor_apply]
    generalize p.comp (X + C 1) = q at h0 hd
    have : u.val *ᵥ (fun j => q.coeff j.1) = 0 := by
      funext a
      have := congrFun (congrFun h0 a) z
      rw [aeval_eq_sum_range' hd, Finset.sum_range] at this
      simpa [hu, M, mulVec, dotProduct, Matrix.sum_apply, mul_comm] using this
    have := congrArg (u⁻¹.val *ᵥ ·) this
    simp only [mulVec_mulVec, Units.inv_mul, one_mulVec, mulVec_zero] at this
    ext j
    by_cases e : j < k
    · exact congrFun this ⟨j, e⟩
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨minpoly_eq_charpoly_of_aeval_ne_zero c1, fun Q ⟨S, hS⟩ => ?_⟩
  have hne := hS ▸ γ.val.charpoly_monic.ne_zero
  by_cases e : Q.eval 1 = 0
  · exfalso
    have d0 : A.det = 0 := by
      have := congrArg (Polynomial.eval 1) hS
      rw [eval_mul, eval_one_map, e, map_zero, zero_mul, eval_charpoly, map_one, ← neg_sub, det_neg, ← hA] at this
      simpa using this
    have d1 : (g₀.val - 1).det = t ^ k := by
      rw [det_of_isLowerTriangular _ fun a b (h : a < b) => by simp [hg, lw, h.ne, show (a : ℕ) ≠ b + 1 by omega]]
      simp [hg, lw]
    have := valuation_det_sub_det_le a2 (sub_mem g1 (one_mem_boundedValuationMatrices V)) (s := t ^ m) (pow_mem ((V.1.valuation_le_one_iff _).1 t1.le) _) (by rwa [map_pow])
    rw [d0, d1, zero_sub, Valuation.map_neg, map_pow, map_pow] at this
    exact this.not_gt (pow_lt_pow_right_of_lt_one₀ tp t1 hm)
  · obtain ⟨R, hR⟩ : ∃ R : ka[X], Q.comp (X + C 1) = C (Q.eval 1) * (1 + X * R) := by
      refine ⟨C (Q.eval 1)⁻¹ * (Q.comp (X + C 1)).divX, ?_⟩
      rw [mul_add, mul_left_comm, ← mul_assoc (C _), ← C_mul, mul_inv_cancel₀ e, C_1, one_mul, mul_one, add_comm]
      conv_lhs => rw [← X_mul_divX_add (Q.comp _)]
      simp [coeff_zero_eq_eval_zero, add_comm]
    obtain ⟨u, -, hu⟩ := exists_mem_Kx_eq_one_add_of_pow_valuation_lt_one (aeval_mem_boundedValuationMatrices_one a2 (X * R)) (m := k) fun a b => by
      have h1 := a3 k
      rw [show lw k K ^ k = 0 from Matrix.ext fun a b => by rw [lw_pow_apply, if_neg (by omega)]; rfl, sub_zero] at h1
      have := mul_mem_boundedValuationMatrices h1 (aeval_mem_boundedValuationMatrices_one a2 (R ^ k)) a b
      rw [← map_pow, mul_pow, map_mul, map_pow, aeval_X]
      exact this.trans_lt (by simpa using t1)
    have hq : IsUnit (aeval γ.val Q) := by
      have : aeval A (Q.comp (X + C 1)) = aeval γ.val Q := by rw [aeval_comp]; simp [hA]
      rw [← this, hR, map_mul, map_add, map_one, ← hu, aeval_C]
      exact ((IsUnit.mk0 _ e).map _).mul u.isUnit
    have h0 := γ.val.aeval_self_charpoly
    rw [hS, map_mul, aeval_map_algebraMap, hq.mul_right_eq_zero] at h0
    have hd := congrArg natDegree hS
    rw [natDegree_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne), charpoly_natDegree_eq_dim, Fintype.card_fin, natDegree_map] at hd
    by_contra e'
    exact right_ne_zero_of_mul hne (c1 S (by omega) h0)
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
