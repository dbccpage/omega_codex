import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.FirstOrderBlockStatements

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open Matrix

theorem eq_zero_of_commutator_proportional {R σ T W : Type} [CommRing R] [IsDomain R] [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T]
    (c : σ → R) (N : W → Matrix σ σ R) (hN : ∀ w, N w *ᵥ c = 0) (P : Matrix σ (Option T) R) (G : Matrix (Option T) σ R)
    (hc : ∀ l, P l none = c l) (hG : G * P = 1) (hP : P * G = 1)
    (cen : ∀ Y, (∀ w, Y * (G * N w * P).submatrix some some = (G * N w * P).submatrix some some * Y) → ∃ s, Y = scalar T s)
    (k0 k1 : σ) (h01 : k0 ≠ k1) (h0 : c k0 ≠ 0) (Z : Matrix σ σ R)
    (z1 : ∀ k l, (Z *ᵥ c) k * c l = (Z *ᵥ c) l * c k) (z2 : ∀ w k l m, (Z * N w - N w * Z) k m * c l = (Z * N w - N w * Z) l m * c k)
    (z3 : ∀ m, Z k0 m = 0) (z4 : Z k1 k1 = 0) : Z = 0 := by
  have col : ∀ (M : Matrix σ σ R) x, (G * M * P) x none = (G *ᵥ (M *ᵥ c)) x := fun M x => by
    rw [mulVec_mulVec, Matrix.mul_apply]; simp only [hc]; rfl
  have par : ∀ v : σ → R, (∀ k l, v k * c l = v l * c k) → ∀ i, (G *ᵥ v) (some i) = 0 := by
    intro v hv i
    have e : c k0 • v = v k0 • c := funext fun k => by simp [← hv k k0, mul_comm]
    have e2 := col 1 (some i)
    rw [Matrix.mul_one, hG, one_mulVec, one_apply_ne (by simp)] at e2
    have e3 := congrFun (congrArg (G *ᵥ ·) e) (some i)
    simp only [mulVec_smul, Pi.smul_apply, smul_eq_mul, ← e2, mul_zero] at e3
    exact (mul_eq_zero.1 e3).resolve_left h0
  have mm : ∀ M M' : Matrix σ σ R, (G * M * P) * (G * M' * P) = G * (M * M') * P := fun M M' => by
    simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc P G, hP, Matrix.one_mul]
  have y0 : ∀ i, (G * Z * P) (some i) none = 0 := fun i => by rw [col, par _ z1]
  obtain ⟨t, ht⟩ := cen ((G * Z * P).submatrix some some) fun w => by
    ext i j
    have e : (G * (Z * N w - N w * Z) * P) (some i) (some j) = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun m _ => mul_eq_zero_of_left (par (fun k => (Z * N w - N w * Z) k m) (fun k l => z2 w k l m) i) _
    rw [Matrix.mul_sub, Matrix.sub_mul, ← mm, ← mm, Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply (M := G * N w * P), Fintype.sum_option, Fintype.sum_option, y0, col, hN, mulVec_zero] at e
    simpa [sub_eq_zero, Matrix.mul_apply (M := submatrix _ some some)] using e
  have y1 : ∀ i x, (G * Z * P - t • 1 : Matrix _ _ R) (some i) x = 0 := by
    rintro i (_ | j)
    · simp [y0]
    · have := congrFun (congrFun ht i) j
      simp only [submatrix_apply, scalar_apply, diagonal_apply] at this
      simp [this, Matrix.one_apply]
  have e : Z - t • 1 = P * ((G * Z * P - t • 1) * G) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc, hP, Matrix.mul_one, ← Matrix.mul_assoc, hP, Matrix.one_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, hP]
  obtain ⟨r, hr⟩ : ∃ r : σ → R, ∀ k m, Z k m - t * (1 : Matrix σ σ R) k m = c k * r m := by
    refine ⟨((G * Z * P - t • 1) * G : Matrix _ _ R) none, fun k m => ?_⟩
    have := congrFun (congrFun e k) m
    rw [Matrix.mul_apply, Fintype.sum_option, hc, Finset.sum_eq_zero, add_zero] at this
    · exact this
    · intro i _
      rw [Matrix.mul_apply]; simp only [y1, zero_mul, Finset.sum_const_zero, mul_zero]
  have r1 : r k1 = 0 := by
    have := hr k0 k1
    rw [z3, one_apply_ne h01, mul_zero, sub_zero] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h0
  have t0 : t = 0 := by simpa [z4, r1] using hr k1 k1
  ext k m
  have := hr k0 m
  rw [z3, t0, zero_mul, sub_zero] at this
  simpa [t0, (mul_eq_zero.1 this.symm).resolve_left h0] using hr k m

theorem exists_powerSeries_matrix_inverse {U K σ T : Type} [CommRing U] [IsDomain U] [Field K] [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T]
    (ι : U →+* K) (hι : Function.Injective ι) (P0 : Matrix σ T U) (hi : ∀ x, P0 *ᵥ x = 0 → x = 0) (hk : Fintype.card σ ≤ Fintype.card T)
    (P : Matrix σ T (PowerSeries K)) (hP : ∀ l x, (P l x).coeff 0 = ι (P0 l x)) : ∃ G : Matrix T σ (PowerSeries K), G * P = 1 ∧ P * G = 1 := by
  have h1 : Fintype.card T ≤ Fintype.card σ := by
    have := LinearMap.finrank_le_finrank_of_injective (f := P0.mulVecLin) ((injective_iff_map_eq_zero _).2 hi)
    simpa using this
  let e : σ ≃ T := Fintype.equivOfCardEq (le_antisymm hk h1)
  have hd : (P0.submatrix e.symm id).det ≠ 0 := by
    intro h0
    obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 h0
    refine hv (hi v (funext fun l => ?_))
    simpa [mulVec, dotProduct] using congrFun h (e l)
  have hu : IsUnit (P.submatrix e.symm id).det := by
    rw [PowerSeries.isUnit_iff_constantCoeff, RingHom.map_det]
    have : (PowerSeries.constantCoeff (R := K)).mapMatrix (P.submatrix e.symm id) = ι.mapMatrix (P0.submatrix e.symm id) := by
      ext x y; simp [← hP]
    rw [this, ← RingHom.map_det]
    exact ((map_ne_zero_iff ι hι).2 hd).isUnit
  have hPe : P = (P.submatrix e.symm id).submatrix e id := by ext1 x y; simp
  generalize P.submatrix e.symm id = Q at hu hPe
  refine ⟨Q⁻¹.submatrix id e, ?_, ?_⟩
  · rw [hPe, submatrix_mul_equiv, nonsing_inv_mul _ hu, submatrix_id_id]
  · rw [hPe, ← submatrix_mul _ _ _ _ _ Function.bijective_id, mul_nonsing_inv _ hu, submatrix_one_equiv]

theorem coeff_one_mul_powerSeries {K : Type} [CommRing K] (f g : PowerSeries K) : (f * g).coeff 1 = f.coeff 1 * g.coeff 0 + f.coeff 0 * g.coeff 1 := by
  simp [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_succ, add_comm]

theorem coeff_conj_matrix_column {K σ T : Type} [CommRing K] [Fintype σ] [DecidableEq σ] [Fintype T] [DecidableEq T]
    (P : Matrix σ T (PowerSeries K)) (G : Matrix T σ (PowerSeries K)) (hG : G * P = 1) (hP : P * G = 1) (N : Matrix σ σ (PowerSeries K)) (y : T) (q0 q1 : T → K)
    (h0 : ∀ l, ∑ m, (N l m).coeff 0 * (P m y).coeff 0 = ∑ x, (P l x).coeff 0 * q0 x)
    (h1 : ∀ l, ∑ m, ((N l m).coeff 1 * (P m y).coeff 0 + (N l m).coeff 0 * (P m y).coeff 1) = ∑ x, (P l x).coeff 1 * q0 x + ∑ x, (P l x).coeff 0 * q1 x) (x : T) :
    ((G * N * P) x y).coeff 0 = q0 x ∧ ((G * N * P) x y).coeff 1 = q1 x := by
  have inj : ∀ v w : T → K, (∀ l, ∑ x, (P l x).coeff 0 * v x = ∑ x, (P l x).coeff 0 * w x) → v = w := by
    intro v w h
    have e : P.map (PowerSeries.constantCoeff (R := K)) *ᵥ v = P.map (PowerSeries.constantCoeff (R := K)) *ᵥ w :=
      funext fun l => by simpa [mulVec, dotProduct] using h l
    have := congrArg (G.map (PowerSeries.constantCoeff (R := K)) *ᵥ ·) e
    simpa only [mulVec_mulVec, ← Matrix.map_mul, hG, Matrix.map_one _ (map_zero _) (map_one _), one_mulVec] using this
  have e : P * (G * N * P) = N * P := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hP, Matrix.one_mul]
  generalize G * N * P = M at e
  have e' : ∀ l, ∑ x, P l x * M x y = ∑ m, N l m * P m y := fun l => congrFun (congrFun e l) y
  have a0 : (fun x => (M x y).coeff 0) = q0 := inj _ _ fun l => by
    rw [← h0]; simpa using congrArg (PowerSeries.coeff 0) (e' l)
  have a1 : (fun x => (M x y).coeff 1) = q1 := inj _ _ fun l => by
    have := congrArg (PowerSeries.coeff 1) (e' l)
    simp only [map_sum, coeff_one_mul_powerSeries] at this
    rw [h1, Finset.sum_add_distrib, ← a0] at this
    exact add_left_cancel this
  exact ⟨congrFun a0 x, congrFun a1 x⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K
