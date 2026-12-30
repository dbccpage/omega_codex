import Gln.AnabelianGeometry.ProPGrothendieckConjecture.InfiniteGeometricImage.LogarithmWeights.WeightParts

noncomputable section
namespace ProPGrothendieck.SO.A.U
open ProPGrothendieck.SO.P Matrix
variable {A : Type} [CommRing A] (β : A)
def derivationAddHom : PolynomialPowerSeries A →+ PolynomialPowerSeries A where
  toFun := WeightedDerivative β
  map_zero' := PowerSeries.ext fun j => by simp [WeightedDerivative]
  map_add' f g := PowerSeries.ext fun j => by simp only [WeightedDerivative, PowerSeries.coeff_mk, map_add, smul_add]; abel
theorem weight_derivation_one : WeightedDerivative β (1 : PolynomialPowerSeries A) = 0 := by simpa using weightedDerivative_mul β (1 : PolynomialPowerSeries A) 1
theorem weight_derivation_prod {I : Type} [DecidableEq I] (s : Finset I) (f : I → PolynomialPowerSeries A) : WeightedDerivative β (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ i' ∈ s.erase i, f i') * WeightedDerivative β (f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using weight_derivation_one β
  | insert a s ha IH =>
    rw [Finset.prod_insert ha, weightedDerivative_mul, IH, Finset.sum_insert ha, Finset.erase_insert ha, Finset.mul_sum, mul_comm]
    refine congrArg _ (Finset.sum_congr rfl fun i hi => ?_)
    rw [Finset.erase_insert_of_ne (fun e : a = i => ha (e.symm ▸ hi)), Finset.prod_insert (fun q => ha (Finset.mem_of_mem_erase q)), mul_assoc]
theorem jacobi_derivation_det {m : ℕ} (M : Matrix (Fin m) (Fin m) (PolynomialPowerSeries A)) : WeightedDerivative β M.det = (M.adjugate * M.map (WeightedDerivative β)).trace := by
  have h (i : Fin m) : (M.updateCol i fun a => WeightedDerivative β (M a i)).det = ∑ a, M.adjugate i a * WeightedDerivative β (M a i) := by
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    rfl
  simp only [trace, diag_apply, mul_apply, map_apply, ← h]
  simp only [det_apply, Units.smul_def]
  rw [show WeightedDerivative β _ = _ from map_sum (derivationAddHom β) _ _, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [show derivationAddHom β _ = _ from map_zsmul (derivationAddHom β) _ _, show derivationAddHom β _ = _ from weight_derivation_prod β _ _, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), updateCol_self]
  exact congrArg (· * _) (Finset.prod_congr rfl fun i' hi => (updateCol_ne (Finset.ne_of_mem_erase hi)).symm)
theorem smul_eq_C_C_mul (x : A) (f : PolynomialPowerSeries A) : x • f = PowerSeries.C (Polynomial.C x) * f := PowerSeries.ext fun j => by
  rw [PowerSeries.coeff_C_mul, ← Polynomial.smul_eq_C_mul]
  rfl
theorem minor_derivation_equation {r m : ℕ} (μ : Fin r → A) (ν : Fin m → A) (n' : Matrix (Fin r) (Fin r) (PolynomialPowerSeries A)) (n : Matrix (Fin m) (Fin m) (PolynomialPowerSeries A)) (u : Matrix (Fin r) (Fin m) (PolynomialPowerSeries A))
    (e : ∀ a b, PowerSeries.X * (WeightedDerivative β (u a b) + (μ a - ν b) • u a b) = (n' * u - u * n) a b) (I : Fin m → Fin r) :
    PowerSeries.X * (WeightedDerivative β (u.submatrix I id).det + (∑ a, μ (I a) - ∑ b, ν b) • (u.submatrix I id).det) =
      ∑ a, ∑ c, n' (I a) c * (u.submatrix (Function.update I a c) id).det - n.trace * (u.submatrix I id).det := by
  set M := u.submatrix I id with hM
  let cc : A →+* PolynomialPowerSeries A := PowerSeries.C.comp Polynomial.C
  have E : (PowerSeries.X : PolynomialPowerSeries A) • M.map (WeightedDerivative β) = (n' * u).submatrix I id - M * n - (PowerSeries.X : PolynomialPowerSeries A) • (diagonal (fun a => cc (μ (I a))) * M - M * diagonal fun b => cc (ν b)) := Matrix.ext fun a b => by
    have := e (I a) b
    rw [smul_eq_C_C_mul, Matrix.sub_apply, show (u * n) (I a) b = (M * n) a b from rfl] at this
    simp only [map_apply, Matrix.sub_apply, Matrix.smul_apply, diagonal_mul, mul_diagonal, submatrix_apply, id, smul_eq_mul]
    rw [show M a b = u (I a) b from rfl]
    simp only [cc, RingHom.comp_apply]
    rw [map_sub, map_sub] at this
    linear_combination this
  have t2 : (M.adjugate * (M * n)).trace = M.det * n.trace := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_eq_mul]
  have t3 (d : Fin m → PolynomialPowerSeries A) : (M.adjugate * (diagonal d * M)).trace = M.det * ∑ a, d a := by
    rw [trace_mul_comm, Matrix.mul_assoc, mul_adjugate, Matrix.mul_smul, Matrix.mul_one, trace_smul, trace_diagonal, smul_eq_mul]
  have t4 (d : Fin m → PolynomialPowerSeries A) : (M.adjugate * (M * diagonal d)).trace = M.det * ∑ a, d a := by
    rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul, trace_smul, trace_diagonal, smul_eq_mul]
  have hC (a : Fin m) (c : Fin r) : (u.submatrix (Function.update I a c) id).det = ∑ b, M.adjugate b a * u c b := by
    have : u.submatrix (Function.update I a c) id = M.updateRow a (u c) := Matrix.ext fun a' b => by
      simp only [submatrix_apply, id, updateRow_apply, Function.update_apply, hM]
      split_ifs <;> rfl
    rw [this, ← cramer_transpose_apply, cramer_eq_adjugate_mulVec, ← adjugate_transpose]
    rfl
  have t1 : (M.adjugate * (n' * u).submatrix I id).trace = ∑ a, ∑ c, n' (I a) c * (u.submatrix (Function.update I a c) id).det := by
    simp only [trace, diag_apply, mul_apply, submatrix_apply, id, hC, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by ring
  have J : PowerSeries.X * WeightedDerivative β M.det = (M.adjugate * ((PowerSeries.X : PolynomialPowerSeries A) • M.map (WeightedDerivative β))).trace := by rw [Matrix.mul_smul, trace_smul, smul_eq_mul, jacobi_derivation_det]
  rw [E, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_sub, trace_sub, trace_sub, trace_smul, trace_sub, t1, t2, t3, t4, smul_eq_mul] at J
  rw [mul_add, J, smul_eq_C_C_mul, map_sub, map_sub, map_sum, map_sum, map_sum, map_sum]
  simp only [cc, RingHom.comp_apply]
  ring
theorem exists_minor_ne_zero_of_injective {R : Type} [CommRing R] [IsDomain R] {r m : ℕ} (u : Matrix (Fin r) (Fin m) R) (h : Function.Injective u.mulVec) : ∃ I : Fin m → Fin r, (u.submatrix I id).det ≠ 0 := by
  let K := FractionRing R
  let φ := algebraMap R K
  have inj : Function.Injective (u.map φ).mulVecLin := (injective_iff_map_eq_zero _).2 fun x e => by
    obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
    choose y hy using hb
    have z : u *ᵥ y = 0 := funext fun a => IsFractionRing.injective R K (by
      have := congrFun e a
      simp only [mulVecLin_apply, mulVec, dotProduct, map_apply, Pi.zero_apply] at this ⊢
      rw [map_sum, map_zero, ← smul_zero b.1, ← this, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, hy, mul_smul_comm])
    have y0 : y = 0 := h (z.trans (mulVec_zero u).symm)
    funext i
    have := hy i
    rw [y0, Pi.zero_apply, map_zero, Algebra.smul_def] at this
    exact (mul_eq_zero.1 this.symm).resolve_left fun q => nonZeroDivisors.coe_ne_zero b (IsFractionRing.injective R K (q.trans (map_zero _).symm))
  have rk : (u.map φ).rank = m := by rw [Matrix.rank, LinearMap.finrank_range_of_inj inj]; simp
  have ex := Submodule.exists_fun_fin_finrank_span_eq K (Set.range (u.map φ).row)
  rw [← rank_eq_finrank_span_row, rk] at ex
  obtain ⟨f, fm, -, li⟩ := ex
  choose I hI using fm
  refine ⟨I, fun d0 => ?_⟩
  have un : IsUnit ((u.map φ).submatrix I id) := linearIndependent_rows_iff_isUnit.1 (by
    rw [show ((u.map φ).submatrix I id).row = f from funext fun i => hI i]
    exact li)
  have dt := (Matrix.isUnit_iff_isUnit_det _).1 un
  rw [show (u.map φ).submatrix I id = φ.mapMatrix (u.submatrix I id) from rfl, ← RingHom.map_det, d0, map_zero] at dt
  exact not_isUnit_zero dt
end ProPGrothendieck.SO.A.U
