import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.WeightOnePart

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} {L : Type} [NontriviallyNormedField L] [CharZero L]

theorem eigQ_sum_kC_smul {K : Type} [NontriviallyNormedField K] [CharZero K] {T : Matrix (Fin R) (Fin R) (IteratedPowerSeries K)}
    {c : Fin R → IteratedPowerSeries K} {x : K} {e : Fin m → Fin R → IteratedPowerSeries K} (he : ∀ k, IsPlaneEigenvectorModulo T c x (e k)) (la : Fin m → K) :
    IsPlaneEigenvectorModulo T c x (∑ k, (kC (la k) : IteratedPowerSeries K) • e k) := by
  have h1 : ThP T (∑ k, (kC (la k) : IteratedPowerSeries K) • e k) - (1 + kC x * PowerSeries.X : IteratedPowerSeries K) • ∑ k, (kC (la k) : IteratedPowerSeries K) • e k =
      ∑ k, (kC (la k) : IteratedPowerSeries K) • (ThP T (e k) - (1 + kC x * PowerSeries.X : IteratedPowerSeries K) • e k) := by
    funext r
    have h2 : PlaneEulerOperator (∑ k, kC (la k) * e k r) = ∑ k, kC (la k) * PlaneEulerOperator (e k r) := co_ext fun i j => by
      simp only [planeCoeff_planeEulerOperator, planeCoeff_finset_sum, doubleCoeff_const_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    simp only [ThP, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, h2, Matrix.mulVec_sum,
      Matrix.mulVec_smul, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [IsPlaneEigenvectorModulo, h1, wedge_sum_right]
  exact Finset.sum_eq_zero fun k _ => by rw [wedge_smul_right, show wg c _ = 0 from he k, smul_zero]

theorem co_wedge_sum_kC_smul {K : Type} [NontriviallyNormedField K] [CharZero K] (c : Fin R → IteratedPowerSeries K) (e : Fin m → Fin R → IteratedPowerSeries K)
    (la : Fin m → K) (q : Fin (R * R)) (i j : ℕ) :
    co (wg c (∑ k, (kC (la k) : IteratedPowerSeries K) • e k) q) i j = ∑ k, la k * co (wg c (e k) q) i j := by
  simp only [wedge_sum_right, wedge_smul_right, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, planeCoeff_finset_sum, doubleCoeff_const_mul]

theorem co_wedge_zero_one_eq_zero (D : ConstantClassModuloVectorData p h R) {v : Fin R → IteratedPowerSeries D.K} (hv : IsPlaneEigenvectorModulo D.T D.cu D.x v)
    (h1 : ∀ q, co (wg D.cu v q) 1 0 = 0) (q : Fin (R * R)) : co (wg D.cu v q) 0 1 = 0 := by
  obtain ⟨c0, -, -⟩ := co_cu_first_order_eq_sum D
  obtain ⟨a0, e1, -⟩ := co_cu_first_order_eigenvectors D
  obtain ⟨c, hc⟩ := exists_eq_smul_of_mul_comm_entries (x := fun r => co (v r) 0 0) a0
    (wedge_eq_zero_iff.1 (funext fun q => (co_wedge_first_order c0 v q).2.1.symm.trans (h1 q)))
  have h2 := (wedge_first_order_co_origin_eq_zero c0 hv).2
  rw [show D.T.map (fun f => co f 0 0) *ᵥ (fun r => co (v r) 0 0) = 0 by
    rw [hc, Matrix.mulVec_smul]; exact (congrArg _ e1).trans (smul_zero _), zero_sub, wedge_neg_right, neg_eq_zero] at h2
  rw [(co_wedge_first_order c0 v q).2.2, h2]
  rfl

theorem map_mul_sub_one_mulVec_eigenvector {K : Type} [Field K] {N : ℕ} (φ : K →+* L) {T : Matrix (Fin N) (Fin N) K} {x : Fin N → K} {c : K}
    (hx : T *ᵥ x = c • x) :
    (T.map φ * (T.map φ - 1)) *ᵥ (fun q => φ (x q)) = (φ c * (φ c - 1)) • fun q => φ (x q) := by
  have h1 : T.map φ *ᵥ (fun q => φ (x q)) = φ c • fun q => φ (x q) := funext fun q =>
    (φ.map_mulVec T x q).symm.trans (by rw [hx]; simp)
  rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, h1, Matrix.mulVec_sub, Matrix.mulVec_smul, h1]
  module

theorem norm_second_coefficient_le [IsUltrametricDist L] (D : ConstantClassModuloVectorData p h R) {φ : D.K →+* L} (hφ : ∀ a, ‖φ a‖ = ‖a‖)
    (t : L) : ∃ C1 : ℝ, 0 ≤ C1 ∧ ∀ (n : ℕ) (Ξ : Finset (Fin h → ℤ_[p])) (e : Fin m → Fin R → IteratedPowerSeries D.K)
      (f : Fin m → Fin (R * R) → (Fin h → ℤ_[p]) → IteratedPowerSeries D.K) (G : Fin m → PowerSeries L) (b : ℝ) (la : Fin m → D.K),
      0 ≤ b → (∀ k, IsPlaneEigenvectorModulo D.T D.cu D.x (e k)) → (∀ k q, D.IsLevelDecomposition₂ n D.F (wg D.cu (e k) q) Ξ (f k q)) →
      (∀ q, ∀ ξ ∈ Ξ, ∀ i, ‖PowerSeries.coeff i (∑ k, G k * restrictToLine₂ φ t (f k q ξ))‖ * D.r n ^ i ≤ b) →
      (∀ k, PowerSeries.constantCoeff (G k) = φ (la k)) → (∀ q, ∀ ξ ∈ Ξ, ∑ k, la k * co (f k q ξ) 0 0 = 0) →
      (∀ q, ∑ k, la k * co (wg D.cu (e k) q) 1 0 = 0) →
      ∀ q, ‖∑ k, la k * co (wg D.cu (e k) q) 2 0‖ ≤ C1 / D.r n * b := by
  classical
  obtain ⟨M, hM, hθ⟩ := exists_bound_norm_beta_add_mul_gamma D.toPB hφ t
  obtain ⟨c0, -, -⟩ := co_cu_first_order_eq_sum D
  have hκ : 0 < ‖D.cr‖ := norm_pos_iff.2 D.planeConstantNeZero
  set T := tensorSumShift (operatorMatrixAtOrigin D) 1 with hT
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = T.map φ * (T.map φ - 1) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ := (Set.finite_range fun x : Fin (R * R) × Fin (R * R) => ‖(2 : L)⁻¹ * Q x.1 x.2‖).bddAbove
  refine ⟨|N| * (‖D.cr‖⁻¹ + M), by positivity, fun n Ξ e f G b la hb he hf hu hG hv h1 q => ?_⟩
  have hr := D.r_pos n
  have hw0 : ∀ k q, co (wg D.cu (e k) q) 0 0 = 0 := fun k q => (co_wedge_first_order c0 _ q).1
  have hE := eigQ_sum_kC_smul he la
  have j10 : ∀ q, co (wg D.cu (∑ k, (kC (la k) : IteratedPowerSeries D.K) • e k) q) 1 0 = 0 := fun q => by rw [co_wedge_sum_kC_smul, h1]
  have hl : ∀ i j, i + j = 2 → Q *ᵥ (fun q => φ (∑ k, la k * co (wg D.cu (e k) q) i j)) =
      (φ (1 - i) * (φ (1 - i) - 1)) • fun q => φ (∑ k, la k * co (wg D.cu (e k) q) i j) := fun i j hij => by
    have h2 := wedgeOperator_mulVec_leading_co_wedge D hE (i := i) (j := j) fun q i' _ j' _ hh => by
      rcases (by omega : i' = 0 ∧ j' = 0 ∨ i' = 1 ∧ j' = 0 ∨ i' = 0 ∧ j' = 1) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact (co_wedge_first_order c0 _ q).1
      · exact j10 q
      · exact co_wedge_zero_one_eq_zero D hE j10 q
    simp only [co_wedge_sum_kC_smul] at h2
    rw [hQ]
    exact map_mul_sub_one_mulVec_eigenvector φ h2
  have hk : ∀ k i j, i + j = 1 → Q *ᵥ (fun q => φ (co (wg D.cu (e k) q) i j)) =
      (φ (1 - i) * (φ (1 - i) - 1)) • fun q => φ (co (wg D.cu (e k) q) i j) := fun k i j hij => by
    rw [hQ]
    exact map_mul_sub_one_mulVec_eigenvector φ (wedgeOperator_mulVec_leading_co_wedge D (he k) fun q i' _ j' _ hh => by
      rw [show i' = 0 by omega, show j' = 0 by omega, hw0])
  let z : Fin (R * R) → L := fun q => PowerSeries.coeff 2 (∑ k, G k * restrictToLine₂ φ t (wg D.cu (e k) q))
  have hz : z = (fun q => φ (∑ k, la k * co (wg D.cu (e k) q) 2 0)) +
      t • (fun q => φ (∑ k, la k * co (wg D.cu (e k) q) 1 1)) +
      t ^ 2 • (fun q => φ (∑ k, la k * co (wg D.cu (e k) q) 0 2)) +
      ∑ k, PowerSeries.coeff 1 (G k) • ((fun q => φ (co (wg D.cu (e k) q) 1 0)) +
        t • fun q => φ (co (wg D.cu (e k) q) 0 1)) := by
    funext q
    simp only [z, map_sum, map_mul, powerSeries_coeff_two_mul, coeff_zero_restrictToLine, coeff_two_restrictToLine, coeff_one_restrictToLine, hw0, map_zero, mul_zero, add_zero,
      PowerSeries.coeff_zero_eq_constantCoeff_apply (G _), hG, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hQz : Q *ᵥ z = (2 : L) • fun q => φ (∑ k, la k * co (wg D.cu (e k) q) 2 0) := by
    rw [hz]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum, hl 2 0 rfl, hl 1 1 rfl, hl 0 2 rfl,
      hk _ 1 0 rfl, hk _ 0 1 rfl, map_sub, map_one, map_natCast]
    norm_num
  have hzb : ∀ q, ‖z q‖ ≤ (‖D.cr‖⁻¹ + M) / D.r n * b := fun q => by
    simp only [z]
    rw [(coeff_expansion_sum_restrictToLine D.toPB φ t (fun k => hf k q) G).2 fun ξ hξ => by
      simp only [coeff_zero_sum_mul_restrictToLine, hG, ← map_mul]
      rw [← map_sum, hv q ξ hξ, map_zero]]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ξ hξ => ?_
    have h2 := hu q ξ hξ 2
    have h3 := hu q ξ hξ 1
    rw [pow_one, ← le_div_iff₀ hr] at h3
    rw [← le_div_iff₀ (by positivity)] at h2
    have h4 : ‖D.cr‖ ≤ D.r n := le_mul_of_one_le_left hκ.le (one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt.le))
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, add_div, add_mul]
    refine add_le_add (h2.trans ?_) ((mul_le_mul (hθ ξ) h3 (norm_nonneg _) hM).trans (le_of_eq (by ring)))
    calc b / D.r n ^ 2 = (D.r n)⁻¹ / D.r n * b := by field_simp
      _ ≤ _ := by gcongr
  have h5 : φ (∑ k, la k * co (wg D.cu (e k) q) 2 0) = ∑ l, (2 : L)⁻¹ * Q q l * z l := by
    have := congrFun hQz q
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [this, inv_mul_cancel_left₀ two_ne_zero]
  rw [← hφ, h5]
  refine (norm_sum_mul_le_mul _ _ _ (abs_nonneg N) (by positivity) (fun l _ => (hN ⟨(q, l), rfl⟩).trans (le_abs_self N))
    fun l _ => hzb l).trans (le_of_eq (by ring))

end
end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
