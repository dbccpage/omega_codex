import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.HeatEquation
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ThetaSeries.WronskiansAndJets
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.ComplexFibre.Jets

open Complex Matrix Filter Topology
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing.D
open AH J
variable {K₀ : IntermediateField ℚ ℂ} {n g : ℕ} {Φ : Raw K₀ n g} {ν : Fin n} {y : Fin n → ℂ}

def ct (α M : Mat ℂ g) : ℂ := ∑ k, ∑ m, α k m * M k m

theorem matrixContraction_eq_trace (α M : Mat ℂ g) : ct α M = trace (α * Mᵀ) := by simp [ct, trace, mul_apply]
theorem matrixContraction_conj (α B H : Mat ℂ g) : ct α (Bᵀ * H * B) = ct (B * α * Bᵀ) H := by
  rw [matrixContraction_eq_trace, matrixContraction_eq_trace, transpose_mul, transpose_mul, transpose_transpose, Matrix.mul_assoc B, Matrix.mul_assoc B,
    trace_mul_comm B]
  simp only [Matrix.mul_assoc]
theorem matrixContraction_smul_add_right (α S H : Mat ℂ g) (a c : ℂ) : ct α (c • (a • S + H)) = c * (a * ct α S + ct α H) := by
  simp only [matrixContraction_eq_trace, transpose_smul, transpose_add, Matrix.mul_smul, Matrix.mul_add, trace_smul, trace_add, smul_eq_mul]
theorem matrixContraction_smul_left (α H : Mat ℂ g) (a : ℂ) : ct (a • α) H = a * ct α H := by
  simp only [matrixContraction_eq_trace, Matrix.smul_mul, trace_smul, smul_eq_mul]
theorem const_mul_of_analyticEverywhere {f : Fn g} (hf : AnalyticEverywhere f) (c : ℂ) : HessianAtOrigin (fun z => c * f z) = c • HessianAtOrigin f := by
  ext k l
  simpa using hs_sum (κ := Unit) (G := fun _ => f) (fun _ => hf) (fun _ => c) k l

theorem heat_equation_change_of_frame {M : ℂ → Mat ℂ g} {α B Q : Mat ℂ g} (h : Sieg (M 0)) (hα : α.IsSymm) (hQ : Q.IsSymm) (y x) (c : ℂ)
    (hM : ∀ i j, HasDerivAt (fun t => M t i j) (((4 * Real.pi * I : ℂ) • (B * α * Bᵀ)) i j) 0) :
    ∃ d, HasDerivAt (fun t => ThetaSeriesComplexCharacteristic (M t) y x 0) d 0 ∧
      ct α (HessianAtOrigin fun z => c * rf B ((1 / 2 : ℂ) • Q) (ThetaSeriesComplexCharacteristic (M 0) y x) z) = c * (d + ct α Q * ThetaSeriesComplexCharacteristic (M 0) y x 0) := by
  have s : (B * α * Bᵀ).IsSymm := by
    rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hα.eq, Matrix.mul_assoc]
  have a : AnalyticEverywhere (ThetaSeriesComplexCharacteristic (M 0) y x) := analytic_expShift (analytic_holomorphicTheta h y)
  refine ⟨(4 * Real.pi * I)⁻¹ * ct ((4 * Real.pi * I : ℂ) • (B * α * Bᵀ)) (HessianAtOrigin (ThetaSeriesComplexCharacteristic (M 0) y x)),
    thetaFunction_heat_equation_curve h (s.smul _) y x hM, ?_⟩
  rw [const_mul_of_analyticEverywhere (analyticEverywhere_reframe a _ _), hessian_reframe a B (hQ.smul _), smul_smul, matrixContraction_smul_add_right, matrixContraction_conj, matrixContraction_smul_left, inv_mul_cancel_left₀ c4]
  ring

theorem psi_shape {Z A Q : Mat ℂ g} {c : ℂ} {b i} (hA : A.det ≠ 0) (hQ : Q.IsSymm) (hP : Φ.P y = A * NormalizedPeriodMatrix Z)
    (hη : Φ.η y = Q * Φ.P y + A⁻¹ᵀ * bot (O₀ Z)) (hθ : ∀ z, Φ.θ i y z = c * exp ((z ⬝ᵥ Q *ᵥ z) / 2) * hth Z b (A⁻¹ *ᵥ z)) (x) :
    Φ.Ψ i x y = fun z => c * rf A⁻¹ ((1 / 2 : ℂ) • Q) (ThetaSeriesComplexCharacteristic Z b x) z := by
  funext z
  have e1 : A⁻¹ *ᵥ Φ.P y *ᵥ x = NormalizedPeriodMatrix Z *ᵥ x := by
    rw [mulVec_mulVec, hP, nonsing_inv_mul_cancel_left _ _ hA.isUnit]
  have e2 : ∀ u w, Q *ᵥ u ⬝ᵥ w = u ⬝ᵥ Q *ᵥ w := fun u w => by
    rw [dotProduct_mulVec, ← mulVec_transpose, hQ.eq]
  have e3 : ∀ w, Φ.η y *ᵥ x ⬝ᵥ w = Φ.P y *ᵥ x ⬝ᵥ Q *ᵥ w - 2 * Real.pi * I * (fs x ⬝ᵥ A⁻¹ *ᵥ w) := fun w => by
    rw [hη, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, add_dotProduct, e2, mulVec_transpose, ← dotProduct_mulVec,
      bot_block_standard_frame_mulVec, smul_dotProduct, smul_eq_mul]
    ring
  have e4 : z ⬝ᵥ Q *ᵥ Φ.P y *ᵥ x = Φ.P y *ᵥ x ⬝ᵥ Q *ᵥ z := by rw [dotProduct_comm, e2]
  have k : ∀ p q r s H : ℂ, p + q = r + s → exp p * (c * exp q * H) = c * (exp r * (exp s * H)) := fun p q r s H e => by
    have : exp p * exp q = exp r * exp s := by rw [← exp_add, e, exp_add]
    linear_combination c * H * this
  rw [Raw.Ψ, hθ, e3, rf, ThetaSeriesComplexCharacteristic, sh, mulVec_add A⁻¹ (Φ.P y *ᵥ x), e1]
  apply k
  simp only [mulVec_add, mulVec_smul, smul_mulVec, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, e1, e4,
    smul_eq_mul]
  ring

variable (Φ) in
def FirstFrameMatrix (y : Fin n → ℂ) : Mx g ℂ := (2 * Real.pi * I : ℂ) • Φ.per y
variable (Φ ν) in
def FrameConnectionMatrix (y : Fin n → ℂ) : Mx g ℂ := (of fun i j => ChartDeriv Φ ν (fun τ => Φ.per τ i j) y) * (Φ.per y)⁻¹
abbrev ca (g : ℕ) : Fin g → Fin (g + g) := Fin.castAdd g
abbrev na (g : ℕ) : Fin g → Fin (g + g) := Fin.natAdd g

theorem periodMatrix_mulVec_eq₂ (τ x) : Φ.P τ *ᵥ x = fun k => (FirstFrameMatrix Φ τ *ᵥ x) (ca g k) := by rw [← Z.top_per]; rfl
theorem quasiPeriodMatrix_mulVec_eq (τ x) : Φ.η τ *ᵥ x = fun k => (FirstFrameMatrix Φ τ *ᵥ x) (na g k) := by rw [← Z.bot_per]; rfl
theorem app_row (C : Mx g ℂ) (r : Fin g → Fin (g + g)) (z w : Fin g → ℂ) (k) :
    (C *ᵥ Fin.append z w) (r k) = (C.submatrix r (ca g) *ᵥ z + C.submatrix r (na g) *ᵥ w) k := by
  simp only [mulVec, dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right, Pi.add_apply, submatrix_apply]

section
variable (h : Pre Φ) (hy : y ∈ Φ.T)
include h hy
theorem per_det : (Φ.per y).det ≠ 0 := fun e => by
  have := ((isUnit_iff_isUnit_det _).1 (h.dom.2.2 y hy).2.isUnit).ne_zero
  rw [det_smul, e, mul_zero] at this
  exact this rfl
theorem Cm_mul : FrameConnectionMatrix Φ ν y * Φ.per y = of fun i j => ChartDeriv Φ ν (fun τ => Φ.per τ i j) y :=
  nonsing_inv_mul_cancel_right _ _ (per_det h hy).isUnit
theorem hasDerivAt_period_in_frame (x a) : HasDerivAt (fun t => (FirstFrameMatrix Φ (cv Φ ν y t) *ᵥ x) a) ((FrameConnectionMatrix Φ ν y *ᵥ FirstFrameMatrix Φ y *ᵥ x) a) 0 := by
  rw [mulVec_mulVec, show FrameConnectionMatrix Φ ν y * FirstFrameMatrix Φ y = _ from Matrix.mul_smul _ _ _, Cm_mul h hy]
  simp only [FirstFrameMatrix, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul, of_apply]
  exact HasDerivAt.fun_sum fun j _ => ((hasDerivAt_chartDeriv h hy (h.an.2.1 a j y hy).differentiableAt).const_mul _).mul_const _
theorem analyticAt_period_in_frame (x a) : AnalyticAt ℂ (fun τ => (FirstFrameMatrix Φ τ *ᵥ x) a) y := by
  simp only [FirstFrameMatrix, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul]
  exact Finset.analyticAt_fun_sum _ fun j _ => (analyticAt_const.mul (h.an.2.1 a j y hy)).mul analyticAt_const
theorem flat (z w : Fin g → ℂ) : ∃ x, Φ.P y *ᵥ x = z ∧ Φ.η y *ᵥ x = w ∧
    HasDerivAt (fun t => Φ.P (cv Φ ν y t) *ᵥ x) ((FrameConnectionMatrix Φ ν y).submatrix (ca g) (ca g) *ᵥ z + (FrameConnectionMatrix Φ ν y).submatrix (ca g) (na g) *ᵥ w) 0 ∧
    HasDerivAt (fun t => Φ.η (cv Φ ν y t) *ᵥ x) ((FrameConnectionMatrix Φ ν y).submatrix (na g) (ca g) *ᵥ z + (FrameConnectionMatrix Φ ν y).submatrix (na g) (na g) *ᵥ w) 0 := by
  obtain ⟨x, hx⟩ : ∃ x, FirstFrameMatrix Φ y *ᵥ x = Fin.append z w :=
    mulVec_surjective_iff_isUnit.2 (h.dom.2.2 y hy).2.isUnit _
  have d := hasDerivAt_period_in_frame (ν := ν) h hy x
  rw [hx] at d
  simp only [periodMatrix_mulVec_eq₂, quasiPeriodMatrix_mulVec_eq]
  refine ⟨x, ?_, ?_, hasDerivAt_pi.2 fun k => ?_, hasDerivAt_pi.2 fun k => ?_⟩
  · rw [hx]; exact firstHalf_append₂ z w
  · rw [hx]; exact secondHalf_append₂ z w
  · rw [← app_row]; exact d _
  · rw [← app_row]; exact d _
omit h hy in
theorem dot_has {u v : ℂ → Fin g → ℂ} {u' v'} (a : HasDerivAt u u' 0) (b : HasDerivAt v v' 0) :
    HasDerivAt (fun t => u t ⬝ᵥ v t) (u' ⬝ᵥ v 0 + u 0 ⬝ᵥ v') 0 := by
  simp only [dotProduct, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hasDerivAt_pi.1 a k).mul (hasDerivAt_pi.1 b k)
theorem Cm_alt (z z' w' : Fin g → ℂ) : (FrameConnectionMatrix Φ ν y).submatrix (ca g) (ca g) *ᵥ z ⬝ᵥ w' + z ⬝ᵥ ((FrameConnectionMatrix Φ ν y).submatrix (na g) (ca g) *ᵥ z'
    + (FrameConnectionMatrix Φ ν y).submatrix (na g) (na g) *ᵥ w') - (FrameConnectionMatrix Φ ν y).submatrix (na g) (ca g) *ᵥ z ⬝ᵥ z' = 0 := by
  obtain ⟨x, a1, a2, a3, a4⟩ := flat (ν := ν) h hy z 0
  obtain ⟨u, b1, b2, b3, b4⟩ := flat (ν := ν) h hy z' w'
  have d := ((dot_has a3 b4).fun_sub (dot_has a4 b3)).unique ((hasDerivAt_const (0 : ℂ) _).congr_of_eventuallyEq
    ((eventually_chartCurve_mem (ν := ν) h hy).mono fun t m => by
      have := top_bot_blocks_of_legendre_relation (h.dom.2.2 _ m).2 x u
      rwa [Z.top_per, Z.bot_per] at this))
  simpa only [chartCurve_zero h hy, a1, a2, b1, b2, mulVec_zero, add_zero, zero_dotProduct] using d
theorem connectionMatrix_symplectic_relations (k m) : FrameConnectionMatrix Φ ν y (na g k) (ca g m) = FrameConnectionMatrix Φ ν y (na g m) (ca g k) ∧
    FrameConnectionMatrix Φ ν y (na g k) (na g m) = -FrameConnectionMatrix Φ ν y (ca g m) (ca g k) := by
  have a := Cm_alt (ν := ν) h hy (Pi.single k 1) (Pi.single m 1) 0
  have b := Cm_alt (ν := ν) h hy (Pi.single k 1) 0 (Pi.single m 1)
  simp only [mulVec_zero, dotProduct_zero, add_zero, zero_add, sub_zero, mulVec_single_one, single_dotProduct, dotProduct_single,
    one_mul, mul_one, col_apply, submatrix_apply] at a b
  exact ⟨sub_eq_zero.1 a, eq_neg_of_add_eq_zero_right b⟩
theorem psi_diff (i x) : DifferentiableAt ℂ (fun τ => Φ.Ψ i x τ 0) y := by
  have a := analyticAt_period_in_frame h hy x
  simp only [Raw.Ψ, add_zero, periodMatrix_mulVec_eq₂, quasiPeriodMatrix_mulVec_eq]
  refine (AnalyticAt.mul (AnalyticAt.cexp (AnalyticAt.neg ?_)) ?_).differentiableAt
  · exact Finset.analyticAt_fun_sum _ fun j _ => (a _).mul (analyticAt_const.mul (a _))
  · exact AnalyticAt.comp (f := fun τ => (τ, fun k => (FirstFrameMatrix Φ τ *ᵥ x) (ca g k))) (h.an.2.2 i _ ⟨hy, trivial⟩)
      (analyticAt_id.prod (analyticAt_pi_iff.2 fun k => a _))
theorem th_has (i) {u : ℂ → Fin g → ℂ} {u'} (hu : HasDerivAt u u' 0) : HasDerivAt (fun t => Φ.θ i (cv Φ ν y t) (u t))
    (ChartDeriv Φ ν (fun τ => Φ.θ i τ (u 0)) y + ∑ k, pd k (Φ.θ i y) (u 0) * u' k) 0 := by
  have F := (h.an.2.2 i (y, u 0) ⟨hy, trivial⟩).differentiableAt.hasFDerivAt
  have g1 := F.comp (f := fun τ => (τ, u 0)) y (hasFDerivAt_prodMk_left y (u 0))
  have g2 := F.comp (f := fun w => (y, w)) (u 0) (hasFDerivAt_prodMk_right y (u 0))
  have f1 : HasFDerivAt (fun τ => Φ.θ i τ (u 0)) _ y := g1
  have f2 : HasFDerivAt (Φ.θ i y) _ (u 0) := g2
  have e := fderiv_eq_partialDeriv_dotProduct (Φ.θ i y) (u 0) u'
  rw [f2.fderiv, dotProduct] at e
  rw [chartDeriv_eq_fderiv h hy f1.differentiableAt, f1.fderiv, ← e, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add]
  refine (F.comp_hasDerivAt_of_eq (0 : ℂ) ((hasDerivAt_chartCurve (ν := ν) h hy).prodMk hu) (by rw [chartCurve_zero h hy])).congr_deriv ?_
  simp
theorem theta_heat_equation_in_frame {α : Mat ℂ g} {γ : ℂ} {i} (e : ∀ x, ChartDeriv Φ ν (fun τ => Φ.Ψ i x τ 0) y = γ * Φ.Ψ i x y 0 + ct α (HessianAtOrigin (Φ.Ψ i x y))) (z) :
    ChartDeriv Φ ν (fun τ => Φ.θ i τ z) y = γ * Φ.θ i y z + ∑ s : Fin g × Fin g, α s.1 s.2 * pd s.1 (pd s.2 (Φ.θ i y)) z
      + ∑ k, 2⁻¹ * (((FrameConnectionMatrix Φ ν y).submatrix (na g) (ca g) *ᵥ z) k * (z k * Φ.θ i y z))
      + ∑ k, -1 * (((FrameConnectionMatrix Φ ν y).submatrix (ca g) (ca g) *ᵥ z) k * pd k (Φ.θ i y) z) := by
  obtain ⟨x, a1, a2, a3, a4⟩ := flat (ν := ν) h hy z 0
  have s : Φ.Ψ i x y = sh 0 0 z (Φ.θ i y) := by funext v; simp [Raw.Ψ, sh, a1, a2]
  have d1 := hasDerivAt_chartDeriv (ν := ν) h hy (psi_diff h hy i x)
  rw [e x, s, show sh 0 0 z (Φ.θ i y) 0 = Φ.θ i y z by simp [sh]] at d1
  simp only [Raw.Ψ, add_zero] at d1
  have d := d1.unique ((dot_has a4 (a3.fun_const_smul (1 / 2 : ℂ))).fun_neg.cexp.fun_mul (th_has h hy i a3))
  simp only [chartCurve_zero h hy, a1, a2, mulVec_zero, add_zero, zero_dotProduct, neg_zero, exp_zero, one_mul, ct, HessianAtOrigin, of_apply,
    second_partialDeriv_expShift_zero (function_is_analytic h hy i), Pi.zero_apply, zero_mul, mul_zero, dotProduct_smul, smul_eq_mul] at d
  have S1 : ∀ q : Fin g → ℂ, ∑ k, 2⁻¹ * (q k * (z k * Φ.θ i y z)) = 2⁻¹ * (q ⬝ᵥ z) * Φ.θ i y z := fun q => by
    simp only [dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
  have S2 : ∀ q : Fin g → ℂ, ∑ k, -1 * (q k * pd k (Φ.θ i y) z) = -∑ k, pd k (Φ.θ i y) z * q k := fun q => by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [S1, S2, Fintype.sum_prod_type]
  linear_combination -d
end

end MumfordTateTateForms.LG.LevelRing.D
