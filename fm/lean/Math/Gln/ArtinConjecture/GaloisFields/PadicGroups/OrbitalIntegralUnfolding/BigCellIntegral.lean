import Gln.ArtinConjecture.GaloisFields.PadicGroups.OrbitalIntegralUnfolding.TestFunctions
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Matrix Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.InertUnfolding₂
open LocalCorrespondence LocalCorrespondence.LF ArtinGalois.EllipticWhittakerLocal ArtinGalois.EllipticWhittakerLocal.QL

variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] [Algebra F k]
  {G : Glob F k} (Q : QL G) {n r M : ℕ}

def J0 (n r : ℕ) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ) (a : Matrix (Fin r) (Fin r) Q.x.K) : ℂ :=
  ∫ b : (InertMiddleCoordinates n r → Q.y.K) × (OffBlockIndex n r → Q.x.K),
    Φ (Q.act (Q.s0 n r) (Q.ul n a * Q.yU n r b.1 b.2)) * conj (Q.inertSuperdiagonalCharacter (Q.yU n r b.1 b.2))
    ∂((Measure.pi fun _ => Q.Dy.dx).prod (Measure.pi fun _ => Q.Dx.dx))

theorem trace_σ (y : Q.x.K) : (Q.Dx.ψ (Q.σ y) : ℂ) = conj (Q.Dx.ψ y : ℂ) := by
  have hfix : Q.σ (y + Q.σ y) = y + Q.σ y := by rw [map_add, ArtinGaloisProofs.InertUnramifiedVector.σσ, add_comm]
  obtain ⟨b, hb⟩ := (Q.fix _).1 hfix
  have h1 : Q.Dx.ψ (y + Q.σ y) = 1 := by rw [← hb]; exact Q.triv b
  rw [AddChar.map_add_eq_mul] at h1
  rw [eq_inv_of_mul_eq_one_right h1, Circle.coe_inv_eq_conj]

theorem uK_ui_eq_barM_inv (d : Tri r → Q.x.K) : Q.uK (ui Q d) = (Q.entrywiseConjugate (Q.uK d))⁻¹ := by
  refine Matrix.ext fun i j => ?_
  rw [uK_apply_eq_ite, conjMatrix_unitriangular, inv_tri]
  split_ifs with h1 h2
  · rfl
  · rw [ui, conjMatrix_unitriangular]
  · rfl

theorem ui_involutive (d : Tri r → Q.x.K) : ui Q (ui Q d) = d := by
  have hd : IsUnit (Q.uK d).det := by rw [det_uK_eq_one]; exact isUnit_one
  funext p
  show ((Q.entrywiseConjugate (Q.uK (ui Q d)))⁻¹) p.1.1 p.1.2 = _
  rw [uK_ui_eq_barM_inv, show Q.entrywiseConjugate (Q.entrywiseConjugate (Q.uK d))⁻¹ = (Q.uK d)⁻¹ from ?_, Matrix.nonsing_inv_nonsing_inv _ hd, uK_apply_eq_ite,
    if_neg p.2.ne, dif_pos p.2]
  refine (Matrix.inv_eq_left_inv ?_).symm
  have hb : IsUnit (Q.entrywiseConjugate (Q.uK d)).det := by rw [conjMatrix_unitriangular, det_uK_eq_one]; exact isUnit_one
  have e := congrArg Q.entrywiseConjugate (Matrix.nonsing_inv_mul _ hb)
  rwa [ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_mul₄, ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_one₄, ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_conjMatrix] at e

def triangleInvolutionMeasurableEquiv : (Tri r → Q.x.K) ≃ᵐ (Tri r → Q.x.K) where
  toFun := ui Q
  invFun := ui Q
  left_inv := ui_involutive Q
  right_inv := ui_involutive Q
  measurable_toFun := (measurePreserving_ui Q).measurable
  measurable_invFun := (measurePreserving_ui Q).measurable

theorem superdiagonalSum_unitriangular_eq_neg_conj (d : Tri r → Q.x.K) : sd Q (Q.uK (ui Q d)) = -Q.σ (sd Q (Q.uK d)) := by
  simp only [sd, map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h
  · have hij : i < j := by rw [Fin.lt_def]; omega
    have e := congrFun (congrFun (Matrix.nonsing_inv_mul (Q.entrywiseConjugate (Q.uK d))
      (by rw [conjMatrix_unitriangular, det_uK_eq_one]; exact isUnit_one)) i) j
    rw [Matrix.mul_apply, Matrix.one_apply_ne hij.ne, Finset.sum_eq_add i j hij.ne] at e
    · rw [← uK_ui_eq_barM_inv] at e
      simp only [ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_apply, uK_apply_eq_ite, if_true, if_neg hij.ne, dif_pos hij, map_one, mul_one,
        one_mul] at e
      simp only [uK_apply_eq_ite, if_neg hij.ne, dif_pos hij]
      linear_combination e
    · intro t _ ht
      rw [← uK_ui_eq_barM_inv]
      simp only [ArtinGaloisProofs.InertUnramifiedVector.conjMatrix_apply, uK_apply_eq_ite]
      by_cases h1 : i < t
      · by_cases h2 : t < j
        · exfalso; have := Fin.lt_def.1 h1; have := Fin.lt_def.1 h2; omega
        · rw [if_neg ht.2, dif_neg h2, map_zero, mul_zero]
      · rw [if_neg (Ne.symm ht.1), dif_neg h1, zero_mul]
    · simp
    · simp
  · simp

theorem superdiagonalCharacter_unitriangular_invariant (d : Tri r → Q.x.K) : Q.inertSuperdiagonalCharacter (Q.uK (ui Q d)) = Q.inertSuperdiagonalCharacter (Q.uK d) := by
  rw [superdiagonalCharacter_eq_psi_superdiagonalSum, superdiagonalCharacter_eq_psi_superdiagonalSum, superdiagonalSum_unitriangular_eq_neg_conj, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, trace_σ, Complex.conj_conj]

def BigCellSubstitution (M : ℕ) (a : Q.x.G r) (d : Tri r → Q.x.K) (w : BigCellVariables Q n r M) : BigCellVariables Q n r M :=
  (w.1, (w.2.1, (w.2.2.1, topRowSubstitution Q M a (Q.uK d) w.2.2.2)))

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem measurePreserving_and_measurableEmbedding_Gw (a : Q.x.G r) (d : Tri r → Q.x.K) :
    MeasurePreserving (BigCellSubstitution Q M a d) (mW Q n r M) (‖a.val.det‖₊ ^ (n - r - 1) • mW Q n r M) ∧
      MeasurableEmbedding (BigCellSubstitution Q (n := n) M a d) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  obtain ⟨h1, h2⟩ := rows_mp Q.Dx (Fin (n - r - 1)) a⁻¹ (topRowShift Q M a.val (Q.uK d))
  have hc : ‖(a⁻¹).val.det‖₊⁻¹ = ‖a.val.det‖₊ := by
    rw [Matrix.coe_units_inv, Matrix.det_nonsing_inv, Ring.inverse_eq_inv, nnnorm_inv, inv_inv]
  rw [hc, Fintype.card_fin] at h1
  refine ⟨?_, MeasurableEmbedding.id.prodMap (MeasurableEmbedding.id.prodMap (MeasurableEmbedding.id.prodMap h2))⟩
  have e := (MeasurePreserving.id (mu Q.Dy (Tri M))).prod ((MeasurePreserving.id (mu Q.Dx (Fin M × Fin r))).prod
    ((MeasurePreserving.id (mu Q.Dx (Fin r))).prod h1))
  simp only [ENNReal.smul_def, Measure.prod_smul_right] at e ⊢
  exact e

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem orbit (h : n = r + (M + r)) (hM : 0 < M) (hr : 0 < r) (Φ : Matrix (Fin n) (Fin n) Q.x.K → ℂ)
    (a : Q.x.G r) (hint : Integrable (OrbitIntegrand Q hr Φ a.val) (mR Q n r)) :
    (∫ p, OrbitIntegrand Q hr Φ a.val p ∂mR Q n r) = ((‖a.val.det‖ : ℝ) : ℂ) ^ (n - r - 1) *
      ∫ u : Tri r → Q.x.K, conj (Q.inertSuperdiagonalCharacter (Q.uK u)) * J0 Q n r Φ (-(2 * Q.δv) • (Q.uK u * a.val)) ∂mu Q.Dx (Tri r) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  set f : (Tri r → Q.x.K) × BigCellVariables Q n r M → ℂ := fun q =>
    conj (Q.inertSuperdiagonalCharacter (Q.uK q.1)) * (fun b : (InertMiddleCoordinates n r → Q.y.K) × (OffBlockIndex n r → Q.x.K) =>
      Φ (Q.act (Q.s0 n r) (Q.ul n (aE Q a.val q.1) * Q.yU n r b.1 b.2)) * conj (Q.inertSuperdiagonalCharacter (Q.yU n r b.1 b.2)))
      (cell₃ Q h hM (BigCellSubstitution Q M a q.1 q.2)) with hf
  have hfG : ∀ p, OrbitIntegrand Q hr Φ a.val p = f (sh Q h p) := fun p => by
    rw [OrbitIntegrand, orbit_pt Q h hM a p, orbit_chr Q h hM hr a p]
    simp only [f, BigCellSubstitution, sh]
    ring
  have hemb : MeasurableEmbedding (sh Q (M := M) h) := by
    refine ((sh_mp Q h).measurable).measurableEmbedding ?_
    intro p q e
    simp only [sh, Prod.mk.injEq, funext_iff] at e
    obtain ⟨e1, e2, e3, e4, e5⟩ := e
    refine Prod.ext (funext e4) (Prod.ext (funext fun x => ?_) (Prod.ext (funext fun x => ?_) (funext e5)))
    · have := e2 (eTA h x); rwa [Equiv.symm_apply_apply] at this
    · obtain ⟨y | y, rfl⟩ := (bottomTriangleMiddleRightIndex h).surjective x
      · exact e1 y
      · exact e3 y
  have hi : Integrable f ((mu Q.Dx (Tri r)).prod (mW Q n r M)) :=
    ((sh_mp Q h).integrable_comp_emb hemb).1 (hint.congr (Eventually.of_forall hfG))
  rw [integral_congr_ae (Eventually.of_forall hfG), (sh_mp Q h).integral_comp hemb f, integral_prod _ hi]
  have e : ∀ d, (∫ w, f (d, w) ∂mW Q n r M) = ((‖a.val.det‖ : ℝ) : ℂ) ^ (n - r - 1) *
      (conj (Q.inertSuperdiagonalCharacter (Q.uK (ui Q d))) * J0 Q n r Φ (-(2 * Q.δv) • (Q.uK (ui Q d) * a.val))) := by
    intro d
    obtain ⟨g1, g2⟩ := measurePreserving_and_measurableEmbedding_Gw Q (n := n) (M := M) a d
    obtain ⟨c1, c2⟩ := measurePreserving_and_measurableEmbedding_cel Q h hM
    simp only [f]
    rw [integral_const_mul, g1.integral_comp g2 (fun w => (fun b : (InertMiddleCoordinates n r → Q.y.K) × (OffBlockIndex n r → Q.x.K) =>
      Φ (Q.act (Q.s0 n r) (Q.ul n (aE Q a.val d) * Q.yU n r b.1 b.2)) * conj (Q.inertSuperdiagonalCharacter (Q.yU n r b.1 b.2)))
      (cell₃ Q h hM w)), integral_smul_nnreal_measure,
      c1.integral_comp c2 (fun b : (InertMiddleCoordinates n r → Q.y.K) × (OffBlockIndex n r → Q.x.K) =>
        Φ (Q.act (Q.s0 n r) (Q.ul n (aE Q a.val d) * Q.yU n r b.1 b.2)) * conj (Q.inertSuperdiagonalCharacter (Q.yU n r b.1 b.2))),
      superdiagonalCharacter_unitriangular_invariant, uK_ui_eq_barM_inv, NNReal.smul_def, Complex.real_smul, NNReal.coe_pow, coe_nnnorm, Complex.ofReal_pow, J0, aE]
    ring
  simp only [e]
  rw [integral_const_mul]
  congr 1
  exact (measurePreserving_ui Q).integral_comp (triangleInvolutionMeasurableEquiv Q).measurableEmbedding
    (fun u => conj (Q.inertSuperdiagonalCharacter (Q.uK u)) * J0 Q n r Φ (-(2 * Q.δv) • (Q.uK u * a.val)))

theorem measure_closedBall_zpow (k : ℤ) : Q.Dx.dx.real (Metric.closedBall (0 : Q.x.K) ((SymplecticTransfer.qv Q.x.v : ℝ) ^ k)) =
    (SymplecticTransfer.qv Q.x.v : ℝ) ^ k * Q.Dx.dx.real (Metric.closedBall (0 : Q.x.K) 1) := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have e : ∀ R : ℝ, Metric.closedBall (0 : Q.x.K) R = {x | ‖x‖ ≤ R} := fun R => by ext x; simp
  rw [measureReal_def, measureReal_def, e, e, SymplecticTransfer.addHaar_ball_residueCard_zpow Q.Dx.dx k, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (zpow_nonneg (SymplecticTransfer.residueCard_pos₃ _).le _)]

theorem yball (k : ℤ) : Q.Dy.dx.real (Metric.closedBall (0 : Q.y.K) ((SymplecticTransfer.qv Q.x.v : ℝ) ^ k)) =
    (SymplecticTransfer.qv Q.x.v : ℝ) ^ k * Q.Dy.dx.real (Metric.closedBall (0 : Q.y.K) 1) := by
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  have e : ∀ R : ℝ, Metric.closedBall (0 : Q.y.K) R = {x | ‖x‖ ≤ R} := fun R => by ext x; simp
  have hq : (SymplecticTransfer.qv Q.x.v : ℝ) ^ k = (SymplecticTransfer.qv Q.y.v : ℝ) ^ (2 * k) := by
    rw [ArtinGaloisProofs.InertUnramifiedVector.residueCard_eq_sq Q, _root_.zpow_mul]; norm_num
  rw [measureReal_def, measureReal_def, hq, e, e, SymplecticTransfer.addHaar_ball_residueCard_zpow Q.Dy.dx (2 * k), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (zpow_nonneg (SymplecticTransfer.residueCard_pos₃ _).le _)]

theorem pi_ball {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) (ι : Type) [Fintype ι] (R : ℝ) (hR : 0 ≤ R) :
    (mu D ι).real (Metric.closedBall 0 R) = D.dx.real (Metric.closedBall 0 R) ^ Fintype.card ι := by
  have : D.dx.IsAddHaarMeasure := D.haar
  rw [measureReal_def, closedBall_pi _ hR, Measure.pi_pi]
  simp only [Pi.zero_apply, Finset.prod_const, Finset.card_univ, ENNReal.toReal_pow]
  rfl

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 2000 in
theorem box_vol (n r : ℕ) : ∃ V : ℝ, 0 ≤ V ∧ ∃ N : ℕ, ∀ k : ℤ,
    (mR Q n r).real (Metric.closedBall 0 ((SymplecticTransfer.qv Q.x.v : ℝ) ^ k)) ≤ V * ((SymplecticTransfer.qv Q.x.v : ℝ) ^ k) ^ N := by
  have : Q.Dx.dx.IsAddHaarMeasure := Q.Dx.haar
  have : Q.Dy.dx.IsAddHaarMeasure := Q.Dy.haar
  set vx := Q.Dx.dx.real (Metric.closedBall (0 : Q.x.K) 1)
  set vy := Q.Dy.dx.real (Metric.closedBall (0 : Q.y.K) 1)
  refine ⟨vx ^ Fintype.card (Fin r) * (vy ^ Fintype.card (TA n r) * (vx ^ Fintype.card (UpperTriangularTailIndex n r) *
      vx ^ Fintype.card (Fin r × Fin (n - r - 1)))),
    by simp only [vx, vy]; positivity,
    Fintype.card (Fin r) + (Fintype.card (TA n r) + (Fintype.card (UpperTriangularTailIndex n r) +
      Fintype.card (Fin r × Fin (n - r - 1)))), fun k => le_of_eq ?_⟩
  have hR : (0 : ℝ) ≤ (SymplecticTransfer.qv Q.x.v : ℝ) ^ k := zpow_nonneg (SymplecticTransfer.residueCard_pos₃ _).le _
  rw [show (0 : OrbitVariables Q n r) = (0, (0, (0, 0))) from rfl, ← closedBall_prod_same, ← closedBall_prod_same,
    ← closedBall_prod_same, measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod,
    pi_ball _ _ _ hR, pi_ball _ _ _ hR, pi_ball _ _ _ hR, pi_ball _ _ _ hR, measure_closedBall_zpow, yball]
  simp only [pow_add, mul_pow]
  ring

end ArtinGaloisProofs.InertUnfolding₂
