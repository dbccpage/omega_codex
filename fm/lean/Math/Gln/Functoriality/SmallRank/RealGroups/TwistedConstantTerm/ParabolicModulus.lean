import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.Twist
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.TwistedDivergence
import Gln.Functoriality.SmallRank.RealGroups.UnitaryDiscreteSeries.Defs
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.ConstantTerm
import Gln.Functoriality.SmallRank.RealGroups.ChainMapKernels.Defs
import Gln.Functoriality.SmallRank.RealGroups.TwistedConstantTerm.HermitianProjection
section
open Matrix Module
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
open UnitaryWhittaker.O (HasMatrixDerivAt)
variable {N : ℕ} {I : Finset ℕ}
def ent (a b : Fin N) : Mx N →L[ℝ] ℂ := ⟨⟨⟨fun X => X a b, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by
  exact (continuous_apply b).comp (continuous_apply a)⟩
theorem MD_exp_smul (Z : Mx N) : HasMatrixDerivAt (fun t => NormedSpace.exp (t • Z)) Z 0 := fun a b => by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) Z (0 : ℝ)
  refine ((ent a b).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).congr_deriv ?_
  show (NormedSpace.exp ((0 : ℝ) • Z) * Z) a b = Z a b
  simp
theorem MD_exp_neg_smul (Z : Mx N) : HasMatrixDerivAt (fun t => NormedSpace.exp (-(t • Z))) (-Z) 0 := fun a b => by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-Z) (0 : ℝ)
  have e2 : (fun t : ℝ => NormedSpace.exp (-(t • Z))) = fun t : ℝ => NormedSpace.exp (t • (-Z)) := by simp [smul_neg]
  show HasDerivAt (fun s => (fun t : ℝ => NormedSpace.exp (-(t • Z))) s a b) _ 0
  rw [e2]
  refine ((ent a b).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h).congr_deriv ?_
  show (NormedSpace.exp ((0 : ℝ) • (-Z)) * (-Z)) a b = (-Z) a b
  simp
def bN (I : Finset ℕ) : Basis (Σ _ : Pn N I, Fin 2) ℝ (Pn N I → ℂ) := Pi.basis fun _ => Complex.basisOneI
theorem bN_repr_zero_eq_re (v : Pn N I → ℂ) (p : Pn N I) : (bN I).repr v ⟨p, 0⟩ = (v p).re := by
  simp [bN, Pi.basis_repr]
theorem bN_repr_one_eq_im (v : Pn N I → ℂ) (p : Pn N I) : (bN I).repr v ⟨p, 1⟩ = (v p).im := by
  simp [bN, Pi.basis_repr]
theorem bN_zero_eq_single_one (p : Pn N I) : bN I ⟨p, 0⟩ = Pi.single p 1 := by
  simp [bN, Pi.basis_apply]
theorem bN_one_eq_single_I (p : Pn N I) : bN I ⟨p, 1⟩ = Pi.single p Complex.I := by
  simp [bN, Pi.basis_apply]
def UnipotentCoordAdDeriv (I : Finset ℕ) (Z : Mx N) : (Pn N I → ℂ) →ₗ[ℝ] (Pn N I → ℂ) := Lm I Z 1 - Lm I 1 Z
theorem Tz_apply₂ (Z : Mx N) (u : Pn N I → ℂ) (p : Pn N I) : UnipotentCoordAdDeriv I Z u p = (Z * StrictBlockUpperMatrix I u - StrictBlockUpperMatrix I u * Z) p.1.1 p.1.2 := by
  simp [UnipotentCoordAdDeriv, Lm, co, Matrix.sub_apply]
theorem Bm_single_apply (p : Pn N I) (z : ℂ) (a b : Fin N) : StrictBlockUpperMatrix I (Pi.single p z) a b = if a = p.1.1 ∧ b = p.1.2 then z else 0 := by
  simp only [StrictBlockUpperMatrix, of_apply]
  by_cases h : bk I a < bk I b
  · simp only [h, dite_true, Pi.single_apply, Subtype.ext_iff, Prod.ext_iff]
  · have : ¬ (a = p.1.1 ∧ b = p.1.2) := fun e => h (by rw [e.1, e.2]; exact p.2)
    simp [h, this]
theorem Tz_single_apply_self (Z : Mx N) (p : Pn N I) (z : ℂ) : UnipotentCoordAdDeriv I Z (Pi.single p z) p = z * (Z p.1.1 p.1.1 - Z p.1.2 p.1.2) := by
  rw [Tz_apply₂, Matrix.sub_apply, mul_apply, mul_apply]
  simp only [Bm_single_apply]
  simp; ring
theorem trace_unipotentCoordAdDeriv {Z : Mx N} (hZ : Zᴴ = Z) : LinearMap.trace ℝ _ (UnipotentCoordAdDeriv I Z) = tau I Z := by
  rw [LinearMap.trace_eq_matrix_trace ℝ (bN I), tau_eq hZ, trace, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hr : ∀ a, (Z a a).im = 0 := fun a => by
    have := congrFun (congrFun hZ a) a
    rw [conjTranspose_apply] at this
    exact Complex.conj_eq_iff_im.1 this
  rw [Fin.sum_univ_two]
  simp only [diag, LinearMap.toMatrix_apply, bN_repr_zero_eq_re, bN_repr_one_eq_im, bN_zero_eq_single_one, bN_one_eq_single_I, Tz_single_apply_self]
  simp [hr]; ring
theorem hasDerivAt_Aj_ex (Z : (SymmetricComplexGL N).g) (u : Pn N I → ℂ) :
    HasDerivAt (fun t => Aj I ((SymmetricComplexGL N).ex Z t) u) (UnipotentCoordAdDeriv I Z.1 u) 0 := by
  rw [hasDerivAt_pi]
  intro p
  have e0 : ∀ t, ((SymmetricComplexGL N).ex Z t).val = NormedSpace.exp (t • Z.1) := ex_val Z
  have e1 : ∀ t, (((SymmetricComplexGL N).ex Z t)⁻¹ : GC N).val = NormedSpace.exp (-(t • Z.1)) := fun t => by
    have : ((SymmetricComplexGL N).ex Z t)⁻¹ = (SymmetricComplexGL N).ex Z (-t) := by
      rw [eq_comm, eq_inv_iff_mul_eq_one, ← (SymmetricComplexGL N).toLG.ex_add]; simp [(SymmetricComplexGL N).toLG.ex_zero]
    rw [this, e0, neg_smul]
  have h := (UnitaryWhittaker.O.HasMatrixDerivAt.mul (UnitaryWhittaker.O.HasMatrixDerivAt.mul (MD_exp_smul Z.1) (UnitaryWhittaker.O.HasMatrixDerivAt.const (StrictBlockUpperMatrix I u) 0)) (MD_exp_neg_smul Z.1)) p.1.1 p.1.2
  have e2 : (fun t => Aj I ((SymmetricComplexGL N).ex Z t) u p) = fun s => (NormedSpace.exp (s • Z.1) * StrictBlockUpperMatrix I u * NormedSpace.exp (-(s • Z.1))) p.1.1 p.1.2 := by
    funext t; simp only [Aj, Lm, e0, e1]; rfl
  show HasDerivAt (fun t => Aj I ((SymmetricComplexGL N).ex Z t) u p) _ 0
  rw [e2]
  refine h.congr_deriv ?_
  rw [Tz_apply₂]
  simp [Matrix.sub_apply, Matrix.add_apply]
  ring
theorem eq_tau_of_ch_ex_eq_exp {Z : (SymmetricComplexGL N).g} (hH : Z.1ᴴ = Z.1) {c : ℝ} (h : ∀ t, ch I ((SymmetricComplexGL N).ex Z t) = Real.exp (c * t)) : c = tau I Z.1 := by
  set b := bN (N := N) I
  set M : ℝ → Matrix (Σ _ : Pn N I, Fin 2) (Σ _ : Pn N I, Fin 2) ℝ := fun t => LinearMap.toMatrix b b (Aj I ((SymmetricComplexGL N).ex Z t)) with hMd
  set T := LinearMap.toMatrix b b (UnipotentCoordAdDeriv I Z.1) with hT
  have hM : ∀ α β, HasDerivAt (fun t => M t α β) (T α β) 0 := fun α β => by
    simp only [hMd, hT, LinearMap.toMatrix_apply]
    have := (LinearMap.toContinuousLinearMap (b.coord α)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDerivAt_Aj_ex (I := I) Z (b β))
    exact this
  have hMC : HasMatrixDerivAt (fun t => (M t).map Complex.ofReal) (T.map Complex.ofReal) 0 := fun α β => (hM α β).ofReal_comp
  have hdet := UnitaryWhittaker.O.HasMatrixDerivAt.det hMC
  have e0 : M 0 = 1 := by
    simp only [hMd, (SymmetricComplexGL N).toLG.ex_zero]
    show LinearMap.toMatrix b b (Aj I (1 : GC N)) = 1
    rw [Aj_map_one, LinearMap.toMatrix_id]
  have et : ∀ t, ((M t).map Complex.ofReal).det = ((LinearMap.det (Aj I ((SymmetricComplexGL N).ex Z t)) : ℝ) : ℂ) := fun t => by
    have := Complex.ofRealHom.map_det (M t)
    rw [LinearMap.det_toMatrix] at this
    exact this.symm
  simp only [et, e0] at hdet
  have hf : HasDerivAt (fun t => LinearMap.det (Aj I ((SymmetricComplexGL N).ex Z t))) (LinearMap.trace ℝ _ (UnipotentCoordAdDeriv I Z.1)) 0 := by
    have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hdet
    refine this.congr_deriv ?_
    rw [LinearMap.trace_eq_matrix_trace ℝ b]
    simp [trace, Complex.reCLM_apply]
    rfl
  have f0 : LinearMap.det (Aj I ((SymmetricComplexGL N).ex Z 0)) = 1 := by
    rw [(SymmetricComplexGL N).toLG.ex_zero]
    show LinearMap.det (Aj I (1 : GC N)) = 1
    rw [Aj_map_one, LinearMap.det_id]
  have sq : (fun t => LinearMap.det (Aj I ((SymmetricComplexGL N).ex Z t)) ^ 2) = fun t => Real.exp (2 * c * t) := funext fun t => by
    rw [← sq_abs]
    have := h t
    rw [ch] at this
    rw [this, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have d1 := hf.fun_pow 2
  rw [sq] at d1
  have d2 : HasDerivAt (fun t => Real.exp (2 * c * t)) (2 * c) 0 := by
    have : HasDerivAt (fun t : ℝ => 2 * c * t) (2 * c) 0 := by simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * c)
    simpa using this.exp
  have := d1.unique d2
  rw [f0] at this
  rw [← trace_unipotentCoordAdDeriv hH (I := I)]
  simp at this
  linarith
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {I : Finset ℕ}
theorem bk_add_le_of_pow_apply_ne_zero {X : ComplexConstantTerm.Mx N} (h : SU I X) (k : ℕ) (a b : Fin N) (hab : (X ^ k) a b ≠ 0) : bk I a + k ≤ bk I b := by
  induction k generalizing b with
  | zero =>
    have : a = b := by
      by_contra c
      exact hab (by simp [Matrix.one_apply_ne c])
    simp [this]
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply] at hab
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hab
    have h1 := ih c (left_ne_zero_of_mul hc)
    have h2 : bk I c < bk I b := by
      by_contra n
      exact right_ne_zero_of_mul hc (h c b n)
    omega
theorem pow_eq_zero_of_SU {X : ComplexConstantTerm.Mx N} (h : SU I X) : X ^ (I.card + 1) = 0 := by
  ext a b
  by_contra hab
  have := bk_add_le_of_pow_apply_ne_zero h _ a b hab
  have : bk I b ≤ I.card := Finset.card_filter_le _ _
  omega
theorem Lm_one_pow {A : ComplexConstantTerm.Mx N} (hA : inQ I A) (k : ℕ) : (Lm I 1 A : Module.End ℝ (Pn N I → ℂ)) ^ k = Lm I 1 (A ^ k) := by
  have q : ∀ k, inQ I (A ^ k) := fun k => by
    induction k with
    | zero => simpa using one_mem_blockParabolic I
    | succ k ih => rw [pow_succ]; exact mul_mem_blockParabolic ih hA
  induction k with
  | zero => rw [pow_zero, pow_zero]; exact (Lm_one I).symm
  | succ k ih =>
    rw [pow_succ', ih, pow_succ, Module.End.mul_eq_comp, Lm_comp (one_mem_blockParabolic I) (q k), mul_one]
theorem Lm_one_zero : Lm I (1 : ComplexConstantTerm.Mx N) 0 = 0 := by
  refine LinearMap.ext fun u => ?_
  show co I (1 * StrictBlockUpperMatrix I u * 0) = 0
  simp only [Matrix.mul_zero]
  rfl
theorem det_R (v : Pn N I → ℂ) : LinearMap.det (Lm I 1 (nU I v)) = 1 := by
  have e : Lm I 1 (nU I v) = LinearMap.id + Lm I 1 (StrictBlockUpperMatrix I v) := by
    refine LinearMap.ext fun u => ?_
    show co I (1 * StrictBlockUpperMatrix I u * (1 + StrictBlockUpperMatrix I v)) = u + co I (1 * StrictBlockUpperMatrix I u * StrictBlockUpperMatrix I v)
    rw [Matrix.mul_add, Matrix.mul_one]
    show co I (1 * StrictBlockUpperMatrix I u) + co I (1 * StrictBlockUpperMatrix I u * StrictBlockUpperMatrix I v) = _
    rw [Matrix.one_mul, coord_strictBlockUpperMatrix]
  rw [e]
  refine det_unip ⟨I.card + 1, ?_⟩
  rw [Lm_one_pow (mem_blockParabolic_of_strictBlockUpper (SU_Bm_holds I v)), pow_eq_zero_of_SU (SU_Bm_holds I v), Lm_one_zero]
theorem det_L (v : Pn N I → ℂ) : LinearMap.det (Lm I (nU I v) 1) = 1 := by
  have e : Lm I (nU I v) 1 = LinearMap.id + Lm I (StrictBlockUpperMatrix I v) 1 := by
    refine LinearMap.ext fun u => ?_
    show co I ((1 + StrictBlockUpperMatrix I v) * StrictBlockUpperMatrix I u * 1) = u + co I (StrictBlockUpperMatrix I v * StrictBlockUpperMatrix I u * 1)
    rw [Matrix.add_mul, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
    show co I (StrictBlockUpperMatrix I u) + co I (StrictBlockUpperMatrix I v * StrictBlockUpperMatrix I u * 1) = _
    rw [coord_strictBlockUpperMatrix]
  rw [e]
  refine det_unip ⟨I.card + 1, ?_⟩
  rw [Lm_pow (mem_blockParabolic_of_strictBlockUpper (SU_Bm_holds I v)), pow_eq_zero_of_SU (SU_Bm_holds I v), Lm_zero]
theorem inQ_nU (v : Pn N I → ℂ) : inQ I (nU I v) := fun a b c => by
  rw [radicalUnipotent_eq_one_add, Matrix.add_apply, one_mem_blockParabolic I a b c, zero_add]
  exact mem_blockParabolic_of_strictBlockUpper (SU_Bm_holds I v) a b c
theorem nG_mul_nG_eq_Lm_right (u v : Pn N I → ℂ) : nG I u * nG I v = nG I (Lm I 1 (nU I v) u + v) := Units.ext (by
  have e : StrictBlockUpperMatrix I (Lm I 1 (nU I v) u) = 1 * StrictBlockUpperMatrix I u * nU I v := Bm_Lm_eq_mul_mul (one_mem_blockParabolic I) (inQ_nU v) u
  rw [Units.val_mul, radicalElement_val₂, radicalElement_val₂, radicalElement_val₂, show nU I (Lm I 1 (nU I v) u + v) = 1 + (1 * StrictBlockUpperMatrix I u * nU I v + StrictBlockUpperMatrix I v) by rw [radicalUnipotent_eq_one_add, strictBlockUpperMatrix_add, e]]
  simp only [radicalUnipotent_eq_one_add]
  noncomm_ring)
theorem nG_mul_nG_eq_Lm_left (u v : Pn N I → ℂ) : nG I v * nG I u = nG I (Lm I (nU I v) 1 u + v) := Units.ext (by
  have e : StrictBlockUpperMatrix I (Lm I (nU I v) 1 u) = nU I v * StrictBlockUpperMatrix I u * 1 := Bm_Lm_eq_mul_mul (inQ_nU v) (one_mem_blockParabolic I) u
  rw [Units.val_mul, radicalElement_val₂, radicalElement_val₂, radicalElement_val₂, show nU I (Lm I (nU I v) 1 u + v) = 1 + (nU I v * StrictBlockUpperMatrix I u * 1 + StrictBlockUpperMatrix I v) by rw [radicalUnipotent_eq_one_add, strictBlockUpperMatrix_add, e]]
  simp only [radicalUnipotent_eq_one_add]
  noncomm_ring)
theorem int_R (f : GC N → ℂ) (v : Pn N I → ℂ) : ∫ u, f (nG I u * nG I v) = ∫ u, f (nG I u) := by
  have d : LinearMap.det (Lm I 1 (nU I v)) ≠ 0 := by rw [det_R]; exact one_ne_zero
  have e := int_lin (Lm I 1 (nU I v)) d fun w => f (nG I (w + v))
  rw [det_R, abs_one, inv_one, one_smul, integral_add_right_eq_self (fun w => f (nG I w)) v] at e
  rw [← e]
  exact integral_congr_ae (.of_forall fun u => congrArg f (nG_mul_nG_eq_Lm_right u v))
theorem int_L (f : GC N → ℂ) (v : Pn N I → ℂ) : ∫ u, f (nG I v * nG I u) = ∫ u, f (nG I u) := by
  have d : LinearMap.det (Lm I (nU I v) 1) ≠ 0 := by rw [det_L]; exact one_ne_zero
  have e := int_lin (Lm I (nU I v) 1) d fun w => f (nG I (w + v))
  rw [det_L, abs_one, inv_one, one_smul, integral_add_right_eq_self (fun w => f (nG I w)) v] at e
  rw [← e]
  exact integral_congr_ae (.of_forall fun u => congrArg f (nG_mul_nG_eq_Lm_left u v))
theorem SU_ex_sub_one {Z : (SymmetricComplexGL N).g} (hZ : SU I Z.1) (t : ℝ) : SU I (((SymmetricComplexGL N).ex Z t).val - 1) := fun a b c => by
  rw [ex_val]
  have s := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • Z.1)
  have hp : ∀ n : ℕ, 0 < n → SU I ((t • Z.1) ^ n) := fun n hn a b c => by
    by_contra h
    have hs : SU I (t • Z.1) := fun a b c => by simp [hZ a b c]
    have := bk_add_le_of_pow_apply_ne_zero hs n a b h
    omega
  have s2 := s.mapL (ent a b)
  have z : ∀ n, n ≠ 0 → ent a b (((Nat.factorial n : ℝ)⁻¹) • (t • Z.1) ^ n) = 0 := fun n hn => by
    show (((Nat.factorial n : ℝ)⁻¹) • (t • Z.1) ^ n) a b = 0
    simp [hp n (Nat.pos_of_ne_zero hn) a b c]
  have := s2.unique (hasSum_single 0 z)
  have h3 : (NormedSpace.exp (t • Z.1)) a b = (((Nat.factorial 0 : ℝ)⁻¹) • (t • Z.1) ^ 0) a b := this
  rw [Matrix.sub_apply, h3]
  simp
theorem exists_conj_ex_eq_nG {Z : (SymmetricComplexGL N).g} (hZ : SU I Z.1) (t : ℝ) {m : GC N} (hm : inQ I m.val) : ∃ v, m⁻¹ * (SymmetricComplexGL N).ex Z t * m = nG I v := by
  have h := SU_mul_mul_of_inQ (inv_mem_blockParabolic hm) (SU_ex_sub_one hZ t) hm
  refine ⟨co I ((m⁻¹ : GC N).val * (((SymmetricComplexGL N).ex Z t).val - 1) * m.val), Units.ext ?_⟩
  rw [radicalElement_val₂, radicalUnipotent_eq_one_add, Bm_co_eq_self h, Units.val_mul, Units.val_mul]
  have : (m⁻¹ : GC N).val * m.val = 1 := by rw [← Units.val_mul]; simp
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, this]; abel
theorem hasDerivAt_integral_ex_mul_nG {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) (I : Finset ℕ) (m : GC N) (Z : (SymmetricComplexGL N).g) :
    HasDerivAt (fun t => ∫ u, φ ((SymmetricComplexGL N).ex Z t * m * nG I u)) (∫ u, dL (SymmetricComplexGL N).toLG Z φ (m * nG I u)) 0 := by
  have hD := hs.dL Z
  have cD := cs_L hc (L := (SymmetricComplexGL N).toLG) Z
  obtain ⟨ρ, -, hρ⟩ := far cD I m (H := {1}) isCompact_singleton
  obtain ⟨C, hC⟩ := cD.exists_bound_of_continuous hD.cont
  have e0 : (SymmetricComplexGL N).ex Z 0 = 1 := (SymmetricComplexGL N).toLG.ex_zero Z
  have cont : ContinuousAt (fun t => (SymmetricComplexGL N).ex Z t * m) 0 := ((continuous_ex₂ Z).mul continuous_const).continuousAt
  have hρ' : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ h ∈ ({1} : Set (GC N)), ∀ u : Pn N I → ℂ, ρ < ‖u‖ → dL (SymmetricComplexGL N).toLG Z φ ((SymmetricComplexGL N).ex Z t * m * nG I u * h) = 0 :=
    cont.eventually (p := fun y => ∀ h ∈ ({1} : Set (GC N)), ∀ u : Pn N I → ℂ, ρ < ‖u‖ → dL (SymmetricComplexGL N).toLG Z φ (y * nG I u * h) = 0)
      (by show ∀ᶠ y in 𝓝 ((SymmetricComplexGL N).ex Z 0 * m), _; rw [e0, one_mul]; exact hρ)
  obtain ⟨ε, ε0, hε⟩ := Metric.eventually_nhds_iff_ball.1 hρ'
  have := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (Pn N I → ℂ))) (𝕜 := ℝ)
    (F := fun t u => φ ((SymmetricComplexGL N).ex Z t * m * nG I u)) (x₀ := (0 : ℝ)) (s := Metric.ball 0 ε)
    (bound := (Metric.closedBall (0 : Pn N I → ℂ) ρ).indicator fun _ => C)
    (F' := fun t u => dL (SymmetricComplexGL N).toLG Z φ ((SymmetricComplexGL N).ex Z t * m * nG I u)) (Metric.ball_mem_nhds _ ε0)
    (.of_forall fun t => by simpa using (int_u hs.cont hc I _ 1).aestronglyMeasurable) (by simpa using int_u hs.cont hc I _ 1)
    (by simpa using (int_u hD.cont cD I _ 1).aestronglyMeasurable) ?_ ?_ ?_
  · simpa [e0] using this.2
  · refine .of_forall fun u t ht => ?_
    by_cases hu : u ∈ Metric.closedBall (0 : Pn N I → ℂ) ρ
    · rw [Set.indicator_of_mem hu]; exact hC _
    · rw [Set.indicator_of_notMem hu]
      have := hε t ht 1 rfl u (by simpa using hu)
      rw [mul_one] at this
      rw [this, norm_zero]
  · exact (integrable_indicator_iff measurableSet_closedBall).2
      (integrableOn_const (by exact (isCompact_closedBall _ _).measure_lt_top.ne))
  · refine .of_forall fun u t _ => ?_
    set x := m * nG I u
    have h1 := hs.hL Z ((SymmetricComplexGL N).ex Z t * m * nG I u)
    have h2 : HasDerivAt (fun s => φ ((SymmetricComplexGL N).ex Z (s - t) * ((SymmetricComplexGL N).ex Z t * m * nG I u))) (dL (SymmetricComplexGL N).toLG Z φ ((SymmetricComplexGL N).ex Z t * m * nG I u)) t :=
      HasDerivAt.comp_sub_const t t (by simpa using h1)
    refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
    show φ ((SymmetricComplexGL N).ex Z s * m * nG I u) = φ ((SymmetricComplexGL N).ex Z (s - t) * ((SymmetricComplexGL N).ex Z t * m * nG I u))
    congr 1
    simp only [← mul_assoc]
    rw [← (SymmetricComplexGL N).toLG.ex_add, sub_add_cancel]
theorem dL_constantTerm {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) (m : GC N) (Z : (SymmetricComplexGL N).g) :
    dL (SymmetricComplexGL N).toLG Z (cT I φ) m = cT I (dL (SymmetricComplexGL N).toLG Z φ) m := by
  have := (hasDerivAt_integral_ex_mul_nG hs hc I m Z).deriv
  simp only [dL, constantTerm_eq_integral] at this ⊢
  simpa only [mul_assoc] using this
theorem constantTerm_dR_eq_zero_of_SU {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) (m : GC N) {Z : (SymmetricComplexGL N).g} (hZ : SU I Z.1) :
    cT I (rightLieDerivative₂ (SymmetricComplexGL N).toLG Z φ) m = 0 := by
  have h := hasDerivAt_integral_mul_nG_mul_ex hs hc I m Z
  have e : (fun t => ∫ u, φ (m * nG I u * (SymmetricComplexGL N).ex Z t)) = fun _ => ∫ u, φ (m * nG I u) := funext fun t => by
    obtain ⟨v, hv⟩ := exists_conj_ex_eq_nG hZ t (m := 1) (by simpa using one_mem_blockParabolic I)
    have hv' : (SymmetricComplexGL N).ex Z t = nG I v := by simpa using hv
    rw [hv']
    have := int_R (I := I) (fun y => φ (m * y)) v
    simpa only [mul_assoc] using this
  rw [e] at h
  rw [constantTerm_eq_integral]
  exact h.unique (hasDerivAt_const _ _)
theorem constantTerm_dL_eq_zero_of_SU {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (hc : HasCompactSupport φ) {m : GC N} (hm : inM I m.val) {Z : (SymmetricComplexGL N).g} (hZ : SU I Z.1) :
    cT I (dL (SymmetricComplexGL N).toLG Z φ) m = 0 := by
  have h := hasDerivAt_integral_ex_mul_nG hs hc I m Z
  have e : (fun t => ∫ u, φ ((SymmetricComplexGL N).ex Z t * m * nG I u)) = fun _ => ∫ u, φ (m * nG I u) := funext fun t => by
    obtain ⟨v, hv⟩ := exists_conj_ex_eq_nG hZ t (mem_blockParabolic_of_mem_blockLevi hm)
    have e1 : (SymmetricComplexGL N).ex Z t * m = m * nG I v := by rw [← hv]; group
    rw [e1]
    have := int_L (I := I) (fun y => φ (m * y)) v
    simpa only [mul_assoc] using this
  rw [e] at h
  rw [constantTerm_eq_integral]
  exact h.unique (hasDerivAt_const _ _)
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {I : Finset ℕ}
structure IsSmoothCompactSupportMatrix {X Y : Type} (G : GC N → Matrix X Y ℂ) : Prop where
  sm : ∀ P Q, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun x => G x P Q
  cs : HasCompactSupport G
def Fn {X Y : Type} (I : Finset ℕ) (G : GC N → Matrix X Y ℂ) (y : GC N) : Matrix X Y ℂ := of fun P Q => cT I (fun x => G x P Q) y
variable {X Y T : Type} [Fintype X] [Fintype Y] {G G' : GC N → Matrix X Y ℂ}
theorem IsSmoothCompactSupportMatrix.ent (h : IsSmoothCompactSupportMatrix G) (P Q) : HasCompactSupport fun x => G x P Q := h.cs.comp_left (g := fun M : Matrix X Y ℂ => M P Q) rfl
theorem IsSmoothCompactSupportMatrix.int (h : IsSmoothCompactSupportMatrix G) (P Q) (m : GC N) : Integrable fun u : Pn N I → ℂ => G (m * nG I u) P Q := by
  simpa using int_u (h.sm P Q).cont (h.ent P Q) I m 1
theorem IsSmoothCompactSupportMatrix.mulL (h : IsSmoothCompactSupportMatrix G) (M : Matrix T X ℂ) : IsSmoothCompactSupportMatrix fun x => M * G x := by
  refine ⟨fun P Q => ?_, h.cs.mono fun x hx e => hx (by simp [e])⟩
  simp only [mul_apply]
  exact IsLocallySmoothRestriction.sum _ fun j => (smooth_const_lieGroup _).mul (h.sm j Q)
theorem IsSmoothCompactSupportMatrix.mulR (h : IsSmoothCompactSupportMatrix G) (M : Matrix Y T ℂ) : IsSmoothCompactSupportMatrix fun x => G x * M := by
  refine ⟨fun P Q => ?_, h.cs.mono fun x hx e => hx (by simp [e])⟩
  simp only [mul_apply]
  exact IsLocallySmoothRestriction.sum _ fun j => (h.sm P j).mul (smooth_const_lieGroup _)
theorem IsSmoothCompactSupportMatrix.add (h : IsSmoothCompactSupportMatrix G) (h' : IsSmoothCompactSupportMatrix G') : IsSmoothCompactSupportMatrix fun x => G x + G' x :=
  ⟨fun P Q => (h.sm P Q).add (h'.sm P Q), h.cs.add h'.cs⟩
theorem IsSmoothCompactSupportMatrix.neg (h : IsSmoothCompactSupportMatrix G) : IsSmoothCompactSupportMatrix fun x => -G x :=
  ⟨fun P Q => by simpa using (smooth_const_lieGroup (-1 : ℂ)).mul (h.sm P Q), h.cs.mono fun x hx e => hx (by simp [e])⟩
theorem Fn_mulL (h : IsSmoothCompactSupportMatrix G) (M : Matrix T X ℂ) (m : GC N) : Fn I (fun x => M * G x) m = M * Fn I G m := by
  ext P Q
  simp only [Fn, of_apply, constantTerm_eq_integral, mul_apply]
  rw [integral_finset_sum _ fun j _ => (h.int j Q m).const_mul _]
  exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
theorem Fn_mulR (h : IsSmoothCompactSupportMatrix G) (M : Matrix Y T ℂ) (m : GC N) : Fn I (fun x => G x * M) m = Fn I G m * M := by
  ext P Q
  simp only [Fn, of_apply, constantTerm_eq_integral, mul_apply]
  rw [integral_finset_sum _ fun j _ => (h.int P j m).mul_const _]
  exact Finset.sum_congr rfl fun j _ => integral_mul_const _ _
theorem Fn_add (h : IsSmoothCompactSupportMatrix G) (h' : IsSmoothCompactSupportMatrix G') (m : GC N) : Fn I (fun x => G x + G' x) m = Fn I G m + Fn I G' m := by
  ext P Q
  simp only [Fn, of_apply, constantTerm_eq_integral, Matrix.add_apply]
  exact integral_add (h.int P Q m) (h'.int P Q m)
theorem Fn_neg (h : IsSmoothCompactSupportMatrix G) (m : GC N) : Fn I (fun x => -G x) m = -Fn I G m := by
  ext P Q
  simp only [Fn, of_apply, constantTerm_eq_integral, Matrix.neg_apply]
  exact integral_neg _
theorem Fn_sum {J : Type} (s : Finset J) {H : J → GC N → Matrix X Y ℂ} (h : ∀ j, IsSmoothCompactSupportMatrix (H j)) (m : GC N) :
    Fn I (fun x => ∑ j ∈ s, H j x) m = ∑ j ∈ s, Fn I (H j) m := by
  ext P Q
  simp only [Fn, of_apply, constantTerm_eq_integral, Matrix.sum_apply]
  exact integral_finset_sum _ fun j _ => (h j).int P Q m
def gA (I : Finset ℕ) (i : ιP N) : (SymmetricComplexGL N).g := gZ (mM I (HermitianBasisMatrix₂ i))
def Lop (I : Finset ℕ) (G : GC N → CochainMatrix N δ) (m : GC N) : CochainMatrix N δ := ∑ i, -(e1 i * entrywiseLeftDeriv (gA I i) G m) + LeftZeroOrderTerm I w * G m
def Rop (I : Finset ℕ) (G : GC N → CochainMatrix N δ) (m : GC N) : CochainMatrix N δ := ∑ i, -(dRm (gA I i) G m * e1 i) + G m * RightZeroOrderTerm w I
theorem Y_split (i : ιP N) : ((SymmetricComplexGL N).Y i).1 = mM I (HermitianBasisMatrix₂ i) + (2 : ℂ) • mU I (HermitianBasisMatrix₂ i) + CompactPart I (HermitianBasisMatrix₂ i) := (Zo_add_Xo I (HermitianBasisMatrix₂ i)).symm
theorem dL_Y_eq_add_add {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (i : ιP N) (x : GC N) :
    dL (SymmetricComplexGL N).toLG ((SymmetricComplexGL N).Y i) φ x = dL (SymmetricComplexGL N).toLG (gA I i) φ x + dL (SymmetricComplexGL N).toLG (gZ ((2 : ℂ) • mU I (HermitianBasisMatrix₂ i))) φ x + dL (SymmetricComplexGL N).toLG (gZ (CompactPart I (HermitianBasisMatrix₂ i))) φ x := by
  obtain ⟨T, -, h, -⟩ := hs.exT x
  rw [h, h, h, h, ← map_add, ← map_add, Y_split (I := I) i]
  simp only [add_mul]; rfl
theorem dR_Y_eq_add_add {φ : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG φ) (i : ιP N) (x : GC N) :
    rightLieDerivative₂ (SymmetricComplexGL N).toLG ((SymmetricComplexGL N).Y i) φ x = rightLieDerivative₂ (SymmetricComplexGL N).toLG (gA I i) φ x + rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ ((2 : ℂ) • mU I (HermitianBasisMatrix₂ i))) φ x + rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ (CompactPart I (HermitianBasisMatrix₂ i))) φ x := by
  obtain ⟨T, -, -, h⟩ := hs.exT x
  rw [h, h, h, h, ← map_add, ← map_add, Y_split (I := I) i]
  simp only [mul_add]; rfl
theorem SU_gZ_two_smul_mU (i : ιP N) : SU I (gZ ((2 : ℂ) • mU I (HermitianBasisMatrix₂ i)) : (SymmetricComplexGL N).g).1 := fun a b h => by
  simp [mU, h]
theorem Cc_of_ent (h1 : ∀ P Q, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun x => G x P Q) (h2 : ∀ P Q, HasCompactSupport fun x => G x P Q) : IsSmoothCompactSupportMatrix G := by
  refine ⟨h1, HasCompactSupport.intro (K := ⋃ p : X × Y, tsupport fun x => G x p.1 p.2) (isCompact_iUnion fun p => h2 p.1 p.2) fun x hx => ?_⟩
  refine Matrix.ext fun P Q => ?_
  by_contra hne
  exact hx (Set.mem_iUnion.2 ⟨(P, Q), subset_tsupport (fun x => G x P Q) hne⟩)
section ker
variable {k : GC N → CochainMatrix N δ} (hk : Ker w k)
include hk
theorem k_Cc : IsSmoothCompactSupportMatrix k := ⟨fun P Q => ChainKernelIdentities.smE hk.sm P Q, hk.cs⟩
theorem isSmoothCompactSupportMatrix_entrywiseLeftDeriv (Z : (SymmetricComplexGL N).g) : IsSmoothCompactSupportMatrix (entrywiseLeftDeriv Z k) :=
  Cc_of_ent (fun P Q => ((k_Cc w hk).sm P Q).dL Z) fun P Q => cs_L ((k_Cc w hk).ent P Q) Z
theorem isSmoothCompactSupportMatrix_dRm (Z : (SymmetricComplexGL N).g) : IsSmoothCompactSupportMatrix (dRm Z k) :=
  Cc_of_ent (fun P Q => ((k_Cc w hk).sm P Q).smooth_rightLieDerivative Z) fun P Q => cs_R ((k_Cc w hk).ent P Q) Z
theorem dLm_K {X : Mx N} (h : Xᴴ = -X) (x : GC N) : entrywiseLeftDeriv (gZ X) k x = CompactActionDerivExtended w X * k x := by
  ext P Q
  have e : (fun t => k ((SymmetricComplexGL N).ex (gZ X) t * x) P Q) = fun t => (kA w ((SymmetricComplexGL N).ex (gZ X) t) * k x) P Q := funext fun t => by
    rw [hk.eqL _ (K_ex h t)]
  have := (hkq w h).mulR (k x) P Q
  show deriv (fun t => k ((SymmetricComplexGL N).ex (gZ X) t * x) P Q) 0 = _
  rw [e]; exact this.deriv
theorem dRm_K {X : Mx N} (h : Xᴴ = -X) (x : GC N) : dRm (gZ X) k x = k x * CompactActionDerivExtended w X := by
  ext P Q
  have e : (fun t => k (x * (SymmetricComplexGL N).ex (gZ X) t) P Q) = fun t => (k x * kA w ((SymmetricComplexGL N).ex (gZ X) t)) P Q := funext fun t => by
    rw [hk.eqR _ (K_ex h t)]
  have := (hkq w h).mulL (k x) P Q
  show deriv (fun t => k (x * (SymmetricComplexGL N).ex (gZ X) t) P Q) 0 = _
  rw [e]; exact this.deriv
theorem Fn_entrywiseLeftDeriv {m : GC N} (hm : inM I m.val) (i : ιP N) :
    Fn I (entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) k) m = entrywiseLeftDeriv (gA I i) (Fn I k) m + CompactDerivAlongBasis I w i * Fn I k m := by
  have e : entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) k = fun x => entrywiseLeftDeriv (gA I i) k x + entrywiseLeftDeriv (gZ ((2 : ℂ) • mU I (HermitianBasisMatrix₂ i))) k x + entrywiseLeftDeriv (gZ (CompactPart I (HermitianBasisMatrix₂ i))) k x := by
    funext x; ext P Q; exact dL_Y_eq_add_add ((k_Cc w hk).sm P Q) i x
  have hX := Xo_skewHermitian I (hermitian_conjTranspose_Yv i)
  rw [e, Fn_add ((isSmoothCompactSupportMatrix_entrywiseLeftDeriv w hk _).add (isSmoothCompactSupportMatrix_entrywiseLeftDeriv w hk _)) (isSmoothCompactSupportMatrix_entrywiseLeftDeriv w hk _), Fn_add (isSmoothCompactSupportMatrix_entrywiseLeftDeriv w hk _) (isSmoothCompactSupportMatrix_entrywiseLeftDeriv w hk _)]
  have e1 : Fn I (entrywiseLeftDeriv (gA I i) k) m = entrywiseLeftDeriv (gA I i) (Fn I k) m := by
    ext P Q
    exact (dL_constantTerm ((k_Cc w hk).sm P Q) ((k_Cc w hk).ent P Q) m _).symm
  have e2 : Fn I (entrywiseLeftDeriv (gZ ((2 : ℂ) • mU I (HermitianBasisMatrix₂ i))) k) m = 0 := by
    ext P Q
    exact constantTerm_dL_eq_zero_of_SU ((k_Cc w hk).sm P Q) ((k_Cc w hk).ent P Q) hm (SU_gZ_two_smul_mU i)
  have e3 : Fn I (entrywiseLeftDeriv (gZ (CompactPart I (HermitianBasisMatrix₂ i))) k) m = CompactDerivAlongBasis I w i * Fn I k m := by
    rw [funext (dLm_K w hk hX), Fn_mulL (k_Cc w hk), Dx_eq_Dq_Xo]
  rw [e1, e2, e3, add_zero]
end ker
theorem Y_unit (i : ιP N) (a b : Fin N) : ‖HermitianBasisMatrix₂ i a b‖ ≤ 1 := by
  have h := ip_Yv_Yv_orthonormal i i
  simp only [if_true] at h
  have e : ip (HermitianBasisMatrix₂ i) (HermitianBasisMatrix₂ i) = ∑ c, ∑ e, ‖HermitianBasisMatrix₂ i c e‖ ^ 2 := by
    simp only [ip, trace, diag, mul_apply, conjTranspose_apply, Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp
  have h1 : ‖HermitianBasisMatrix₂ i a b‖ ^ 2 ≤ ∑ e, ‖HermitianBasisMatrix₂ i a e‖ ^ 2 :=
    Finset.single_le_sum (f := fun e => ‖HermitianBasisMatrix₂ i a e‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ b)
  have h2 : ∑ e, ‖HermitianBasisMatrix₂ i a e‖ ^ 2 ≤ ∑ c, ∑ e, ‖HermitianBasisMatrix₂ i c e‖ ^ 2 :=
    Finset.single_le_sum (f := fun c => ∑ e, ‖HermitianBasisMatrix₂ i c e‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ a)
  rw [← e, h] at h2
  nlinarith [norm_nonneg (HermitianBasisMatrix₂ i a b)]
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {I : Finset ℕ}
theorem inM_mM (Y : Mx N) : inM I (mM I Y) := fun a b h => by simp [mM, h]
theorem conjTranspose_mM_of_hermitian {Y : Mx N} (h : Yᴴ = Y) : (mM I Y)ᴴ = mM I Y := by rw [conjTranspose_mM, h]
theorem tau_M {Y : Mx N} (h : Yᴴ = Y) : tau I (mM I Y) = tau I Y := by
  rw [tau_eq h, tau_eq (conjTranspose_mM_of_hermitian h)]
  simp [mM]
theorem ch_ex_gA (i : ιP N) (t : ℝ) : ch I ((SymmetricComplexGL N).ex (gA I i) t) = Real.exp (tau I (HermitianBasisMatrix₂ i) * t) := by
  obtain ⟨C0, -, hc⟩ := exists_ch_ex_eq_exp (N := N) I
  obtain ⟨c, -, h⟩ := hc (gA I i) (inM_mM _) fun a b => by
    show ‖mM I (HermitianBasisMatrix₂ i) a b‖ ≤ 1
    simp only [mM, of_apply]
    split_ifs
    · exact Y_unit i a b
    · simp
  have := eq_tau_of_ch_ex_eq_exp (conjTranspose_mM_of_hermitian (hermitian_conjTranspose_Yv i)) h
  rw [h t, this]
  show Real.exp (tau I (mM I (HermitianBasisMatrix₂ i)) * t) = _
  rw [tau_M (hermitian_conjTranspose_Yv i)]
section ker
variable {k : GC N → CochainMatrix N δ} (hk : Ker w k)
include hk
theorem Fn_dRm {m : GC N} (i : ιP N) (hA : inM I (gA I i).1) :
    Fn I (dRm ((SymmetricComplexGL N).Y i) k) m = dRm (gA I i) (Fn I k) m + (tau I (HermitianBasisMatrix₂ i) : ℂ) • Fn I k m + Fn I k m * CompactDerivAlongBasis I w i := by
  have e : dRm ((SymmetricComplexGL N).Y i) k = fun x => dRm (gA I i) k x + dRm (gZ ((2 : ℂ) • mU I (HermitianBasisMatrix₂ i))) k x + dRm (gZ (CompactPart I (HermitianBasisMatrix₂ i))) k x := by
    funext x; ext P Q; exact dR_Y_eq_add_add ((k_Cc w hk).sm P Q) i x
  have hX := Xo_skewHermitian I (hermitian_conjTranspose_Yv i)
  rw [e, Fn_add ((isSmoothCompactSupportMatrix_dRm w hk _).add (isSmoothCompactSupportMatrix_dRm w hk _)) (isSmoothCompactSupportMatrix_dRm w hk _), Fn_add (isSmoothCompactSupportMatrix_dRm w hk _) (isSmoothCompactSupportMatrix_dRm w hk _)]
  have e1 : Fn I (dRm (gA I i) k) m = dRm (gA I i) (Fn I k) m + (tau I (HermitianBasisMatrix₂ i) : ℂ) • Fn I k m := by
    ext P Q
    have := dR_cT ((k_Cc w hk).sm P Q) ((k_Cc w hk).ent P Q) (I := I) m hA (ch_ex_gA i)
    show cT I (rightLieDerivative₂ (SymmetricComplexGL N).toLG (gA I i) fun x => k x P Q) m = rightLieDerivative₂ (SymmetricComplexGL N).toLG (gA I i) (fun y => Fn I k y P Q) m + _
    simp only [Fn, of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [this]; ring
  have e2 : Fn I (dRm (gZ ((2 : ℂ) • mU I (HermitianBasisMatrix₂ i))) k) m = 0 := by
    ext P Q
    exact constantTerm_dR_eq_zero_of_SU ((k_Cc w hk).sm P Q) ((k_Cc w hk).ent P Q) m (SU_gZ_two_smul_mU i)
  have e3 : Fn I (dRm (gZ (CompactPart I (HermitianBasisMatrix₂ i))) k) m = Fn I k m * CompactDerivAlongBasis I w i := by
    rw [funext (dRm_K w hk hX), Fn_mulR (k_Cc w hk), Dx_eq_Dq_Xo]
  rw [e1, e2, e3, add_zero]
end ker
theorem star {k : GC N → CochainMatrix N δ} (hk : Chain w k) {m : GC N} (hm : inM I m.val) :
    Lop w I (Fn I k) m = Rop w I (Fn I k) m := by
  have K := hk.1
  have z : ∀ x, ∑ i, ((-(e1 i * entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) k x) + eW w i * k x) + (dRm ((SymmetricComplexGL N).Y i) k x * e1 i + -(k x * eW w i))) = 0 := fun x => by
    have := hk.2.2 x
    simp only [dK, pow_zero, one_smul] at this
    rw [← this]
    refine Finset.sum_congr rfl fun i _ => ?_
    abel
  have cG : ∀ i, IsSmoothCompactSupportMatrix fun x => (-(e1 i * entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) k x) + eW w i * k x) + (dRm ((SymmetricComplexGL N).Y i) k x * e1 i + -(k x * eW w i)) := fun i =>
    ((((isSmoothCompactSupportMatrix_entrywiseLeftDeriv w K _).mulL _).neg).add ((k_Cc w K).mulL _)).add (((isSmoothCompactSupportMatrix_dRm w K _).mulR _).add (((k_Cc w K).mulR _).neg))
  have z2 := Fn_sum (I := I) Finset.univ cG m
  simp only [z] at z2
  have z3 : Fn I (fun _ : GC N => (0 : CochainMatrix N δ)) m = 0 := by ext P Q; simp [Fn, constantTerm_eq_integral]
  rw [z3] at z2
  have t : ∀ i, Fn I (fun x => (-(e1 i * entrywiseLeftDeriv ((SymmetricComplexGL N).Y i) k x) + eW w i * k x) + (dRm ((SymmetricComplexGL N).Y i) k x * e1 i + -(k x * eW w i))) m =
      -(e1 i * entrywiseLeftDeriv (gA I i) (Fn I k) m) + -(e1 i * CompactDerivAlongBasis I w i * Fn I k m) + eW w i * Fn I k m +
      (dRm (gA I i) (Fn I k) m * e1 i + (tau I (HermitianBasisMatrix₂ i) : ℂ) • (Fn I k m * e1 i) + Fn I k m * (CompactDerivAlongBasis I w i * e1 i) + -(Fn I k m * eW w i)) := fun i => by
    rw [Fn_add (((isSmoothCompactSupportMatrix_entrywiseLeftDeriv w K _).mulL _).neg.add ((k_Cc w K).mulL _)) (((isSmoothCompactSupportMatrix_dRm w K _).mulR _).add (((k_Cc w K).mulR _).neg)),
      Fn_add ((isSmoothCompactSupportMatrix_entrywiseLeftDeriv w K _).mulL _).neg ((k_Cc w K).mulL _), Fn_add ((isSmoothCompactSupportMatrix_dRm w K _).mulR _) ((k_Cc w K).mulR _).neg,
      Fn_neg ((isSmoothCompactSupportMatrix_entrywiseLeftDeriv w K _).mulL _), Fn_neg ((k_Cc w K).mulR _), Fn_mulL (isSmoothCompactSupportMatrix_entrywiseLeftDeriv w K _), Fn_mulL (k_Cc w K), Fn_mulR (isSmoothCompactSupportMatrix_dRm w K _),
      Fn_mulR (k_Cc w K), Fn_entrywiseLeftDeriv w K hm, Fn_dRm w K i (inM_mM _)]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_assoc]
    abel
  simp only [t] at z2
  rw [← sub_eq_zero, Lop, Rop, LeftZeroOrderTerm, RightZeroOrderTerm, Finset.sum_mul, Finset.mul_sum, z2]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [mul_add, add_mul, mul_sub, smul_mul_assoc, neg_mul, mul_neg, mul_smul_comm, mul_assoc, sub_eq_add_neg, neg_smul]
  abel
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
def SmoothMatrixEntries (G : GC N → Matrix X Y ℂ) : Prop := ∀ P Q, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun x => G x P Q
variable {G G' : GC N → Matrix X Y ℂ}
theorem Mf_left_exp_translate (h : SmoothMatrixEntries G) (Z : (SymmetricComplexGL N).g) (x : GC N) : HasEntrywiseDerivAt (fun t => G ((SymmetricComplexGL N).ex Z t * x)) (entrywiseLeftDeriv Z G x) 0 := fun P Q => (h P Q).hL Z x
theorem Mf_right_exp_translate (h : SmoothMatrixEntries G) (Z : (SymmetricComplexGL N).g) (x : GC N) : HasEntrywiseDerivAt (fun t => G (x * (SymmetricComplexGL N).ex Z t)) (dRm Z G x) 0 := fun P Q => (h P Q).hR Z x
theorem dLm_of {Z : (SymmetricComplexGL N).g} {x : GC N} {D : Matrix X Y ℂ} (h : HasEntrywiseDerivAt (fun t => G ((SymmetricComplexGL N).ex Z t * x)) D 0) : entrywiseLeftDeriv Z G x = D :=
  Matrix.ext fun P Q => (h P Q).deriv
theorem dRm_of {Z : (SymmetricComplexGL N).g} {x : GC N} {D : Matrix X Y ℂ} (h : HasEntrywiseDerivAt (fun t => G (x * (SymmetricComplexGL N).ex Z t)) D 0) : dRm Z G x = D :=
  Matrix.ext fun P Q => (h P Q).deriv
theorem SmoothMatrixEntries.mulL (h : SmoothMatrixEntries G) (M : Matrix T X ℂ) : SmoothMatrixEntries fun x => M * G x := fun P Q => by
  simp only [mul_apply]
  exact IsLocallySmoothRestriction.sum _ fun j => (smooth_const_lieGroup _).mul (h j Q)
theorem SmoothMatrixEntries.mulR (h : SmoothMatrixEntries G) (M : Matrix Y T ℂ) : SmoothMatrixEntries fun x => G x * M := fun P Q => by
  simp only [mul_apply]
  exact IsLocallySmoothRestriction.sum _ fun j => (h P j).mul (smooth_const_lieGroup _)
theorem SmoothMatrixEntries.add (h : SmoothMatrixEntries G) (h' : SmoothMatrixEntries G') : SmoothMatrixEntries fun x => G x + G' x := fun P Q => (h P Q).add (h' P Q)
theorem SmoothMatrixEntries.smul {u : GC N → ℂ} (hu : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG u) (h : SmoothMatrixEntries G) : SmoothMatrixEntries fun x => u x • G x := fun P Q => by
  simp only [Matrix.smul_apply, smul_eq_mul]
  exact hu.mul (h P Q)
theorem SmoothMatrixEntries.dL (h : SmoothMatrixEntries G) (Z : (SymmetricComplexGL N).g) : SmoothMatrixEntries (entrywiseLeftDeriv Z G) := fun P Q => (h P Q).dL Z
theorem SmoothMatrixEntries.smoothMatrixEntries_rightDeriv (h : SmoothMatrixEntries G) (Z : (SymmetricComplexGL N).g) : SmoothMatrixEntries (dRm Z G) := fun P Q => (h P Q).smooth_rightLieDerivative Z
theorem dLm_mulL (h : SmoothMatrixEntries G) (M : Matrix T X ℂ) (Z : (SymmetricComplexGL N).g) (x : GC N) : entrywiseLeftDeriv Z (fun y => M * G y) x = M * entrywiseLeftDeriv Z G x :=
  dLm_of (Mf_const_mul M (Mf_left_exp_translate h Z x))
theorem dRm_mulL (h : SmoothMatrixEntries G) (M : Matrix T X ℂ) (Z : (SymmetricComplexGL N).g) (x : GC N) : dRm Z (fun y => M * G y) x = M * dRm Z G x :=
  dRm_of (Mf_const_mul M (Mf_right_exp_translate h Z x))
theorem dLm_mulR (h : SmoothMatrixEntries G) (M : Matrix Y T ℂ) (Z : (SymmetricComplexGL N).g) (x : GC N) : entrywiseLeftDeriv Z (fun y => G y * M) x = entrywiseLeftDeriv Z G x * M :=
  dLm_of (Mf_mul_const M (Mf_left_exp_translate h Z x))
theorem dRm_mulR (h : SmoothMatrixEntries G) (M : Matrix Y T ℂ) (Z : (SymmetricComplexGL N).g) (x : GC N) : dRm Z (fun y => G y * M) x = dRm Z G x * M :=
  dRm_of (Mf_mul_const M (Mf_right_exp_translate h Z x))
theorem dLm_add (h : SmoothMatrixEntries G) (h' : SmoothMatrixEntries G') (Z : (SymmetricComplexGL N).g) (x : GC N) : entrywiseLeftDeriv Z (fun y => G y + G' y) x = entrywiseLeftDeriv Z G x + entrywiseLeftDeriv Z G' x :=
  dLm_of fun P Q => ((Mf_left_exp_translate h Z x P Q).add (Mf_left_exp_translate h' Z x P Q))
theorem dRm_add (h : SmoothMatrixEntries G) (h' : SmoothMatrixEntries G') (Z : (SymmetricComplexGL N).g) (x : GC N) : dRm Z (fun y => G y + G' y) x = dRm Z G x + dRm Z G' x :=
  dRm_of fun P Q => ((Mf_right_exp_translate h Z x P Q).add (Mf_right_exp_translate h' Z x P Q))
theorem dLm_smul {u : GC N → ℂ} (hu : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG u) (h : SmoothMatrixEntries G) (Z : (SymmetricComplexGL N).g) (x : GC N) :
    entrywiseLeftDeriv Z (fun y => u y • G y) x = dL (SymmetricComplexGL N).toLG Z u x • G x + u x • entrywiseLeftDeriv Z G x := dLm_of fun P Q => by
  have := (hu.hL Z x).mul (Mf_left_exp_translate h Z x P Q)
  simp only [(SymmetricComplexGL N).toLG.ex_zero, one_mul] at this
  exact this
theorem dRm_smul {u : GC N → ℂ} (hu : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG u) (h : SmoothMatrixEntries G) (Z : (SymmetricComplexGL N).g) (x : GC N) :
    dRm Z (fun y => u y • G y) x = rightLieDerivative₂ (SymmetricComplexGL N).toLG Z u x • G x + u x • dRm Z G x := dRm_of fun P Q => by
  have := (hu.hR Z x).mul (Mf_right_exp_translate h Z x P Q)
  simp only [(SymmetricComplexGL N).toLG.ex_zero, mul_one] at this
  exact this
def LeftDerivLinear (h : SmoothMatrixEntries G) (x : GC N) : Mx N →ₗ[ℝ] Matrix X Y ℂ where
  toFun Z := entrywiseLeftDeriv (gZ Z) G x
  map_add' A B := Matrix.ext fun P Q => by
    obtain ⟨T, -, e, -⟩ := (h P Q).exT x
    have e1 : ∀ W : Mx N, entrywiseLeftDeriv (gZ W) G x P Q = T (W * (SymmetricComplexGL N).r x) := fun W => e (gZ W)
    rw [Matrix.add_apply, e1, e1, e1, ← map_add, add_mul]
  map_smul' c A := Matrix.ext fun P Q => by
    obtain ⟨T, -, e, -⟩ := (h P Q).exT x
    have e1 : ∀ W : Mx N, entrywiseLeftDeriv (gZ W) G x P Q = T (W * (SymmetricComplexGL N).r x) := fun W => e (gZ W)
    rw [Matrix.smul_apply, RingHom.id_apply, e1, e1, Matrix.smul_mul, map_smul]
def RightDerivLinearMap (h : SmoothMatrixEntries G) (x : GC N) : Mx N →ₗ[ℝ] Matrix X Y ℂ where
  toFun Z := dRm (gZ Z) G x
  map_add' A B := Matrix.ext fun P Q => by
    obtain ⟨T, -, -, e⟩ := (h P Q).exT x
    have e1 : ∀ W : Mx N, dRm (gZ W) G x P Q = T ((SymmetricComplexGL N).r x * W) := fun W => e (gZ W)
    rw [Matrix.add_apply, e1, e1, e1, ← map_add, mul_add]
  map_smul' c A := Matrix.ext fun P Q => by
    obtain ⟨T, -, -, e⟩ := (h P Q).exT x
    have e1 : ∀ W : Mx N, dRm (gZ W) G x P Q = T ((SymmetricComplexGL N).r x * W) := fun W => e (gZ W)
    rw [Matrix.smul_apply, RingHom.id_apply, e1, e1, Matrix.mul_smul, map_smul]
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (I : Finset ℕ) (d : Fin N → ℝ)
def xg (d : Fin N → ℝ) : (SymmetricComplexGL N).g := gZ (xiM d)
def aa (d : Fin N → ℝ) (s : ℝ) : GC N := (SymmetricComplexGL N).ex (xg d) s
def ExpNegConstant (s : ℝ) : CochainMatrix N δ := NormedSpace.exp (s • (-c0 I d w))
def kap (F : GC N → CochainMatrix N δ) (s : ℝ) (y : GC N) : CochainMatrix N δ := ExpNegConstant w I d s * F (aa d s * y)
theorem ip_mM_symm (A B : Mx N) : ip A (mM I B) = ip (mM I A) B := by
  simp only [ip, trace, diag, mul_apply, conjTranspose_apply, mM, of_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  have h' : bk I b = bk I a ↔ bk I a = bk I b := eq_comm
  simp only [h']
  split_ifs <;> simp
theorem mM_idempotent (Y : Mx N) : mM I (mM I Y) = mM I Y := by
  ext a b; simp only [mM, of_apply]; split_ifs <;> rfl
def mMLinearMap : Mx N →ₗ[ℝ] Mx N where
  toFun := mM I
  map_add' A B := by ext a b; simp only [mM, of_apply, Matrix.add_apply]; split_ifs <;> simp
  map_smul' c A := by ext a b; simp only [mM, of_apply, Matrix.smul_apply, RingHom.id_apply]; split_ifs <;> simp
theorem sym_move {T : Type} [NonUnitalNonAssocSemiring T] [Module ℝ T] [IsScalarTower ℝ T T] [SMulCommClass ℝ T T]
    (f h : Mx N →ₗ[ℝ] T) : ∑ i, f (mM I (HermitianBasisMatrix₂ i)) * h (HermitianBasisMatrix₂ i) = ∑ i, f (HermitianBasisMatrix₂ i) * h (mM I (HermitianBasisMatrix₂ i)) := by
  have e : ∀ i : ιP N, mM I (HermitianBasisMatrix₂ i) = ∑ j, ip (HermitianBasisMatrix₂ j) (mM I (HermitianBasisMatrix₂ i)) • HermitianBasisMatrix₂ j := fun i => (sum_ip_smul_Yv_of_hermitian (conjTranspose_mM_of_hermitian (hermitian_conjTranspose_Yv i))).symm
  have s : ∀ i j : ιP N, ip (HermitianBasisMatrix₂ j) (mM I (HermitianBasisMatrix₂ i)) = ip (HermitianBasisMatrix₂ i) (mM I (HermitianBasisMatrix₂ j)) := fun i j => by rw [ip_mM_symm, realTraceInner_comm]
  have l : ∀ i : ιP N, f (mM I (HermitianBasisMatrix₂ i)) * h (HermitianBasisMatrix₂ i) = ∑ j, ip (HermitianBasisMatrix₂ i) (mM I (HermitianBasisMatrix₂ j)) • (f (HermitianBasisMatrix₂ j) * h (HermitianBasisMatrix₂ i)) := fun i => by
    conv_lhs => rw [e i, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_mul_assoc, s]
  have r : ∀ i : ιP N, f (HermitianBasisMatrix₂ i) * h (mM I (HermitianBasisMatrix₂ i)) = ∑ j, ip (HermitianBasisMatrix₂ j) (mM I (HermitianBasisMatrix₂ i)) • (f (HermitianBasisMatrix₂ i) * h (HermitianBasisMatrix₂ j)) := fun i => by
    conv_lhs => rw [e i, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, mul_smul_comm]
  simp only [l, r]
  rw [Finset.sum_comm]
theorem Lop_ev {G : GC N → CochainMatrix N δ} (h : SmoothMatrixEntries G) (m : GC N) :
    ∑ i, e1 i * entrywiseLeftDeriv (gA I i) G m = ∑ i, ev δ (mM I (HermitianBasisMatrix₂ i)) * entrywiseLeftDeriv (gA I i) G m := by
  have := sym_move I (evL (N := N) δ) (LeftDerivLinear h m ∘ₗ mMLinearMap I)
  have e : ∀ i, (LeftDerivLinear h m ∘ₗ mMLinearMap I) (HermitianBasisMatrix₂ i) = entrywiseLeftDeriv (gA I i) G m := fun i => rfl
  have e2 : ∀ i, (LeftDerivLinear h m ∘ₗ mMLinearMap I) (mM I (HermitianBasisMatrix₂ i)) = entrywiseLeftDeriv (gA I i) G m := fun i => by
    show entrywiseLeftDeriv (gZ (mM I (mM I (HermitianBasisMatrix₂ i)))) G m = _
    rw [mM_idempotent]; rfl
  simp only [e, e2] at this
  rw [show (∑ i, e1 i * entrywiseLeftDeriv (gA I i) G m) = ∑ i, (evL (N := N) δ) (HermitianBasisMatrix₂ i) * entrywiseLeftDeriv (gA I i) G m from
    Finset.sum_congr rfl fun i _ => by rw [show evL (N := N) δ (HermitianBasisMatrix₂ i) = ev δ (HermitianBasisMatrix₂ i) from rfl, ev_Y], ← this]
  rfl
theorem xi_comm (hd : ∀ a b, bk I a = bk I b → d a = d b) {x : Mx N} (hx : inM I x) : xiM d * x = x * xiM d := by
  ext a b
  simp only [xiM, diagonal_mul, mul_diagonal]
  by_cases h : bk I a = bk I b
  · rw [hd a b h, mul_comm]
  · rw [hx a b h]; simp
theorem aa_comm_of_inM (hd : ∀ a b, bk I a = bk I b → d a = d b) (s : ℝ) {x : GC N} (hx : inM I x.val) : aa d s * x = x * aa d s := by
  refine Units.ext ?_
  have c : Commute (s • xiM d) x.val := ((show Commute (xiM d) x.val from xi_comm I d hd hx).smul_left s)
  rw [Units.val_mul, Units.val_mul, aa, ex_val]
  exact c.exp_left.eq
theorem xi_M (hd : ∀ a b, bk I a = bk I b → d a = d b) : inM I (xg d).1 := fun a b h => by
  have : a ≠ b := fun e => h (by rw [e])
  show xiM d a b = 0
  simp [xiM, diagonal_apply_ne _ this]
theorem inM_aa_of_blockwise_const (hd : ∀ a b, bk I a = bk I b → d a = d b) (s : ℝ) : inM I (aa d s).val := ex_M (xi_M I d hd) s
theorem EE_commute_of_c0_commute {M : CochainMatrix N δ} (h : c0 I d w * M = M * c0 I d w) (s : ℝ) : ExpNegConstant w I d s * M = M * ExpNegConstant w I d s := by
  have c : Commute (s • (-c0 I d w)) M := (((show Commute (c0 I d w) M from h).neg_left).smul_left s)
  exact c.exp_left.eq
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (I : Finset ℕ) (d : Fin N → ℝ)
def entM (P Q : CochainIndex N δ) : CochainMatrix N δ →L[ℝ] ℂ := ⟨⟨⟨fun X => X P Q, fun _ _ => rfl⟩, fun _ _ => rfl⟩, by
  exact (continuous_apply Q).comp (continuous_apply P)⟩
theorem Mf_EE_deriv (τ : ℝ) : HasEntrywiseDerivAt (ExpNegConstant w I d) (ExpNegConstant w I d τ * -c0 I d w) τ := fun P Q => by
  have h := hasDerivAt_exp_smul_const (𝕂 := ℝ) (-c0 I d w) τ
  exact (entM P Q).hasFDerivAt.comp_hasDerivAt τ h
theorem expNegConstant_zero : ExpNegConstant w I d 0 = 1 := by simp [ExpNegConstant]
theorem Lop_eq {G : GC N → CochainMatrix N δ} (h : SmoothMatrixEntries G) (m : GC N) :
    Lop w I G m = -∑ i, ev δ (mM I (HermitianBasisMatrix₂ i)) * entrywiseLeftDeriv (gA I i) G m + LeftZeroOrderTerm I w * G m := by
  rw [Lop, Finset.sum_neg_distrib, Lop_ev I h]
theorem inM_gA (i : ιP N) : inM I (gA I i).1 := inM_mM _
theorem Xo_mM_eq_zero (Y : Mx N) : CompactPart I (mM I Y) = 0 := by
  ext a b
  simp only [CompactPart, strictBlockLowerPart, mU, mM, of_apply, Matrix.sub_apply, Matrix.zero_apply]
  rcases lt_trichotomy (bk I a) (bk I b) with h | h | h
  · simp [h, h.ne, h.not_gt]
  · simp [h]
  · simp [h, h.ne', h.not_gt]
section fl
variable {F : GC N → CochainMatrix N δ} (hF : SmoothMatrixEntries F) (hd : ∀ a b, bk I a = bk I b → d a = d b)
include hF
theorem smoothMatrixEntries_translate_left (g : GC N) : SmoothMatrixEntries fun y => F (g * y) := fun P Q => (hF P Q).shL g
theorem smoothMatrixEntries_kap (s : ℝ) : SmoothMatrixEntries (kap w I d F s) := (smoothMatrixEntries_translate_left hF _).mulL _
include hd
theorem entrywiseLeftDeriv_kap {Z : (SymmetricComplexGL N).g} (hZ : inM I Z.1) (s : ℝ) (x : GC N) :
    entrywiseLeftDeriv Z (kap w I d F s) x = ExpNegConstant w I d s * entrywiseLeftDeriv Z F (aa d s * x) := by
  refine dLm_of (Mf_const_mul _ ?_)
  have := Mf_left_exp_translate hF Z (aa d s * x)
  have e : (fun t => F (aa d s * ((SymmetricComplexGL N).ex Z t * x))) = fun t => F ((SymmetricComplexGL N).ex Z t * (aa d s * x)) := funext fun t => by
    rw [← mul_assoc, aa_comm_of_inM I d hd s (ex_M hZ t), mul_assoc]
  rw [e]; exact this
omit hd in
theorem dRm_kap (Z : (SymmetricComplexGL N).g) (s : ℝ) (x : GC N) :
    dRm Z (kap w I d F s) x = ExpNegConstant w I d s * dRm Z F (aa d s * x) := by
  refine dRm_of (Mf_const_mul _ ?_)
  have := Mf_right_exp_translate hF Z (aa d s * x)
  have e : (fun t => F (aa d s * (x * (SymmetricComplexGL N).ex Z t))) = fun t => F (aa d s * x * (SymmetricComplexGL N).ex Z t) := funext fun t => by
    rw [mul_assoc]
  rw [e]; exact this
theorem Lop_kap (s : ℝ) (x : GC N) : Lop w I (kap w I d F s) x = ExpNegConstant w I d s * Lop w I F (aa d s * x) := by
  rw [Lop_eq w I (smoothMatrixEntries_kap w I d hF s), Lop_eq w I hF]
  simp only [entrywiseLeftDeriv_kap w I d hF hd (inM_gA I _)]
  have h1 : ∀ i, ev δ (mM I (HermitianBasisMatrix₂ i)) * (ExpNegConstant w I d s * entrywiseLeftDeriv (gA I i) F (aa d s * x)) = ExpNegConstant w I d s * (ev δ (mM I (HermitianBasisMatrix₂ i)) * entrywiseLeftDeriv (gA I i) F (aa d s * x)) := fun i => by
    rw [← mul_assoc, ← mul_assoc, EE_commute_of_c0_commute w I d (c0_ev I d w (conjTranspose_mM_of_hermitian (hermitian_conjTranspose_Yv i)) (Xo_mM_eq_zero I _) hd) s]
  have h2 : LeftZeroOrderTerm I w * kap w I d F s x = ExpNegConstant w I d s * (LeftZeroOrderTerm I w * F (aa d s * x)) := by
    rw [kap, ← mul_assoc, ← mul_assoc, EE_commute_of_c0_commute w I d (c0_comm_CL I d w hd) s]
  simp only [h1, h2, mul_add, ← Finset.mul_sum, mul_neg]
omit hd in
theorem Rop_kap (s : ℝ) (x : GC N) : Rop w I (kap w I d F s) x = ExpNegConstant w I d s * Rop w I F (aa d s * x) := by
  simp only [Rop, dRm_kap w I d hF, mul_add, Finset.mul_sum, mul_neg, mul_assoc]
  rw [show kap w I d F s x = ExpNegConstant w I d s * F (aa d s * x) from rfl, mul_assoc]
theorem kap_star (hst : ∀ m : GC N, inM I m.val → Lop w I F m = Rop w I F m) (s : ℝ) {m : GC N} (hm : inM I m.val) :
    Lop w I (kap w I d F s) m = Rop w I (kap w I d F s) m := by
  rw [Lop_kap w I d hF hd, Rop_kap w I d hF, hst _ (by rw [Units.val_mul]; exact mul_mem_blockLevi (inM_aa_of_blockwise_const I d hd s) hm)]
end fl
section dd
def ContractionCommutator (G : GC N → CochainMatrix N δ) (m : GC N) : CochainMatrix N δ := Lop w I (fun y => io d δ * G y) m + Rop w I (fun y => io d δ * G y) m
theorem mM_xiM_eq_self : mM I (xiM d) = xiM d := by
  ext a b
  by_cases h : a = b
  · subst h; simp [mM]
  · simp [mM, xiM, diagonal_apply_ne _ h]
theorem sum_dir {G : GC N → CochainMatrix N δ} (h : SmoothMatrixEntries G) (m : GC N) : ∑ i, (cf (xiM d) i : ℂ) • entrywiseLeftDeriv (gA I i) G m = entrywiseLeftDeriv (xg d) G m := by
  have e := map_sum (LeftDerivLinear h m ∘ₗ mMLinearMap I) (fun i => cf (xiM d) i • HermitianBasisMatrix₂ i) Finset.univ
  rw [xi_exp] at e
  simp only [map_smul] at e
  have e2 : (LeftDerivLinear h m ∘ₗ mMLinearMap I) (xiM d) = entrywiseLeftDeriv (xg d) G m := by
    show entrywiseLeftDeriv (gZ (mM I (xiM d))) G m = _
    rw [mM_xiM_eq_self]; rfl
  rw [← e2, e]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.coe_smul]; rfl
theorem contractionCommutator_eq {G : GC N → CochainMatrix N δ} (h : SmoothMatrixEntries G) (m : GC N) :
    ContractionCommutator w I d G m = -entrywiseLeftDeriv (xg d) G m + c0 I d w * G m - io d δ * Lop w I G m + io d δ * Rop w I G m := by
  have e1 : Lop w I (fun y => io d δ * G y) m + io d δ * Lop w I G m = -entrywiseLeftDeriv (xg d) G m + c0 I d w * G m := by
    simp only [Lop, dLm_mulL h, mul_add, Finset.mul_sum, mul_neg]
    rw [show ∀ a b c e : CochainMatrix N δ, a + b + (c + e) = (a + c) + (b + e) from fun a b c e => by abel, ← Finset.sum_add_distrib]
    have e2 : ∀ i, -(e1 i * (io d δ * entrywiseLeftDeriv (gA I i) G m)) + -(io d δ * (e1 i * entrywiseLeftDeriv (gA I i) G m)) = -((cf (xiM d) i : ℂ) • entrywiseLeftDeriv (gA I i) G m) := fun i => by
      rw [← neg_add, ← mul_assoc, ← mul_assoc, ← add_mul, e1_anticommutator_io, smul_mul_assoc, one_mul]
    rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_neg_distrib, sum_dir I d h, ← mul_assoc, ← mul_assoc, ← add_mul, CL_anticommutator_io]
  have e3 : Rop w I (fun y => io d δ * G y) m = io d δ * Rop w I G m := by
    simp only [Rop, dRm_mulL h, mul_add, Finset.mul_sum, mul_neg, mul_assoc]
  rw [ContractionCommutator, e3, ← e1]; abel
end dd
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
section ii
variable {X Y T : Type} [Fintype X] [Fintype Y] [Fintype T]
def EntrywiseIntervalIntegral (α β : ℝ) (H : ℝ → Matrix X Y ℂ) : Matrix X Y ℂ := of fun P Q => ∫ s in α..β, H s P Q
def HasContinuousEntries₂ (H : ℝ → Matrix X Y ℂ) : Prop := ∀ P Q, Continuous fun s => H s P Q
variable {H H' : ℝ → Matrix X Y ℂ} {α β : ℝ}
theorem HasContinuousEntries₂.ii (h : HasContinuousEntries₂ H) (P Q) : IntervalIntegrable (fun s => H s P Q) volume α β := (h P Q).intervalIntegrable _ _
theorem HasContinuousEntries₂.mulL (h : HasContinuousEntries₂ H) (M : Matrix T X ℂ) : HasContinuousEntries₂ fun s => M * H s := fun P Q => by
  simp only [mul_apply]; exact continuous_finset_sum _ fun j _ => continuous_const.mul (h j Q)
theorem HasContinuousEntries₂.mulR (h : HasContinuousEntries₂ H) (M : Matrix Y T ℂ) : HasContinuousEntries₂ fun s => H s * M := fun P Q => by
  simp only [mul_apply]; exact continuous_finset_sum _ fun j _ => (h P j).mul continuous_const
theorem HasContinuousEntries₂.add (h : HasContinuousEntries₂ H) (h' : HasContinuousEntries₂ H') : HasContinuousEntries₂ fun s => H s + H' s := fun P Q => (h P Q).add (h' P Q)
theorem HasContinuousEntries₂.neg (h : HasContinuousEntries₂ H) : HasContinuousEntries₂ fun s => -H s := fun P Q => (h P Q).neg
theorem HasContinuousEntries₂.mul {K : ℝ → Matrix Y T ℂ} (h : HasContinuousEntries₂ H) (h' : HasContinuousEntries₂ K) : HasContinuousEntries₂ fun s => H s * K s := fun P Q => by
  simp only [mul_apply]; exact continuous_finset_sum _ fun j _ => (h P j).mul (h' j Q)
theorem HasContinuousEntries₂.sum {J : Type} (u : Finset J) {K : J → ℝ → Matrix X Y ℂ} (h : ∀ j, HasContinuousEntries₂ (K j)) : HasContinuousEntries₂ fun s => ∑ j ∈ u, K j s := fun P Q => by
  simp only [Matrix.sum_apply]; exact continuous_finset_sum _ fun j _ => h j P Q
theorem II_const_mul (h : HasContinuousEntries₂ H) (M : Matrix T X ℂ) : EntrywiseIntervalIntegral α β (fun s => M * H s) = M * EntrywiseIntervalIntegral α β H := by
  ext P Q
  simp only [EntrywiseIntervalIntegral, of_apply, mul_apply]
  rw [intervalIntegral.integral_finset_sum fun j _ => (h.ii j Q).const_mul _]
  exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_const_mul _ _
theorem II_mul_const (h : HasContinuousEntries₂ H) (M : Matrix Y T ℂ) : EntrywiseIntervalIntegral α β (fun s => H s * M) = EntrywiseIntervalIntegral α β H * M := by
  ext P Q
  simp only [EntrywiseIntervalIntegral, of_apply, mul_apply]
  rw [intervalIntegral.integral_finset_sum fun j _ => (h.ii P j).mul_const _]
  exact Finset.sum_congr rfl fun j _ => intervalIntegral.integral_mul_const _ _
theorem entrywiseIntervalIntegral_add (h : HasContinuousEntries₂ H) (h' : HasContinuousEntries₂ H') : EntrywiseIntervalIntegral α β (fun s => H s + H' s) = EntrywiseIntervalIntegral α β H + EntrywiseIntervalIntegral α β H' := by
  ext P Q
  simp only [EntrywiseIntervalIntegral, of_apply, Matrix.add_apply]
  exact intervalIntegral.integral_add (h.ii P Q) (h'.ii P Q)
theorem II_neg_eq_neg : EntrywiseIntervalIntegral α β (fun s => -H s) = -EntrywiseIntervalIntegral α β H := by
  ext P Q
  simp only [EntrywiseIntervalIntegral, of_apply, Matrix.neg_apply]
  exact intervalIntegral.integral_neg
theorem entrywiseIntervalIntegral_sum {J : Type} (u : Finset J) {K : J → ℝ → Matrix X Y ℂ} (h : ∀ j, HasContinuousEntries₂ (K j)) :
    EntrywiseIntervalIntegral α β (fun s => ∑ j ∈ u, K j s) = ∑ j ∈ u, EntrywiseIntervalIntegral α β (K j) := by
  ext P Q
  simp only [EntrywiseIntervalIntegral, of_apply, Matrix.sum_apply]
  exact intervalIntegral.integral_finset_sum fun j _ => (h j).ii P Q
theorem II_deriv_eq_sub {D : ℝ → Matrix X Y ℂ} (h : ∀ τ, HasEntrywiseDerivAt H (D τ) τ) (hD : HasContinuousEntries₂ D) : EntrywiseIntervalIntegral α β D = H β - H α := by
  ext P Q
  simp only [EntrywiseIntervalIntegral, of_apply, Matrix.sub_apply]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => h τ P Q) (hD.ii P Q)
end ii
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (I : Finset ℕ) (d : Fin N → ℝ)
variable {F : GC N → CochainMatrix N δ} (hF : SmoothMatrixEntries F)
theorem Cts_EE : HasContinuousEntries₂ (ExpNegConstant w I d) := fun P Q => continuous_iff_continuousAt.2 fun τ => (Mf_EE_deriv w I d τ P Q).continuousAt
theorem continuous_aa : Continuous (aa d : ℝ → GC N) := continuous_ex₂ _
include hF
theorem hasContinuousEntries_aa_mul (y : GC N) : HasContinuousEntries₂ fun s => F (aa d s * y) := fun P Q =>
  (hF P Q).cont.comp (continuous_aa d |>.mul continuous_const)
theorem Cts_kap_apply (y : GC N) : HasContinuousEntries₂ fun s => kap w I d F s y := (Cts_EE w I d).mul (hasContinuousEntries_aa_mul d hF y)
theorem Mf_aa_mul (m : GC N) (τ : ℝ) : HasEntrywiseDerivAt (fun s => F (aa d s * m)) (entrywiseLeftDeriv (xg d) F (aa d τ * m)) τ := fun P Q => by
  have h1 := Mf_left_exp_translate hF (xg d) (aa d τ * m) P Q
  have h2 : HasDerivAt (fun s => F ((SymmetricComplexGL N).ex (xg d) (s - τ) * (aa d τ * m)) P Q) (entrywiseLeftDeriv (xg d) F (aa d τ * m) P Q) τ :=
    HasDerivAt.comp_sub_const τ τ (by simpa using h1)
  refine h2.congr_of_eventuallyEq (.of_forall fun s => ?_)
  show F (aa d s * m) P Q = F ((SymmetricComplexGL N).ex (xg d) (s - τ) * (aa d τ * m)) P Q
  rw [← mul_assoc, aa, aa, ← (SymmetricComplexGL N).toLG.ex_add, sub_add_cancel]
variable (hd : ∀ a b, bk I a = bk I b → d a = d b)
include hd
theorem kap_der (m : GC N) (τ : ℝ) : HasEntrywiseDerivAt (fun s => kap w I d F s m) (entrywiseLeftDeriv (xg d) (kap w I d F τ) m - c0 I d w * kap w I d F τ m) τ := by
  have := HasEntrywiseDerivAt.mul (Mf_EE_deriv w I d τ) (Mf_aa_mul d hF m τ)
  intro P Q
  refine (this P Q).congr_deriv ?_
  rw [entrywiseLeftDeriv_kap w I d hF hd (xi_M I d hd), kap, ← mul_assoc (c0 I d w), (EE_commute_of_c0_commute w I d (M := c0 I d w) rfl τ).symm]
  simp only [mul_neg, neg_mul, mul_assoc, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
  ring
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (I : Finset ℕ) (d : Fin N → ℝ)
variable {F : GC N → CochainMatrix N δ} (hF : SmoothMatrixEntries F) (hd : ∀ a b, bk I a = bk I b → d a = d b) (hI : ParametricIntegralSmooth) {α β : ℝ} (hab : α ≤ β)
def KernelIntervalIntegral (F : GC N → CochainMatrix N δ) (α β : ℝ) (y : GC N) : CochainMatrix N δ := EntrywiseIntervalIntegral α β fun s => kap w I d F s y
include hF
theorem cE (P R) : Continuous fun s => ExpNegConstant w I d s P R := Cts_EE w I d P R
theorem Ak_apply_eq_sum_integral (y : GC N) (P Q) : KernelIntervalIntegral w I d F α β y P Q = ∑ R, ∫ s in α..β, ExpNegConstant w I d s P R * F ((SymmetricComplexGL N).ex (xg d) s * y) R Q := by
  simp only [KernelIntervalIntegral, EntrywiseIntervalIntegral, of_apply, kap, mul_apply]
  refine intervalIntegral.integral_finsetSum fun R _ => ?_
  exact ((cE w I d hF P R).mul (hasContinuousEntries_aa_mul d hF y R Q)).intervalIntegrable _ _
include hI hab
theorem smoothMatrixEntries_Ak : SmoothMatrixEntries (KernelIntervalIntegral w I d F α β) := fun P Q => by
  have e : (fun y => KernelIntervalIntegral w I d F α β y P Q) = fun y => ∑ R, ∫ s in α..β, ExpNegConstant w I d s P R * F ((SymmetricComplexGL N).ex (xg d) s * y) R Q :=
    funext fun y => Ak_apply_eq_sum_integral w I d hF y P Q
  rw [e]
  exact IsLocallySmoothRestriction.sum _ fun R => (hI N (xg d) _ _ α β (hF R Q) (cE w I d hF P R) hab).1
theorem dRm_Ak_eq_II (Z : (SymmetricComplexGL N).g) (y : GC N) : dRm Z (KernelIntervalIntegral w I d F α β) y = EntrywiseIntervalIntegral α β fun s => dRm Z (kap w I d F s) y := by
  ext P Q
  have e : (fun y => KernelIntervalIntegral w I d F α β y P Q) = fun y => ∑ R, ∫ s in α..β, ExpNegConstant w I d s P R * F ((SymmetricComplexGL N).ex (xg d) s * y) R Q :=
    funext fun y => Ak_apply_eq_sum_integral w I d hF y P Q
  have h : ∀ R, HasDerivAt (fun t => ∫ s in α..β, ExpNegConstant w I d s P R * F ((SymmetricComplexGL N).ex (xg d) s * (y * (SymmetricComplexGL N).ex Z t)) R Q)
      (∫ s in α..β, ExpNegConstant w I d s P R * rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (fun x => F x R Q) ((SymmetricComplexGL N).ex (xg d) s * y)) 0 := fun R => by
    have t := hI N (xg d) _ _ α β (hF R Q) (cE w I d hF P R) hab
    rw [← t.2.2 Z y]
    exact t.1.hR Z y
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun R _ => h R
  show deriv (fun t => KernelIntervalIntegral w I d F α β (y * (SymmetricComplexGL N).ex Z t) P Q) 0 = _
  simp only [Ak_apply_eq_sum_integral w I d hF]
  rw [h2.deriv]
  simp only [EntrywiseIntervalIntegral, of_apply, dRm_kap w I d hF, mul_apply]
  have i : ∀ R, IntervalIntegrable (fun s => ExpNegConstant w I d s P R * dRm Z F (aa d s * y) R Q) volume α β := fun R =>
    ((cE w I d hF P R).mul (hasContinuousEntries_aa_mul d (hF.smoothMatrixEntries_rightDeriv Z) y R Q)).intervalIntegrable _ _
  exact (intervalIntegral.integral_finsetSum fun R _ => i R).symm
include hd
theorem dLm_Ak_eq_II {Z : (SymmetricComplexGL N).g} (hZ : inM I Z.1) (y : GC N) : entrywiseLeftDeriv Z (KernelIntervalIntegral w I d F α β) y = EntrywiseIntervalIntegral α β fun s => entrywiseLeftDeriv Z (kap w I d F s) y := by
  ext P Q
  have sh : ∀ s R, dL (SymmetricComplexGL N).toLG Z (fun x => F ((SymmetricComplexGL N).ex (xg d) s * x) R Q) y = dL (SymmetricComplexGL N).toLG Z (fun x => F x R Q) ((SymmetricComplexGL N).ex (xg d) s * y) := fun s R => by
    simp only [dL]
    congr 1; funext t; congr 1
    show aa d s * ((SymmetricComplexGL N).ex Z t * y) = (SymmetricComplexGL N).ex Z t * (aa d s * y)
    rw [← mul_assoc, aa_comm_of_inM I d hd s (ex_M hZ t), mul_assoc]
  have h : ∀ R, HasDerivAt (fun t => ∫ s in α..β, ExpNegConstant w I d s P R * F ((SymmetricComplexGL N).ex (xg d) s * ((SymmetricComplexGL N).ex Z t * y)) R Q)
      (∫ s in α..β, ExpNegConstant w I d s P R * dL (SymmetricComplexGL N).toLG Z (fun x => F x R Q) ((SymmetricComplexGL N).ex (xg d) s * y)) 0 := fun R => by
    have t := hI N (xg d) _ _ α β (hF R Q) (cE w I d hF P R) hab
    simp only [← sh]
    rw [← t.2.1 Z y]
    exact t.1.hL Z y
  have h2 := HasDerivAt.fun_sum (u := Finset.univ) fun R _ => h R
  show deriv (fun t => KernelIntervalIntegral w I d F α β ((SymmetricComplexGL N).ex Z t * y) P Q) 0 = _
  simp only [Ak_apply_eq_sum_integral w I d hF]
  rw [h2.deriv]
  simp only [EntrywiseIntervalIntegral, of_apply, entrywiseLeftDeriv_kap w I d hF hd hZ, mul_apply]
  have i : ∀ R, IntervalIntegrable (fun s => ExpNegConstant w I d s P R * entrywiseLeftDeriv Z F (aa d s * y) R Q) volume α β := fun R =>
    ((cE w I d hF P R).mul (hasContinuousEntries_aa_mul d (hF.dL Z) y R Q)).intervalIntegrable _ _
  exact (intervalIntegral.integral_finsetSum fun R _ => i R).symm
theorem Lop_kernelL1Norm (y : GC N) : Lop w I (KernelIntervalIntegral w I d F α β) y = EntrywiseIntervalIntegral α β fun s => Lop w I (kap w I d F s) y := by
  have c1 : ∀ i, HasContinuousEntries₂ fun s => entrywiseLeftDeriv (gA I i) (kap w I d F s) y := fun i => by
    simp only [entrywiseLeftDeriv_kap w I d hF hd (inM_gA I i)]
    exact (Cts_EE w I d).mul (hasContinuousEntries_aa_mul d (hF.dL _) y)
  have c2 := Cts_kap_apply w I d hF y
  simp only [Lop]
  rw [entrywiseIntervalIntegral_add (HasContinuousEntries₂.sum _ fun i => (((c1 i).mulL _).neg)) (c2.mulL _), entrywiseIntervalIntegral_sum _ fun i => (((c1 i).mulL _).neg), II_const_mul c2]
  simp only [II_neg_eq_neg, II_const_mul (c1 _), dLm_Ak_eq_II w I d hF hd hI hab (inM_gA I _)]
  rfl
omit hd in
theorem Rop_kernelL1Norm (y : GC N) : Rop w I (KernelIntervalIntegral w I d F α β) y = EntrywiseIntervalIntegral α β fun s => Rop w I (kap w I d F s) y := by
  have c1 : ∀ i, HasContinuousEntries₂ fun s => dRm (gA I i) (kap w I d F s) y := fun i => by
    simp only [dRm_kap w I d hF]
    exact (Cts_EE w I d).mul (hasContinuousEntries_aa_mul d (hF.smoothMatrixEntries_rightDeriv _) y)
  have c2 := Cts_kap_apply w I d hF y
  simp only [Rop]
  rw [entrywiseIntervalIntegral_add (HasContinuousEntries₂.sum _ fun i => (((c1 i).mulR _).neg)) (c2.mulR _), entrywiseIntervalIntegral_sum _ fun i => (((c1 i).mulR _).neg), II_mul_const c2]
  simp only [II_neg_eq_neg, II_mul_const (c1 _), dRm_Ak_eq_II w I d hF hI hab]
  rfl
theorem Dd_Ak_eq_kap_sub_kap (hst : ∀ m : GC N, inM I m.val → Lop w I F m = Rop w I F m) {m : GC N} (hm : inM I m.val) :
    ContractionCommutator w I d (KernelIntervalIntegral w I d F α β) m = kap w I d F α m - kap w I d F β m := by
  have hA := smoothMatrixEntries_Ak w I d hF hI hab
  have c1 : HasContinuousEntries₂ fun s => entrywiseLeftDeriv (xg d) (kap w I d F s) m := by
    simp only [entrywiseLeftDeriv_kap w I d hF hd (xi_M I d hd)]
    exact (Cts_EE w I d).mul (hasContinuousEntries_aa_mul d (hF.dL _) m)
  have c2 := Cts_kap_apply w I d hF m
  have e1 : Lop w I (KernelIntervalIntegral w I d F α β) m = Rop w I (KernelIntervalIntegral w I d F α β) m := by
    rw [Lop_kernelL1Norm w I d hF hd hI hab, Rop_kernelL1Norm w I d hF hI hab]
    congr 1; funext s
    exact kap_star w I d hF hd hst s hm
  have e2 : EntrywiseIntervalIntegral α β (fun s => entrywiseLeftDeriv (xg d) (kap w I d F s) m + -(c0 I d w * kap w I d F s m)) = kap w I d F β m - kap w I d F α m := by
    refine II_deriv_eq_sub (H := fun s => kap w I d F s m) (fun τ P Q => ?_) (c1.add (c2.mulL _).neg)
    have := kap_der w I d hF hd m τ P Q
    rw [sub_eq_add_neg] at this
    exact this
  rw [entrywiseIntervalIntegral_add c1 (c2.mulL _).neg, II_neg_eq_neg, II_const_mul c2, ← dLm_Ak_eq_II w I d hF hd hI hab (xi_M I d hd)] at e2
  rw [contractionCommutator_eq w I d hA, e1]
  have e3 : c0 I d w * KernelIntervalIntegral w I d F α β m = c0 I d w * EntrywiseIntervalIntegral α β fun s => kap w I d F s m := rfl
  have e4 : kap w I d F α m - kap w I d F β m = -(kap w I d F β m - kap w I d F α m) := by abel
  rw [e3, e4, ← e2]; abel
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (I : Finset ℕ) (d : Fin N → ℝ)
def eps' (δ : Type) [Fintype δ] [DecidableEq δ] (l : ιP N → ℂ) : CochainMatrix N δ := ∑ i, l i • e1 i
section leib
variable {u : GC N → ℂ} (hu : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG u) {H : GC N → CochainMatrix N δ} (hH : SmoothMatrixEntries H) {c : ℂ} {l : ιP N → ℂ} {m : GC N}
  (h1 : ∀ i, dL (SymmetricComplexGL N).toLG (gA I i) u m = c * l i) (h2 : ∀ i, rightLieDerivative₂ (SymmetricComplexGL N).toLG (gA I i) u m = c * l i)
include hu hH h1
theorem Lop_u : Lop w I (fun y => u y • H y) m = u m • Lop w I H m - c • (eps' δ l * H m) := by
  simp only [Lop, dLm_smul hu hH, h1, mul_add, smul_add, Finset.smul_sum, mul_smul_comm, eps', Finset.sum_mul, smul_mul_assoc,
    smul_neg, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp only [smul_smul]
  abel
omit h1
include h2
theorem Rop_u : Rop w I (fun y => u y • H y) m = u m • Rop w I H m - c • (H m * eps' δ l) := by
  simp only [Rop, dRm_smul hu hH, h2, add_mul, smul_add, Finset.smul_sum, mul_smul_comm, eps', Finset.mul_sum, smul_mul_assoc,
    smul_neg, neg_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp only [smul_smul]
  abel
end leib
theorem Lop_add {G G' : GC N → CochainMatrix N δ} (h : SmoothMatrixEntries G) (h' : SmoothMatrixEntries G') (m : GC N) :
    Lop w I (fun y => G y + G' y) m = Lop w I G m + Lop w I G' m := by
  simp only [Lop, dLm_add h h', mul_add, neg_add, Finset.sum_add_distrib]; abel
theorem Rop_add {G G' : GC N → CochainMatrix N δ} (h : SmoothMatrixEntries G) (h' : SmoothMatrixEntries G') (m : GC N) :
    Rop w I (fun y => G y + G' y) m = Rop w I G m + Rop w I G' m := by
  simp only [Rop, dRm_add h h', add_mul, neg_add, Finset.sum_add_distrib]; abel
theorem contractionCommutator_add {G G' : GC N → CochainMatrix N δ} (h : SmoothMatrixEntries G) (h' : SmoothMatrixEntries G') (m : GC N) :
    ContractionCommutator w I d (fun y => G y + G' y) m = ContractionCommutator w I d G m + ContractionCommutator w I d G' m := by
  simp only [ContractionCommutator, mul_add]
  rw [Lop_add w I (h.mulL _) (h'.mulL _), Rop_add w I (h.mulL _) (h'.mulL _)]; abel
theorem Dd_smul_fun_leibniz {u : GC N → ℂ} (hu : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG u) {G : GC N → CochainMatrix N δ} (hG : SmoothMatrixEntries G) {c : ℂ} {l : ιP N → ℂ} {m : GC N}
    (h1 : ∀ i, dL (SymmetricComplexGL N).toLG (gA I i) u m = c * l i) (h2 : ∀ i, rightLieDerivative₂ (SymmetricComplexGL N).toLG (gA I i) u m = c * l i) :
    ContractionCommutator w I d (fun y => u y • G y) m = u m • ContractionCommutator w I d G m - c • (eps' δ l * (io d δ * G m) + io d δ * G m * eps' δ l) := by
  have e : (fun y => io d δ * (u y • G y)) = fun y => u y • (io d δ * G y) := funext fun y => by rw [mul_smul_comm]
  simp only [ContractionCommutator, e]
  rw [Lop_u w I hu (hG.mulL _) h1, Rop_u w I hu (hG.mulL _) h2, smul_add, smul_add]; abel
def eta (F : GC N → CochainMatrix N δ) (S : ℝ) (u : GC N → ℂ) (y : GC N) : CochainMatrix N δ :=
  u y • KernelIntervalIntegral w I d F 0 S y + (u y - 1) • KernelIntervalIntegral w I d F (-S) 0 y
variable {F : GC N → CochainMatrix N δ} (hF : SmoothMatrixEntries F) (hd : ∀ a b, bk I a = bk I b → d a = d b) (hI : ParametricIntegralSmooth)
include hF hd hI
theorem eta_id (hst : ∀ m : GC N, inM I m.val → Lop w I F m = Rop w I F m) {S : ℝ} (hS : 0 ≤ S)
    {u : GC N → ℂ} (hu : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG u) {c : ℂ} {l : ιP N → ℂ} {m : GC N} (hm : inM I m.val)
    (h1 : ∀ i, dL (SymmetricComplexGL N).toLG (gA I i) u m = c * l i) (h2 : ∀ i, rightLieDerivative₂ (SymmetricComplexGL N).toLG (gA I i) u m = c * l i)
    (z1 : u m • kap w I d F S m = 0) (z2 : (u m - 1) • kap w I d F (-S) m = 0) :
    F m = ContractionCommutator w I d (eta w I d F S u) m + c • (eps' δ l * (io d δ * (KernelIntervalIntegral w I d F 0 S m + KernelIntervalIntegral w I d F (-S) 0 m)) +
      io d δ * (KernelIntervalIntegral w I d F 0 S m + KernelIntervalIntegral w I d F (-S) 0 m) * eps' δ l) := by
  have hA := smoothMatrixEntries_Ak w I d hF hI hS
  have hB := smoothMatrixEntries_Ak w I d hF hI (α := -S) (β := 0) (by linarith)
  have hv : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun y => u y - 1 := hu.sub (smooth_const_lieGroup 1)
  have g1 : ∀ i, dL (SymmetricComplexGL N).toLG (gA I i) (fun y => u y - 1) m = c * l i := fun i => by
    rw [← h1]
    have := ((hu.hL (gA I i) m).sub_const 1).deriv
    exact this
  have g2 : ∀ i, rightLieDerivative₂ (SymmetricComplexGL N).toLG (gA I i) (fun y => u y - 1) m = c * l i := fun i => by
    rw [← h2]
    have := ((hu.hR (gA I i) m).sub_const 1).deriv
    exact this
  have e0 : kap w I d F 0 m = F m := by simp [kap, expNegConstant_zero, aa, (SymmetricComplexGL N).toLG.ex_zero]
  have dA := Dd_Ak_eq_kap_sub_kap w I d hF hd hI hS hst hm
  have dB := Dd_Ak_eq_kap_sub_kap w I d hF hd hI (α := -S) (β := 0) (by linarith) hst hm
  rw [e0] at dA dB
  show _ = ContractionCommutator w I d (fun y => u y • KernelIntervalIntegral w I d F 0 S y + (u y - 1) • KernelIntervalIntegral w I d F (-S) 0 y) m + _
  rw [contractionCommutator_add w I d (SmoothMatrixEntries.smul hu hA) (SmoothMatrixEntries.smul hv hB), Dd_smul_fun_leibniz w I d hu hA h1 h2, Dd_smul_fun_leibniz w I d hv hB g1 g2, dA, dB]
  simp only [smul_sub, sub_smul, one_smul, z1, mul_add, add_mul, smul_add]
  rw [show (u m • kap w I d F (-S) m - kap w I d F (-S) m) = 0 by
    have := z2; rwa [sub_smul, one_smul] at this]
  abel
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {I : Finset ℕ}
abbrev rv (V : Mx N) : Mx N := GroupConjMatrix (AntidiagonalPermGL N) V
theorem reverseMatrix_involutive (V : Mx N) : rv (rv V) = V := by
  ext a b; simp [rv, Cg_J_ap]
theorem conjTranspose_rv_of_hermitian {V : Mx N} (h : Vᴴ = V) : (rv V)ᴴ = rv V := Cg_herm twistElement_mem_maximalCompact h
def phi (B : GC N → CochainMatrix N δ) (V : Mx N) (y : GC N) : ℂ := (TwistedTraceOperator w * ev δ V * B y).trace
theorem smooth_trace_const_mul {G : GC N → CochainMatrix N δ} (h : SmoothMatrixEntries G) (C : CochainMatrix N δ) : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun y => (C * G y).trace := by
  have : (fun y => (C * G y).trace) = fun y => ∑ a, ∑ b, C a b * G y b a := funext fun y => by
    simp only [trace, diag, mul_apply]
  rw [this]
  exact IsLocallySmoothRestriction.sum _ fun a => IsLocallySmoothRestriction.sum _ fun b => (smooth_const_lieGroup _).mul (h b a)
theorem hasDerivAt_trace_const_mul {f : ℝ → CochainMatrix N δ} {D : CochainMatrix N δ} (h : HasEntrywiseDerivAt f D 0) (C : CochainMatrix N δ) : HasDerivAt (fun t => (C * f t).trace) (C * D).trace 0 := by
  simp only [trace, diag, mul_apply]
  exact HasDerivAt.fun_sum fun a _ => HasDerivAt.fun_sum fun b _ => (h b a).const_mul _
theorem dL_trace_const_mul {G : GC N → CochainMatrix N δ} (h : SmoothMatrixEntries G) (C : CochainMatrix N δ) (Z : (SymmetricComplexGL N).g) (x : GC N) :
    dL (SymmetricComplexGL N).toLG Z (fun y => (C * G y).trace) x = (C * entrywiseLeftDeriv Z G x).trace := (hasDerivAt_trace_const_mul (Mf_left_exp_translate h Z x) C).deriv
theorem dR_trace_const_mul {G : GC N → CochainMatrix N δ} (h : SmoothMatrixEntries G) (C : CochainMatrix N δ) (Z : (SymmetricComplexGL N).g) (x : GC N) :
    rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (fun y => (C * G y).trace) x = (C * dRm Z G x).trace := (hasDerivAt_trace_const_mul (Mf_right_exp_translate h Z x) C).deriv
theorem e1_mul_twistedTraceOperator (i : ιP N) : e1 i * TwistedTraceOperator w = TwistedTraceOperator w * ev δ (rv (HermitianBasisMatrix₂ i)) := by
  rw [IJ_mul_ev w (conjTranspose_rv_of_hermitian (hermitian_conjTranspose_Yv i)), show GroupConjMatrix (AntidiagonalPermGL N) (rv (HermitianBasisMatrix₂ i)) = HermitianBasisMatrix₂ i from reverseMatrix_involutive _, ev_Y]
theorem tr_LR (hI : IsThetaStableBreakSet N I) {B : GC N → CochainMatrix N δ} (hB : SmoothMatrixEntries B) (m : GC N) :
    (TwistedTraceOperator w * (Lop w I B m + Rop w I B m)).trace =
      -∑ i, (dL (SymmetricComplexGL N).toLG (gA I i) (phi w B (HermitianBasisMatrix₂ i)) m + rightLieDerivative₂ (SymmetricComplexGL N).toLG (gA I i) (phi w B (rv (HermitianBasisMatrix₂ i))) m) := by
  have a : ∀ i, (TwistedTraceOperator w * (e1 i * entrywiseLeftDeriv (gA I i) B m)).trace = dL (SymmetricComplexGL N).toLG (gA I i) (phi w B (HermitianBasisMatrix₂ i)) m := fun i => by
    rw [show phi w B (HermitianBasisMatrix₂ i) = fun y => (TwistedTraceOperator w * ev δ (HermitianBasisMatrix₂ i) * B y).trace from rfl, dL_trace_const_mul hB, ev_Y, mul_assoc]
  have b : ∀ i, (TwistedTraceOperator w * (dRm (gA I i) B m * e1 i)).trace = rightLieDerivative₂ (SymmetricComplexGL N).toLG (gA I i) (phi w B (rv (HermitianBasisMatrix₂ i))) m := fun i => by
    rw [show phi w B (rv (HermitianBasisMatrix₂ i)) = fun y => (TwistedTraceOperator w * ev δ (rv (HermitianBasisMatrix₂ i)) * B y).trace from rfl, dR_trace_const_mul hB, ← e1_mul_twistedTraceOperator, ← mul_assoc,
      trace_mul_comm, mul_assoc]
  have z := tr_zero w hI (B m)
  simp only [Lop, Rop, mul_add, trace_add, Finset.mul_sum, mul_neg, trace_neg, trace_sum, a, b, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  linear_combination z
theorem tr_anti {e B : CochainMatrix N δ} (h : TwistedTraceOperator w * e = -(e * TwistedTraceOperator w)) : (TwistedTraceOperator w * (e * B + B * e)).trace = 0 := by
  have : (TwistedTraceOperator w * (B * e)).trace = (e * TwistedTraceOperator w * B).trace := by
    rw [← mul_assoc, trace_mul_comm, ← mul_assoc]
  rw [mul_add, trace_add, this, ← mul_assoc, h]
  simp
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {I : Finset ℕ}
theorem twJ_Y_eq_dL_add_dR {f : GC N → ℂ} (h : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f) (i : ιP N) (m : GC N) :
    twJ ((SymmetricComplexGL N).Y i) f m = dL (SymmetricComplexGL N).toLG (gZ (rv (HermitianBasisMatrix₂ i))) f m + rightLieDerivative₂ (SymmetricComplexGL N).toLG ((SymmetricComplexGL N).Y i) f m := by
  obtain ⟨T, h1, h2, h3⟩ := h.exT m
  have e : ∀ t, (thJ ((SymmetricComplexGL N).ex ((SymmetricComplexGL N).Y i) t))⁻¹ = (SymmetricComplexGL N).ex (gZ (rv (HermitianBasisMatrix₂ i))) t := fun t => by
    rw [ChainKernelIdentities.inv_theta_exp_eq_antidiagonalPermGL_conj, ← ex_conj, ChainKernelIdentities.twistElement_inv]; rfl
  have c : HasDerivAt (fun t => (SymmetricComplexGL N).r ((SymmetricComplexGL N).ex (gZ (rv (HermitianBasisMatrix₂ i))) t * m * (SymmetricComplexGL N).ex ((SymmetricComplexGL N).Y i) t))
      ((gZ (rv (HermitianBasisMatrix₂ i))).1 * (SymmetricComplexGL N).r m + (SymmetricComplexGL N).r m * ((SymmetricComplexGL N).Y i).1) 0 := by
    simp only [map_mul]
    refine ((((SymmetricComplexGL N).toLG.ex_d (gZ (rv (HermitianBasisMatrix₂ i))) 0).mul_const ((SymmetricComplexGL N).r m)).mul ((SymmetricComplexGL N).toLG.ex_d ((SymmetricComplexGL N).Y i) 0)).congr_deriv ?_
    simp [(SymmetricComplexGL N).toLG.ex_zero]
  have d := h1 (fun t => (SymmetricComplexGL N).ex (gZ (rv (HermitianBasisMatrix₂ i))) t * m * (SymmetricComplexGL N).ex ((SymmetricComplexGL N).Y i) t) _ 0 (by simp [(SymmetricComplexGL N).toLG.ex_zero]) c
  simp only [twJ, e]
  rw [d.deriv, map_add, ← h2, ← h3]
def TLs {f : GC N → ℂ} (h : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f) (x : GC N) : Mx N →ₗ[ℝ] ℂ where
  toFun Z := dL (SymmetricComplexGL N).toLG (gZ Z) f x
  map_add' A B := by
    obtain ⟨T, -, e, -⟩ := h.exT x
    have e1 : ∀ W : Mx N, dL (SymmetricComplexGL N).toLG (gZ W) f x = T (W * (SymmetricComplexGL N).r x) := fun W => e (gZ W)
    rw [e1, e1, e1, ← map_add, add_mul]
  map_smul' c A := by
    obtain ⟨T, -, e, -⟩ := h.exT x
    have e1 : ∀ W : Mx N, dL (SymmetricComplexGL N).toLG (gZ W) f x = T (W * (SymmetricComplexGL N).r x) := fun W => e (gZ W)
    rw [RingHom.id_apply, e1, e1, Matrix.smul_mul, map_smul]
def TRs {f : GC N → ℂ} (h : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f) (x : GC N) : Mx N →ₗ[ℝ] ℂ where
  toFun Z := rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ Z) f x
  map_add' A B := by
    obtain ⟨T, -, -, e⟩ := h.exT x
    have e1 : ∀ W : Mx N, rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ W) f x = T ((SymmetricComplexGL N).r x * W) := fun W => e (gZ W)
    rw [e1, e1, e1, ← map_add, mul_add]
  map_smul' c A := by
    obtain ⟨T, -, -, e⟩ := h.exT x
    have e1 : ∀ W : Mx N, rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ W) f x = T ((SymmetricComplexGL N).r x * W) := fun W => e (gZ W)
    rw [RingHom.id_apply, e1, e1, Matrix.mul_smul, map_smul]
theorem dL_sum_const_mul {T : Type} [Fintype T] (c : T → ℂ) {f : T → GC N → ℂ} (h : ∀ t, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (f t)) (Z : (SymmetricComplexGL N).g) (x : GC N) :
    dL (SymmetricComplexGL N).toLG Z (fun y => ∑ t, c t * f t y) x = ∑ t, c t * dL (SymmetricComplexGL N).toLG Z (f t) x :=
  (HasDerivAt.fun_sum fun t _ => ((h t).hL Z x).const_mul (c t)).deriv
theorem dR_sum_const_mul {T : Type} [Fintype T] (c : T → ℂ) {f : T → GC N → ℂ} (h : ∀ t, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (f t)) (Z : (SymmetricComplexGL N).g) (x : GC N) :
    rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (fun y => ∑ t, c t * f t y) x = ∑ t, c t * rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (f t) x :=
  (HasDerivAt.fun_sum fun t _ => ((h t).hR Z x).const_mul (c t)).deriv
def projectedVectorField (B : GC N → CochainMatrix N δ) (Pr : Mx N →ₗ[ℝ] Mx N) (y : GC N) : Mx N := -∑ j, phi w B (HermitianBasisMatrix₂ j) y • Pr (rv (HermitianBasisMatrix₂ j))
theorem smooth_phi {B : GC N → CochainMatrix N δ} (hB : SmoothMatrixEntries B) (V : Mx N) : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (phi w B V) := smooth_trace_const_mul hB _
theorem exists_linearMap_eq_rv : ∃ r : Mx N →ₗ[ℝ] Mx N, ∀ V, r V = rv V := ⟨CgL (AntidiagonalPermGL N), fun _ => rfl⟩
theorem twisted_divergence_eq_sum_coeff {T : Type} [Fintype T] {φ : T → GC N → ℂ} (hφ : ∀ t, IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (φ t)) {Bt : T → Mx N} (hH : ∀ t, (Bt t)ᴴ = Bt t) (m : GC N) :
    dv (fun y => -∑ t, φ t y • Bt t) m = -∑ t, (dL (SymmetricComplexGL N).toLG (gZ (rv (Bt t))) (φ t) m + rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ (Bt t)) (φ t) m) := by
  have e1 : ∀ i y, (((SymmetricComplexGL N).Y i).1 * -∑ t, φ t y • Bt t).trace = ∑ t, (-(ip (HermitianBasisMatrix₂ i) (Bt t) : ℂ)) * φ t y := fun i y => by
    simp only [Matrix.mul_neg, Matrix.mul_sum, Matrix.mul_smul, trace_neg, trace_sum, trace_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [show ((SymmetricComplexGL N).Y i).1 = HermitianBasisMatrix₂ i from rfl, tr_h i (hH t)]; ring
  have e2 : ∀ i, twJ ((SymmetricComplexGL N).Y i) (fun y => ∑ t, (-(ip (HermitianBasisMatrix₂ i) (Bt t) : ℂ)) * φ t y) m =
      ∑ t, (-(ip (HermitianBasisMatrix₂ i) (Bt t) : ℂ)) * (dL (SymmetricComplexGL N).toLG (gZ (rv (HermitianBasisMatrix₂ i))) (φ t) m + rightLieDerivative₂ (SymmetricComplexGL N).toLG ((SymmetricComplexGL N).Y i) (φ t) m) := fun i => by
    rw [twJ_Y_eq_dL_add_dR (IsLocallySmoothRestriction.sum _ fun t => (smooth_const_lieGroup _).mul (hφ t)), dL_sum_const_mul _ hφ, dR_sum_const_mul _ hφ, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by ring
  simp only [dv, e1, e2]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  have l1 : ∑ i, (ip (HermitianBasisMatrix₂ i) (Bt t) : ℂ) * dL (SymmetricComplexGL N).toLG (gZ (rv (HermitianBasisMatrix₂ i))) (φ t) m = dL (SymmetricComplexGL N).toLG (gZ (rv (Bt t))) (φ t) m := by
    have := map_sum (TLs (hφ t) m ∘ₗ CgL (AntidiagonalPermGL N)) (fun i => ip (HermitianBasisMatrix₂ i) (Bt t) • HermitianBasisMatrix₂ i) Finset.univ
    rw [sum_ip_smul_Yv_of_hermitian (hH t)] at this
    simp only [map_smul] at this
    refine Eq.trans ?_ this.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul]; rfl
  have l2 : ∑ i, (ip (HermitianBasisMatrix₂ i) (Bt t) : ℂ) * rightLieDerivative₂ (SymmetricComplexGL N).toLG ((SymmetricComplexGL N).Y i) (φ t) m = rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ (Bt t)) (φ t) m := by
    have := map_sum (TRs (hφ t) m) (fun i => ip (HermitianBasisMatrix₂ i) (Bt t) • HermitianBasisMatrix₂ i) Finset.univ
    rw [sum_ip_smul_Yv_of_hermitian (hH t)] at this
    simp only [map_smul] at this
    refine Eq.trans ?_ this.symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.real_smul]; rfl
  rw [← l1, ← l2, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {I : Finset ℕ}
theorem ex_central {a : Mx N} {m : GC N} (h : a * m.val = m.val * a) (t : ℝ) : (SymmetricComplexGL N).ex (gZ a) t * m = m * (SymmetricComplexGL N).ex (gZ a) t := by
  refine Units.ext ?_
  have c : Commute (t • a) m.val := (show Commute a m.val from h).smul_left t
  rw [Units.val_mul, Units.val_mul, ex_val]
  exact c.exp_left.eq
theorem dL_eq_dR_of_commute {f : GC N → ℂ} {a : Mx N} {m : GC N} (h : a * m.val = m.val * a) :
    dL (SymmetricComplexGL N).toLG (gZ a) f m = rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ a) f m := by
  simp only [dL, rightLieDerivative₂, ex_central h]
def fP {B : GC N → CochainMatrix N δ} (hB : SmoothMatrixEntries B) (m : GC N) (I : Finset ℕ) : Mx N →ₗ[ℝ] Mx N →ₗ[ℝ] ℂ :=
  LinearMap.mk₂ ℝ (fun Y V => (TwistedTraceOperator w * ev δ Y * (RightDerivLinearMap hB m) (mM I (rv V))).trace)
    (fun A A' V => by
      rw [show ev δ (A + A') = ev δ A + ev δ A' from map_add (evL δ) A A', mul_add, add_mul, trace_add])
    (fun c A V => by
      rw [show ev δ (c • A) = c • ev δ A from map_smul (evL δ) c A, mul_smul_comm, smul_mul_assoc]
      simp only [trace_smul])
    (fun Y A A' => by
      have : mM I (rv (A + A')) = mM I (rv A) + mM I (rv A') := by
        rw [show rv (A + A') = rv A + rv A' from map_add (CgL (AntidiagonalPermGL N)) A A']
        exact map_add (mMLinearMap I) _ _
      rw [this, map_add, mul_add, trace_add])
    (fun c Y A => by
      have : mM I (rv (c • A)) = c • mM I (rv A) := by
        rw [show rv (c • A) = c • rv A from map_smul (CgL (AntidiagonalPermGL N)) c A]
        exact map_smul (mMLinearMap I) _ _
      rw [this, map_smul, mul_smul_comm]
      simp only [trace_smul])
theorem fP_ap {B : GC N → CochainMatrix N δ} (hB : SmoothMatrixEntries B) (m : GC N) (Y V : Mx N) :
    fP w hB m I Y V = rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ (mM I (rv V))) (phi w B Y) m := by
  rw [fP, LinearMap.mk₂_apply, show phi w B Y = fun y => (TwistedTraceOperator w * ev δ Y * B y).trace from rfl, dR_trace_const_mul hB]
  have : (RightDerivLinearMap hB m) (mM I (rv V)) = dRm (gZ (mM I (rv V))) B m := rfl
  rw [this]
theorem rv_proj_rv_eq_mM_add (hI : IsThetaStableBreakSet N I) {Pr aP : Mx N →ₗ[ℝ] Mx N} (h1 : ∀ V, Pr V = mM I V - aP V) (h4 : ∀ V, GroupConjMatrix (AntidiagonalPermGL N) (aP V) = -aP V) (Y : Mx N) :
    rv (Pr (rv Y)) = mM I Y + aP (rv Y) := by
  have a : rv (mM I (rv Y) - aP (rv Y)) = rv (mM I (rv Y)) - rv (aP (rv Y)) := map_sub (CgL (AntidiagonalPermGL N)) _ _
  have b : rv (mM I (rv Y)) = mM I Y := by
    have := mM_Cg_JG hI (rv Y)
    rw [show GroupConjMatrix (AntidiagonalPermGL N) (rv Y) = Y from reverseMatrix_involutive Y] at this
    exact this.symm
  rw [h1, a, b, show rv (aP (rv Y)) = -aP (rv Y) from h4 _]; abel
theorem pt_term {Pr aP : Mx N →ₗ[ℝ] Mx N} (h1 : ∀ V, Pr V = mM I V - aP V)
    (h3 : ∀ V (x : Mx N), inM I x → aP V * x = x * aP V) {f : GC N → ℂ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG f) {m : GC N} (hm : inM I m.val)
    {V W : Mx N} (r1 : rv (Pr V) = W + aP V) :
    dL (SymmetricComplexGL N).toLG (gZ (rv (Pr V))) f m + rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ (Pr V)) f m =
      dL (SymmetricComplexGL N).toLG (gZ W) f m + rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ (mM I V)) f m := by
  have l1 : dL (SymmetricComplexGL N).toLG (gZ (rv (Pr V))) f m = dL (SymmetricComplexGL N).toLG (gZ W) f m + dL (SymmetricComplexGL N).toLG (gZ (aP V)) f m := by
    rw [r1]; exact map_add (TLs hs m) W (aP V)
  have l2 : rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ (Pr V)) f m = rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ (mM I V)) f m - rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ (aP V)) f m := by
    rw [h1]; exact map_sub (TRs hs m) _ _
  rw [l1, l2, dL_eq_dR_of_commute (h3 _ _ hm)]; ring
theorem dv_projectedVectorField (hI : IsThetaStableBreakSet N I) {Pr aP : Mx N →ₗ[ℝ] Mx N} (h1 : ∀ V, Pr V = mM I V - aP V) (h2 : ∀ V, Vᴴ = V → IsHermitianBlockOrthogonal I (Pr V))
    (h3 : ∀ V (x : Mx N), inM I x → aP V * x = x * aP V) (h4 : ∀ V, GroupConjMatrix (AntidiagonalPermGL N) (aP V) = -aP V)
    {B : GC N → CochainMatrix N δ} (hB : SmoothMatrixEntries B) {m : GC N} (hm : inM I m.val) :
    dv (projectedVectorField w B Pr) m = -∑ i, (dL (SymmetricComplexGL N).toLG (gA I i) (phi w B (HermitianBasisMatrix₂ i)) m + rightLieDerivative₂ (SymmetricComplexGL N).toLG (gA I i) (phi w B (rv (HermitianBasisMatrix₂ i))) m) := by
  have hH : ∀ j : ιP N, (Pr (rv (HermitianBasisMatrix₂ j)))ᴴ = Pr (rv (HermitianBasisMatrix₂ j)) := fun j => (h2 _ (conjTranspose_rv_of_hermitian (hermitian_conjTranspose_Yv j))).1
  have e := twisted_divergence_eq_sum_coeff (fun j : ιP N => smooth_phi w hB (HermitianBasisMatrix₂ j)) hH m
  refine e.trans (congrArg Neg.neg ?_)
  have t : ∀ j : ιP N, dL (SymmetricComplexGL N).toLG (gZ (rv (Pr (rv (HermitianBasisMatrix₂ j))))) (phi w B (HermitianBasisMatrix₂ j)) m + rightLieDerivative₂ (SymmetricComplexGL N).toLG (gZ (Pr (rv (HermitianBasisMatrix₂ j)))) (phi w B (HermitianBasisMatrix₂ j)) m =
      dL (SymmetricComplexGL N).toLG (gA I j) (phi w B (HermitianBasisMatrix₂ j)) m + fP w hB m I (HermitianBasisMatrix₂ j) (HermitianBasisMatrix₂ j) := fun j => by
    rw [pt_term h1 h3 (smooth_phi w hB (HermitianBasisMatrix₂ j)) hm (rv_proj_rv_eq_mM_add hI h1 h4 (HermitianBasisMatrix₂ j)), fP_ap]; rfl
  rw [Finset.sum_congr rfl fun j _ => t j, Finset.sum_add_distrib, ← casimir_sum_groupConjMatrix_invariant (fP w hB m I) twistElement_mem_maximalCompact, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fP_ap, show rv (GroupConjMatrix (AntidiagonalPermGL N) (HermitianBasisMatrix₂ i)) = HermitianBasisMatrix₂ i from reverseMatrix_involutive _]; rfl
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {I : Finset ℕ}
theorem dI_eq_of_bk_eq (a b : Fin N) (h : bk I a = bk I b) : (dI I a : ℝ) = dI I b := by simp only [dI, h]
theorem dI_rev_eq_neg (hI : IsThetaStableBreakSet N I) (a : Fin N) : (dI I (Fin.rev a) : ℝ) = -dI I a := by
  have h1 := blockIndex_rev hI a
  have h2 := bk_le_card₂ I a
  simp only [dI, h1]
  have e1 : I.card - bk I a = 0 ↔ bk I a = I.card := by omega
  have e2 : I.card - bk I a = I.card ↔ bk I a = 0 := by omega
  simp only [e1, e2]; ring
theorem xi_J (hI : IsThetaStableBreakSet N I) : rv (xiM (dI I : Fin N → ℝ)) = -xiM (dI I) := by
  ext a b
  rw [rv, Cg_J_ap]
  by_cases h : a = b
  · subst h; simp [xiM, dI_rev_eq_neg hI]
  · have : Fin.rev a ≠ Fin.rev b := fun e => h (Fin.rev_injective e)
    simp [xiM, diagonal_apply_ne _ h, diagonal_apply_ne _ this]
theorem cT_fk_eq_trace_Fn {k : GC N → CochainMatrix N δ} (hk : Ker w k) (m : GC N) : cT I (fun y => fk w k (AntidiagonalPermGL N * y)) m = (TwistedTraceOperator w * Fn I k m).trace := by
  have e : (fun y => fk w k (AntidiagonalPermGL N * y)) = fun y => (TwistedTraceOperator w * k y).trace := funext fun y => by
    rw [fk, hk.eqL _ twistElement_mem_maximalCompact, TwistedTraceOperator, mul_assoc]
  rw [e, ← Fn_mulL (k_Cc w hk)]
  have c := (k_Cc w hk).mulL (TwistedTraceOperator w)
  simp only [trace, diag, Fn, of_apply, constantTerm_eq_integral]
  exact integral_finset_sum _ fun P _ => c.int P P m
section t
variable {tt : GC N → ℝ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG tt) (had : ∀ m m' : GC N, inM I m.val → inM I m'.val → tt (m * m') = tt m + tt m')
  (hder : ∀ Z : (SymmetricComplexGL N).g, inM I Z.1 → HasDerivAt (fun s => tt ((SymmetricComplexGL N).ex Z s))
      (ip (xiM (dI I : Fin N → ℝ)) Z.1 / ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ))) 0)
  (hν : 0 < ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)))
include had
theorem tt_one : tt 1 = 0 := by
  have := had 1 1 (by simpa using one_mem_blockLevi I) (by simpa using one_mem_blockLevi I)
  simp at this
  linarith
include hder hν
theorem flowTime_flow_eq (s : ℝ) : tt (aa (dI I) s) = s := by
  have hM : ∀ s, inM I (aa (dI I : Fin N → ℝ) s).val := inM_aa_of_blockwise_const I (dI I) dI_eq_of_bk_eq
  have add : ∀ s s', tt (aa (dI I) (s + s')) = tt (aa (dI I) s) + tt (aa (dI I) s') := fun s s' => by
    rw [← had _ _ (hM s) (hM s')]; congr 1
    exact (SymmetricComplexGL N).toLG.ex_add _ _ _
  have d0 := hder (xg (dI I : Fin N → ℝ)) (xi_M I (dI I) dI_eq_of_bk_eq)
  have e1 : ip (xiM (dI I : Fin N → ℝ)) (xg (dI I : Fin N → ℝ)).1 / ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)) = 1 := div_self hν.ne'
  rw [e1] at d0
  have d1 : ∀ τ, HasDerivAt (fun s => tt (aa (dI I) s) - s) 0 τ := fun τ => by
    have h2 : HasDerivAt (fun s => tt (aa (dI I) (s - τ))) 1 τ := HasDerivAt.comp_sub_const τ τ (by simpa using d0)
    have h3 : HasDerivAt (fun s => tt (aa (dI I) s)) 1 τ := by
      have := h2.const_add (tt (aa (dI I) τ))
      refine this.congr_of_eventuallyEq (.of_forall fun s => ?_)
      show tt (aa (dI I) s) = tt (aa (dI I) τ) + tt (aa (dI I) (s - τ))
      rw [← add, add_sub_cancel]
    exact (h3.fun_sub (hasDerivAt_id' τ)).congr_deriv (by simp)
  have := is_const_of_deriv_eq_zero (f := fun s => tt (aa (dI I) s) - s) (fun τ => (d1 τ).differentiableAt) (fun τ => (d1 τ).deriv) s 0
  have z : tt (aa (dI I) 0) = 0 := by
    rw [show aa (dI I) 0 = 1 from (SymmetricComplexGL N).toLG.ex_zero _]; exact tt_one had
  simp only [z] at this
  linarith
def uC (tt : GC N → ℝ) (y : GC N) : ℂ := ((Real.smoothTransition (tt y) : ℝ) : ℂ)
omit had hder hν in
include hs in
theorem Sm_uC : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG (uC tt) := by
  have h1 : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun y => Real.smoothTransition (tt y) := hs.comp Real.smoothTransition.contDiff
  exact h1.comp Complex.ofRealCLM.contDiff
omit hν in
theorem uC_deriv_eq_ip_div_ip {Z : (SymmetricComplexGL N).g} (hZ : inM I Z.1) {m : GC N} (hm : inM I m.val) :
    dL (SymmetricComplexGL N).toLG Z (uC tt) m = ((deriv Real.smoothTransition (tt m) : ℝ) : ℂ) * ((ip (xiM (dI I : Fin N → ℝ)) Z.1 / ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)) : ℝ) : ℂ) ∧
    rightLieDerivative₂ (SymmetricComplexGL N).toLG Z (uC tt) m = ((deriv Real.smoothTransition (tt m) : ℝ) : ℂ) * ((ip (xiM (dI I : Fin N → ℝ)) Z.1 / ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)) : ℝ) : ℂ) := by
  have hU : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (tt m)) (tt m) :=
    (Real.smoothTransition.contDiff (n := 1).differentiable (by simp) _).hasDerivAt
  have e0 : tt ((SymmetricComplexGL N).ex Z 0) = 0 := by rw [(SymmetricComplexGL N).toLG.ex_zero]; exact tt_one had
  have h1 : HasDerivAt (fun s => tt ((SymmetricComplexGL N).ex Z s) + tt m) _ 0 := (hder Z hZ).add_const (tt m)
  have h2 : HasDerivAt (fun s => tt m + tt ((SymmetricComplexGL N).ex Z s)) _ 0 := (hder Z hZ).const_add (tt m)
  have a0 : tt ((SymmetricComplexGL N).ex Z 0) + tt m = tt m := by rw [e0, zero_add]
  have b0 : tt m + tt ((SymmetricComplexGL N).ex Z 0) = tt m := by rw [e0, add_zero]
  have c1 := (HasDerivAt.scomp (0 : ℝ) (a0 ▸ hU) h1).ofReal_comp
  have c2 := (HasDerivAt.scomp (0 : ℝ) (b0 ▸ hU) h2).ofReal_comp
  constructor
  · simp only [dL, uC, had _ _ (ex_M hZ _) hm]
    exact c1.deriv.trans (by simp only [smul_eq_mul, a0]; push_cast; ring)
  · simp only [rightLieDerivative₂, uC, had _ _ hm (ex_M hZ _)]
    exact c2.deriv.trans (by simp only [smul_eq_mul, b0]; push_cast; ring)
end t
section main
variable {k : GC N → CochainMatrix N δ} (hk : Chain w k) (hI : IsThetaStableBreakSet N I) (hIp : ParametricIntegralSmooth) {tt : GC N → ℝ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG tt)
  (had : ∀ m m' : GC N, inM I m.val → inM I m'.val → tt (m * m') = tt m + tt m')
  (hder : ∀ Z : (SymmetricComplexGL N).g, inM I Z.1 → HasDerivAt (fun s => tt ((SymmetricComplexGL N).ex Z s))
      (ip (xiM (dI I : Fin N → ℝ)) Z.1 / ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ))) 0)
  (hν : 0 < ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)))
theorem smoothMatrixEntries_Fn (hk : Ker w k) : SmoothMatrixEntries (Fn I k) := fun P Q => smooth_cT ((k_Cc w hk).sm P Q) ((k_Cc w hk).ent P Q) I
def AuxHomotopyOperator (w : (SymmetricComplexGL N).CoefficientSystem δ) (I : Finset ℕ) (k : GC N → CochainMatrix N δ) (S : ℝ) (tt : GC N → ℝ) (y : GC N) : CochainMatrix N δ :=
  io (dI I : Fin N → ℝ) δ * eta w I (dI I) (Fn I k) S (uC tt) y
include hk hI hIp hs had hder hν
theorem tr_main {ρ : ℝ} (hρ : 0 ≤ ρ) (hsup : ∀ m' : GC N, inM I m'.val → Fn I k m' ≠ 0 → |tt m'| ≤ ρ) {m : GC N} (hm : inM I m.val) :
    (TwistedTraceOperator w * Fn I k m).trace = (TwistedTraceOperator w * (Lop w I (AuxHomotopyOperator w I k (ρ + 1) tt) m + Rop w I (AuxHomotopyOperator w I k (ρ + 1) tt) m)).trace := by
  have hF := smoothMatrixEntries_Fn w hk.1 (I := I)
  have hu := Sm_uC hs
  have hM : ∀ s, inM I (aa (dI I : Fin N → ℝ) s).val := inM_aa_of_blockwise_const I (dI I) dI_eq_of_bk_eq
  set ν := ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)) with hνd
  set l : ιP N → ℂ := fun i => ((ip (xiM (dI I : Fin N → ℝ)) (gA I i).1 / ν : ℝ) : ℂ) with hl
  set c : ℂ := ((deriv Real.smoothTransition (tt m) : ℝ) : ℂ) with hc
  have tta : ∀ s, tt (aa (dI I) s * m) = s + tt m := fun s => by
    rw [had _ _ (hM s) hm, flowTime_flow_eq had hder hν]
  have z1 : uC tt m • kap w I (dI I) (Fn I k) (ρ + 1) m = 0 := by
    by_cases hp : tt m ≤ 0
    · simp [uC, Real.smoothTransition.zero_of_nonpos hp]
    · have : Fn I k (aa (dI I) (ρ + 1) * m) = 0 := by
        by_contra hne
        have := hsup _ (by rw [Units.val_mul]; exact mul_mem_blockLevi (hM _) hm) hne
        rw [tta] at this
        have := (abs_le.1 this).2
        linarith
      show uC tt m • (ExpNegConstant w I (dI I) (ρ + 1) * Fn I k (aa (dI I) (ρ + 1) * m)) = 0
      rw [this]; simp
  have z2 : (uC tt m - 1) • kap w I (dI I) (Fn I k) (-(ρ + 1)) m = 0 := by
    by_cases hp : 1 ≤ tt m
    · simp [uC, Real.smoothTransition.one_of_one_le hp]
    · have : Fn I k (aa (dI I) (-(ρ + 1)) * m) = 0 := by
        by_contra hne
        have := hsup _ (by rw [Units.val_mul]; exact mul_mem_blockLevi (hM _) hm) hne
        rw [tta] at this
        have := (abs_le.1 this).1
        linarith
      show (uC tt m - 1) • (ExpNegConstant w I (dI I) (-(ρ + 1)) * Fn I k (aa (dI I) (-(ρ + 1)) * m)) = 0
      rw [this]; simp
  have id := eta_id w I (dI I) hF dI_eq_of_bk_eq hIp (fun m hm => star w hk hm) (S := ρ + 1) (by linarith) hu (c := c) (l := l) hm
    (fun i => (uC_deriv_eq_ip_div_ip had hder (inM_gA I i) hm).1) (fun i => (uC_deriv_eq_ip_div_ip had hder (inM_gA I i) hm).2) z1 z2
  have anti : TwistedTraceOperator w * eps' δ l = -(eps' δ l * TwistedTraceOperator w) := by
    have e : eps' δ l = ((ν⁻¹ : ℝ) : ℂ) • ev δ (xiM (dI I : Fin N → ℝ)) := by
      simp only [eps', ev, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have : ip (xiM (dI I : Fin N → ℝ)) (gA I i).1 = cf (xiM (dI I : Fin N → ℝ)) i := by
        show ip _ (mM I (HermitianBasisMatrix₂ i)) = _
        rw [ip_mM_symm, mM_xiM_eq_self, cf, realTraceInner_comm]
      simp only [hl, this]
      push_cast; ring
    have a := IJ_mul_ev w (xiM_conjTranspose (dI I : Fin N → ℝ))
    rw [show GroupConjMatrix (AntidiagonalPermGL N) (xiM (dI I : Fin N → ℝ)) = -xiM (dI I) from xi_J hI, show ev δ (-xiM (dI I : Fin N → ℝ)) = -ev δ (xiM (dI I)) from map_neg (evL δ) _] at a
    rw [e, mul_smul_comm, a, smul_mul_assoc]; simp
  have t0 := tr_anti w (B := io (dI I) δ * (KernelIntervalIntegral w I (dI I) (Fn I k) 0 (ρ + 1) m + KernelIntervalIntegral w I (dI I) (Fn I k) (-(ρ + 1)) 0 m)) anti
  conv_lhs => rw [id]
  rw [mul_add, trace_add, mul_smul_comm, trace_smul, t0]
  simp
  rfl
end main
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix Module MeasureTheory Filter Topology
open scoped Kronecker Matrix.Norms.Operator ContDiff
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange Sy GelfandInvariantAction₂ ComplexConstantTerm
variable {N : ℕ} {δ : Type} [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) {I : Finset ℕ}
theorem smoothMatrixEntries_Bf {k : GC N → CochainMatrix N δ} (hk : Ker w k) (hIp : ParametricIntegralSmooth) {tt : GC N → ℝ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG tt) {S : ℝ} (hS : 0 ≤ S) :
    SmoothMatrixEntries (AuxHomotopyOperator w I k S tt) := by
  have hF := smoothMatrixEntries_Fn w hk (I := I)
  have hu := Sm_uC hs
  have hv : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun y => uC tt y - 1 := hu.sub (smooth_const_lieGroup 1)
  have hA := smoothMatrixEntries_Ak w I (dI I) hF hIp hS
  have hB := smoothMatrixEntries_Ak w I (dI I) hF hIp (α := -S) (β := 0) (by linarith)
  exact (SmoothMatrixEntries.add (SmoothMatrixEntries.smul hu hA) (SmoothMatrixEntries.smul hv hB)).mulL _
theorem cT_fk_eq_dv_psiF {k : GC N → CochainMatrix N δ} (hk : Chain w k) (hI : IsThetaStableBreakSet N I) (hIp : ParametricIntegralSmooth) {tt : GC N → ℝ} (hs : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG tt)
    (had : ∀ m m' : GC N, inM I m.val → inM I m'.val → tt (m * m') = tt m + tt m')
    (hder : ∀ Z : (SymmetricComplexGL N).g, inM I Z.1 → HasDerivAt (fun s => tt ((SymmetricComplexGL N).ex Z s))
      (ip (xiM (dI I : Fin N → ℝ)) Z.1 / ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ))) 0)
    (hν : 0 < ip (xiM (dI I : Fin N → ℝ)) (xiM (dI I : Fin N → ℝ)))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hsup : ∀ m' : GC N, inM I m'.val → Fn I k m' ≠ 0 → |tt m'| ≤ ρ)
    {Pr aP : Mx N →ₗ[ℝ] Mx N} (h1 : ∀ V, Pr V = mM I V - aP V) (h2 : ∀ V, Vᴴ = V → IsHermitianBlockOrthogonal I (Pr V))
    (h3 : ∀ V (x : Mx N), inM I x → aP V * x = x * aP V) (h4 : ∀ V, GroupConjMatrix (AntidiagonalPermGL N) (aP V) = -aP V) {m : GC N} (hm : inM I m.val) :
    cT I (fun y => fk w k (AntidiagonalPermGL N * y)) m = dv (projectedVectorField w (AuxHomotopyOperator w I k (ρ + 1) tt) Pr) m := by
  have hB := smoothMatrixEntries_Bf w hk.1 hIp hs (I := I) (S := ρ + 1) (by linarith)
  rw [cT_fk_eq_trace_Fn w hk.1, tr_main w hk hI hIp hs had hder hν hρ hsup hm, tr_LR w hI hB, dv_projectedVectorField w hI h1 h2 h3 h4 hB hm]
theorem psi_val {Pr : Mx N →ₗ[ℝ] Mx N} (h2 : ∀ V, Vᴴ = V → IsHermitianBlockOrthogonal I (Pr V)) (B : GC N → CochainMatrix N δ) (y : GC N) :
    ∃ A A', IsHermitianBlockOrthogonal I A ∧ IsHermitianBlockOrthogonal I A' ∧ projectedVectorField w B Pr y = A + Complex.I • A' := by
  have hh : ∀ c : ιP N → ℝ, (-∑ j, c j • rv (HermitianBasisMatrix₂ j))ᴴ = -∑ j, c j • rv (HermitianBasisMatrix₂ j) := fun c => by
    rw [conjTranspose_neg, conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [conjTranspose_smul, star_trivial, conjTranspose_rv_of_hermitian (hermitian_conjTranspose_Yv j)]
  refine ⟨_, _, h2 _ (hh fun j => (phi w B (HermitianBasisMatrix₂ j) y).re), h2 _ (hh fun j => (phi w B (HermitianBasisMatrix₂ j) y).im), ?_⟩
  simp only [map_neg, map_sum, map_smul, projectedVectorField, smul_neg, Finset.smul_sum, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  conv_lhs => rw [← Complex.re_add_im (phi w B (HermitianBasisMatrix₂ j) y)]
  rw [add_smul, mul_comm, mul_smul]
  congr 1
theorem psi_tr (B : GC N → CochainMatrix N δ) (Pr : Mx N →ₗ[ℝ] Mx N) (T : Mx N) (y : GC N) :
    (T * projectedVectorField w B Pr y).trace = ∑ j, (-(T * Pr (rv (HermitianBasisMatrix₂ j))).trace) * phi w B (HermitianBasisMatrix₂ j) y := by
  simp only [projectedVectorField, Matrix.mul_neg, Matrix.mul_sum, Matrix.mul_smul, trace_neg, trace_sum, trace_smul, smul_eq_mul, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring
theorem smooth_trace_mul_projectedVectorField {B : GC N → CochainMatrix N δ} (hB : SmoothMatrixEntries B) (Pr : Mx N →ₗ[ℝ] Mx N) (T : Mx N) : IsLocallySmoothRestriction (SymmetricComplexGL N).toLG fun y => (T * projectedVectorField w B Pr y).trace := by
  simp only [psi_tr]
  exact IsLocallySmoothRestriction.sum _ fun j => (smooth_const_lieGroup _).mul (smooth_phi w hB _)
theorem abs_dI_le_one (a : Fin N) : |(dI I a : ℝ)| ≤ 1 := by
  simp only [dI]
  split_ifs <;> simp
theorem aa_dI_val_eq_diagonal_exp (s : ℝ) : (aa (dI I : Fin N → ℝ) s).val = diagonal fun a => ((Real.exp (s * dI I a) : ℝ) : ℂ) := by
  rw [aa, ex_val]
  have : s • (xg (dI I : Fin N → ℝ)).1 = diagonal fun a => ((s * dI I a : ℝ) : ℂ) := by
    ext a b
    by_cases h : a = b
    · subst h; simp [xg, xiM]
    · simp [xg, xiM, diagonal_apply_ne _ h]
  rw [this, Matrix.exp_diagonal]
  congr 1
  funext a
  rw [Pi.coe_exp, Complex.ofReal_exp, Complex.exp_eq_exp_ℂ]
theorem ballR_add_abs_of_aa_mul {R s : ℝ} {y : GC N} (h : memExpEntryBall R (aa (dI I) s * y)) : memExpEntryBall (R + |s|) y := fun a b => by
  have e1 : (aa (dI I : Fin N → ℝ) s * y).val a b = ((Real.exp (s * dI I a) : ℝ) : ℂ) * y.val a b := by
    rw [Units.val_mul, aa_dI_val_eq_diagonal_exp, diagonal_mul]
  have e2 : ((aa (dI I : Fin N → ℝ) s * y)⁻¹ : GC N).val a b = (y⁻¹ : GC N).val a b * ((Real.exp (-s * dI I b) : ℝ) : ℂ) := by
    have : (aa (dI I : Fin N → ℝ) s * y)⁻¹ = y⁻¹ * aa (dI I) (-s) := by
      rw [_root_.mul_inv_rev]; congr 1
      rw [inv_eq_iff_mul_eq_one, aa, aa, ← (SymmetricComplexGL N).toLG.ex_add]; simp [(SymmetricComplexGL N).toLG.ex_zero]
    rw [this, Units.val_mul, aa_dI_val_eq_diagonal_exp, mul_diagonal]
  have h1 := (h a b).1
  have h2 := (h a b).2
  rw [e1, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h1
  rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)] at h2
  have b1 : |s * dI I a| ≤ |s| := by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_dI_le_one a)
  have b2 : |-s * dI I b| ≤ |s| := by rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_dI_le_one b)
  rw [Real.exp_add]
  constructor
  · calc ‖y.val a b‖ = Real.exp (-(s * dI I a)) * (Real.exp (s * dI I a) * ‖y.val a b‖) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp |s| * Real.exp R := by
          have := Real.exp_le_exp.2 (neg_le_abs (s * dI I a) |>.trans b1)
          exact mul_le_mul this h1 (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  · calc ‖(y⁻¹ : GC N).val a b‖ = (‖(y⁻¹ : GC N).val a b‖ * Real.exp (-s * dI I b)) * Real.exp (-(-s * dI I b)) := by
          rw [mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp R * Real.exp |s| := by
          have := Real.exp_le_exp.2 (neg_le_abs (-s * dI I b) |>.trans b2)
          exact mul_le_mul h2 this (by positivity) (by positivity)
theorem entrywiseIntervalIntegral_eq_zero {X Y : Type} {H : ℝ → Matrix X Y ℂ} {α β : ℝ} (h : ∀ s ∈ Set.uIcc α β, H s = 0) : EntrywiseIntervalIntegral α β H = 0 := by
  ext P Q
  simp only [EntrywiseIntervalIntegral, of_apply, Matrix.zero_apply]
  rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℂ)) fun s hs => by simp [h s hs]]
  simp
theorem exists_Fn_ne_zero_of_Bf_ne_zero {k : GC N → CochainMatrix N δ} {S : ℝ} (hS : 0 ≤ S) {tt : GC N → ℝ} {y : GC N} (h : AuxHomotopyOperator w I k S tt y ≠ 0) :
    ∃ s, |s| ≤ S ∧ Fn I k (aa (dI I) s * y) ≠ 0 := by
  by_contra hc
  push_neg at hc
  have z : ∀ {α β : ℝ}, -S ≤ α → β ≤ S → α ≤ β → KernelIntervalIntegral w I (dI I) (Fn I k) α β y = 0 := fun a b c => by
    refine entrywiseIntervalIntegral_eq_zero fun s hs => ?_
    rw [Set.uIcc_of_le c] at hs
    rw [kap, hc s (abs_le.2 ⟨a.trans hs.1, hs.2.trans b⟩), mul_zero]
  apply h
  rw [AuxHomotopyOperator, eta, z (by linarith) le_rfl hS, z le_rfl (by linarith) (by linarith)]
  simp
theorem Fn_ne {k : GC N → CochainMatrix N δ} {R : ℝ} (hb : ∀ y, k y ≠ 0 → memExpEntryBall R y) {m : GC N} (hm : inM I m.val) (h : Fn I k m ≠ 0) : memExpEntryBall R m := by
  obtain ⟨P, Q, e⟩ : ∃ P Q, Fn I k m P Q ≠ 0 := by
    by_contra c
    push_neg at c
    exact h (Matrix.ext c)
  refine T_supp (φ := fun x => k x P Q) hm (fun y hy => hb y ?_) e
  intro z
  exact hy (by simp [z])
theorem psi_supp {k : GC N → CochainMatrix N δ} {R S : ℝ} (hS : 0 ≤ S) {tt : GC N → ℝ} (hb : ∀ y, k y ≠ 0 → memExpEntryBall R y) {Pr : Mx N →ₗ[ℝ] Mx N}
    {y : GC N} (hy : inM I y.val) (h : projectedVectorField w (AuxHomotopyOperator w I k S tt) Pr y ≠ 0) : memExpEntryBall (R + S) y := by
  have : AuxHomotopyOperator w I k S tt y ≠ 0 := by
    intro z
    exact h (by simp [projectedVectorField, phi, z])
  obtain ⟨s, hs, hn⟩ := exists_Fn_ne_zero_of_Bf_ne_zero w hS this
  have hM := inM_aa_of_blockwise_const I (dI I : Fin N → ℝ) dI_eq_of_bk_eq s
  have := ballR_add_abs_of_aa_mul (Fn_ne hb (by rw [Units.val_mul]; exact mul_mem_blockLevi hM hy) hn)
  exact fun a b => ⟨(this a b).1.trans (Real.exp_le_exp.2 (by linarith)), (this a b).2.trans (Real.exp_le_exp.2 (by linarith))⟩
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
def EqvP : Prop := ∀ (N : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (I : Finset ℕ), IsThetaStableBreakSet N I →
  ∀ (k : GC N → CochainMatrix N δ) (tt : GC N → ℝ) (S : ℝ) (Pr : Mx N →ₗ[ℝ] Mx N), Ker w k → ParametricIntegralSmooth → 0 ≤ S →
  (∀ m m' : GC N, inM I m.val → inM I m'.val → tt (m * m') = tt m + tt m') →
  (∀ g ∈ (SymmetricComplexGL N).K, inM I g.val → tt g = 0) →
  (∀ g ∈ (SymmetricComplexGL N).K, inM I g.val → ∀ V, Vᴴ = V → GroupConjMatrix g (Pr V) = Pr (GroupConjMatrix g V)) →
  ∀ g ∈ (SymmetricComplexGL N).K, inM I g.val → ∀ y : GC N, inM I y.val →
    projectedVectorField w (AuxHomotopyOperator w I k S tt) Pr ((thJ g)⁻¹ * y * g) = (g⁻¹ : GC N).val * projectedVectorField w (AuxHomotopyOperator w I k S tt) Pr y * g.val
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
section
open Matrix
open scoped Kronecker Matrix.Norms.Operator
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace TwistedTraceFormula
namespace ArchimedeanBlockDecomposition
open UnitaryBaseChange
def TwistedConstantTermBound : Prop := BdMul → BdStep → ParametricIntegralSmooth → ∀ (N : ℕ) (δ : Type) [Fintype δ] [DecidableEq δ] (w : (SymmetricComplexGL N).CoefficientSystem δ) (I : Finset ℕ), IsThetaStableBreakSet N I →
  ∀ (r : ℕ) (Ct L : ℝ) (Pr : Mx N →ₗ[ℝ] Mx N), 0 ≤ Ct → ∃ C : ℝ, 0 ≤ C ∧ ∀ (R B : ℝ) (k : GC N → CochainMatrix N δ) (tt : GC N → ℝ), 1 ≤ R →
    Chain w k → (∀ y, k y ≠ 0 → memExpEntryBall R y) → CnK r k ≤ B → IsLocallySmoothRestriction (SymmetricComplexGL N).toLG tt →
    (∀ m m' : GC N, inM I m.val → inM I m'.val → tt (m * m') = tt m + tt m') →
    (∀ Z : (SymmetricComplexGL N).g, inM I Z.1 → (∀ a b, ‖Z.1 a b‖ ≤ 1) → ∃ l : ℝ, |l| ≤ L ∧ HasDerivAt (fun s => tt ((SymmetricComplexGL N).ex Z s)) l 0) →
    ∀ T : Mx N, (∀ a b, ‖T a b‖ ≤ 1) → TwistedTraceFormula.C.HasBoundedLeviDerivs I r (fun y => (T * projectedVectorField w (AuxHomotopyOperator w I k (Ct * R + 1) tt) Pr y).trace) (C * Real.exp (C * R) * B)
end ArchimedeanBlockDecomposition
end TwistedTraceFormula
end
end
