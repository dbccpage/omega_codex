import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.ShiftOperators.OperatorBounds
import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.SimpleRootConstantBol

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BolInvariantFields
open GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL GeneralLinearForms.Proofs₂.LieDerivativeTranslation GeneralLinearForms.Proofs₂.SmoothTranslationBounds GeneralLinearForms.Proofs₂.FrechetLieDerivative GeneralLinearForms.Proofs₂.LieDerivativeBound GeneralLinearForms.Proofs₂.JacquetOperatorBound GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {n : ℕ}

local notation "ω'" => ((⊤ : ℕ∞) : WithTop ℕ∞)
local notation "Fn" => GL (Fin n) ℂ → ℂ

theorem Sm_of_Rep {F : Fn} {Ψ : V ℂ n → ℂ} (H : Rep F Ψ) : Sm F := by
  refine smooth_of_forall_exists_representative fun g0 => ⟨Ψ ∘ mulL g0.val 1, H.sm.comp (mulL g0.val 1).contDiff.contDiffOn ?_, fun h => ?_⟩
  · intro x hx
    show (Matrix.of (uv (g0.val * Matrix.of x * 1))).det ≠ 0
    have : Matrix.of (uv (g0.val * Matrix.of x * 1)) = g0.val * Matrix.of x := by rw [mul_one]; rfl
    rw [this, Matrix.det_mul]
    exact mul_ne_zero (mem_U g0) hx
  · rw [H.eq]
    show Ψ (uv (g0.val * h.val)) = Ψ (uv (g0.val * h.val * 1))
    rw [mul_one]

abbrev LeftMulOperator (X : Matrix (Fin n) (Fin n) ℂ) : V ℂ n →L[ℝ] V ℂ n := mulL X 1

theorem Ll_uv_eq_uv_mul (X Y : Matrix (Fin n) (Fin n) ℂ) : LeftMulOperator X (uv Y) = uv (X * Y) := by
  rw [mulL_apply]
  show uv (X * Y * 1) = _
  rw [mul_one]

theorem curveL (x : GL (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) : HasDerivAt (fun t : ℝ => vl (oneParameterExp X t * x)) (uv (X * x.val)) 0 := by
  have := curve 1 x X
  simpa using this

theorem leftField_eq_fderiv {f : Fn} {Φ : V ℂ n → ℂ} (H : Rep f Φ) (X : Matrix (Fin n) (Fin n) ℂ) (x : GL (Fin n) ℂ) : lfl X f x = fderiv ℝ Φ (vl x) (uv (X * x.val)) := by
  have := (H.chain (curveL x X)).deriv
  rw [oneParameterCurve_zero, one_mul] at this
  exact this

theorem Rep_lfl_fderiv {f : Fn} {Φ : V ℂ n → ℂ} (H : Rep f Φ) (X : Matrix (Fin n) (Fin n) ℂ) : Rep (lfl X f) (fun y => fderiv ℝ Φ y (LeftMulOperator X y)) := by
  refine ⟨?_, fun h => ?_⟩
  · exact (H.sm.fderiv_of_isOpen U_open (m := ω') (by simp)).clm_apply (mulL X 1).contDiff.contDiffOn
  · rw [leftField_eq_fderiv H, Ll_uv_eq_uv_mul]

theorem Sm_lfl_of_Sm {f : Fn} (hf : Sm f) (X : Matrix (Fin n) (Fin n) ℂ) : Sm (lfl X f) := by
  obtain ⟨Φ, H⟩ := rep_one hf
  exact Sm_of_Rep (Rep_lfl_fderiv H X)

theorem lr_comm {f : Fn} (hf : Sm f) (X Y : Matrix (Fin n) (Fin n) ℂ) : lfl X (li Y f) = li Y (lfl X f) := by
  obtain ⟨Φ, H⟩ := rep_one hf
  funext x
  have hc : ContDiffAt ℝ ω' Φ (vl x) := H.sm.contDiffAt (U_open.mem_nhds (mem_U x))
  have hs : IsSymmSndFDerivAt ℝ Φ (vl x) := hc.isSymmSndFDerivAt (by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out)
  have h1 : DifferentiableAt ℝ (fderiv ℝ Φ) (vl x) :=
    ((H.sm.fderiv_of_isOpen U_open (m := ω') (by simp)).differentiableOn (by simp)).differentiableAt (U_open.mem_nhds (mem_U x))
  rw [leftField_eq_fderiv (representative_lieDeriv H Y), (Rep_lfl_fderiv H X).lieDeriv_eq_fderiv_of_rep]
  have a := (h1.hasFDerivAt.clm_apply (Lr Y).hasFDerivAt).fderiv
  have b := (h1.hasFDerivAt.clm_apply (LeftMulOperator X).hasFDerivAt).fderiv
  rw [a, b]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply]
  rw [rightMulOperator_apply_coordinates, Ll_uv_eq_uv_mul, rightMulOperator_matrixCoordinates, Ll_uv_eq_uv_mul, hs (uv (X * x.val)) (uv (x.val * Y)), Matrix.mul_assoc]

theorem lfl_smul_add {f f' : Fn} (hf : Sm f) (hf' : Sm f') (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) : lfl X (c • f + f') = c • lfl X f + lfl X f' := by
  obtain ⟨Φ, H⟩ := rep_one hf
  obtain ⟨Φ', H'⟩ := rep_one hf'
  funext x
  have h1 := H.chain (curveL x X)
  have h2 := H'.chain (curveL x X)
  simp only [Pi.add_apply, Pi.smul_apply]
  show deriv (fun t : ℝ => (c • f + f') (oneParameterExp X t * x)) 0 = c • deriv (fun t : ℝ => f (oneParameterExp X t * x)) 0 + deriv (fun t : ℝ => f' (oneParameterExp X t * x)) 0
  rw [h1.deriv, h2.deriv]
  exact ((h1.const_smul c).add h2).deriv

def rightElementaryField (a b : Fin n) (f : Fn) : Fn := (2 : ℂ)⁻¹ • (I • li (single a b I) f + li (single a b 1) f)

theorem lEb_eq (a b : Fin n) (f : Fn) : antiholomorphicLeftField a b f = (2 : ℂ)⁻¹ • (I • lfl (single a b I) f + lfl (single a b 1) f) := by
  funext g
  simp only [antiholomorphicLeftField, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

theorem Sm_lEb_of_Sm {f : Fn} (hf : Sm f) (a b : Fin n) : Sm (antiholomorphicLeftField a b f) := by
  rw [lEb_eq]; exact smooth_const_smul₂ (smooth_smul_add₃ (Sm_lfl_of_Sm hf _) (Sm_lfl_of_Sm hf _) _) _

theorem Sm_rightElementaryField {f : Fn} (hf : Sm f) (a b : Fin n) : Sm (rightElementaryField a b f) := smooth_const_smul₂ (smooth_smul_add₃ (Sm_li_of_Sm hf _) (Sm_li_of_Sm hf _) _) _

theorem lEb_lin {f f' : Fn} (hf : Sm f) (hf' : Sm f') (c : ℂ) (a b : Fin n) : antiholomorphicLeftField a b (c • f + f') = c • antiholomorphicLeftField a b f + antiholomorphicLeftField a b f' := by
  rw [lEb_eq, lEb_eq, lEb_eq, lfl_smul_add hf hf', lfl_smul_add hf hf']
  funext g
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

theorem at_one {f : Fn} (a b : Fin n) : antiholomorphicLeftField a b f 1 = rightElementaryField a b f 1 := by
  have h : ∀ X : Matrix (Fin n) (Fin n) ℂ, lfl X f 1 = li X f 1 := by
    intro X
    show deriv (fun t : ℝ => f (oneParameterExp X t * 1)) 0 = deriv (fun t : ℝ => f (1 * oneParameterExp X t)) 0
    simp only [mul_one, one_mul]
  rw [lEb_eq]
  simp only [rightElementaryField, Pi.smul_apply, Pi.add_apply, h]

theorem lfl_const_smul {f : Fn} (hf : Sm f) (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) : lfl X (c • f) = c • lfl X f := by
  have := lfl_smul_add hf smooth_zero_function₂ c X
  have h0 : lfl X (0 : Fn) = 0 := by funext g; simp [lfl]
  rw [add_zero, h0, add_zero] at this
  exact this

theorem li_const_smul {f : Fn} (hf : Sm f) (c : ℂ) (X : Matrix (Fin n) (Fin n) ℂ) : li X (c • f) = c • li X f := by
  have := lieDeriv_smul_add hf smooth_zero_function₂ c X
  have h0 : li X (0 : Fn) = 0 := by funext g; simp [lieDeriv_eq_deriv]
  rw [add_zero, h0, add_zero] at this
  exact this

theorem comm1 {f : Fn} (hf : Sm f) (a b : Fin n) : antiholomorphicLeftField a b (rightElementaryField a b f) = rightElementaryField a b (antiholomorphicLeftField a b f) := by
  have s1 := Sm_li_of_Sm hf (single a b I)
  have s2 := Sm_li_of_Sm hf (single a b (1 : ℂ))
  have t1 := Sm_lfl_of_Sm hf (single a b I)
  have t2 := Sm_lfl_of_Sm hf (single a b (1 : ℂ))
  rw [lEb_eq, lEb_eq]
  unfold rightElementaryField
  rw [lfl_const_smul (smooth_smul_add₃ s1 s2 I), lfl_const_smul (smooth_smul_add₃ s1 s2 I), lfl_smul_add s1 s2, lfl_smul_add s1 s2, li_const_smul (smooth_smul_add₃ t1 t2 I), li_const_smul (smooth_smul_add₃ t1 t2 I), lieDeriv_smul_add t1 t2, lieDeriv_smul_add t1 t2,
    lr_comm hf, lr_comm hf, lr_comm hf, lr_comm hf]
  funext g
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

theorem rightField_comm_iterate_antiholomorphicLeftField (a b : Fin n) (k : ℕ) : ∀ f : Fn, Sm f → rightElementaryField a b ((antiholomorphicLeftField a b)^[k] f) = (antiholomorphicLeftField a b)^[k] (rightElementaryField a b f) := by
  induction k with
  | zero => intro f _; rfl
  | succ k ih =>
    intro f hf
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih _ (Sm_lEb_of_Sm hf a b), comm1 hf]

theorem iterate_leftField_one_eq_iterate_rightField_one (a b : Fin n) (k : ℕ) : ∀ f : Fn, Sm f → (antiholomorphicLeftField a b)^[k] f 1 = (rightElementaryField a b)^[k] f 1 := by
  induction k with
  | zero => intro f _; rfl
  | succ k ih =>
    intro f hf
    rw [Function.iterate_succ_apply', at_one, rightField_comm_iterate_antiholomorphicLeftField a b k f hf, ih _ (Sm_rightElementaryField hf a b), ← Function.iterate_succ_apply]

theorem bound_rightElementaryField {N : ℕ} {f : Fn} (hf : Sm f) {B : ℝ} (hB : PBk (N + 1) f B) (a b : Fin n) : PBk N (rightElementaryField a b f) B := by
  intro w hw x hx
  have e1 : li (single a b I) f = fld (a, b, true) f := by simp [fld]
  have e2 : li (single a b (1 : ℂ)) f = fld (a, b, false) f := by simp [fld]
  unfold rightElementaryField
  rw [e1, e2, wordDeriv_smul₂ (smooth_smul_add₃ (Sm_fld_of_Sm₂ hf _) (Sm_fld_of_Sm₂ hf _) _), wordDeriv_smul_add₂ (Sm_fld_of_Sm₂ hf _) (Sm_fld_of_Sm₂ hf _)]
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  have t1 := derivBound_basisField hB (a, b, true) w hw x hx
  have t2 := derivBound_basisField hB (a, b, false) w hw x hx
  rw [norm_mul]
  have t3 : ‖I * wordDerivative w (fld (a, b, true) f) x + wordDerivative w (fld (a, b, false) f) x‖ ≤ 2 * B := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul]; linarith
  have h2 : ‖(2 : ℂ)⁻¹‖ = 2⁻¹ := by simp
  rw [h2]
  linarith

theorem bound_iterate_rightElementaryField (a b : Fin n) (k : ℕ) : ∀ (N : ℕ) (f : Fn), Sm f → ∀ B, PBk (N + k) f B → PBk N ((rightElementaryField a b)^[k] f) B := by
  induction k with
  | zero => intro N f _ B hB; exact hB
  | succ k ih =>
    intro N f hf B hB
    rw [Function.iterate_succ_apply]
    exact ih N _ (Sm_rightElementaryField hf a b) B (bound_rightElementaryField hf (by rw [← add_assoc] at hB; exact hB) a b)

theorem iterate_antiholomorphicLeftField_smul_add (a b : Fin n) (k : ℕ) : ∀ f f' : Fn, Sm f → Sm f' → ∀ c : ℂ, (antiholomorphicLeftField a b)^[k] (c • f + f') = c • (antiholomorphicLeftField a b)^[k] f + (antiholomorphicLeftField a b)^[k] f' := by
  induction k with
  | zero => intro f f' _ _ c; rfl
  | succ k ih =>
    intro f f' hf hf' c
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, Function.iterate_succ_apply, lEb_lin hf hf', ih _ _ (Sm_lEb_of_Sm hf a b) (Sm_lEb_of_Sm hf' a b)]

theorem iterate_antiholomorphicLeftField_mul_right (a b : Fin n) (g : GL (Fin n) ℂ) (k : ℕ) : ∀ f : Fn, (antiholomorphicLeftField a b)^[k] (fun x => f (x * g)) = fun x => (antiholomorphicLeftField a b)^[k] f (x * g) := by
  induction k with
  | zero => intro f; rfl
  | succ k ih =>
    intro f
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : antiholomorphicLeftField a b (fun x => f (x * g)) = fun x => antiholomorphicLeftField a b f (x * g) := by
      funext x
      simp only [antiholomorphicLeftField, lfl, mul_assoc]
    rw [this, ih]

theorem main : St_k1 → LieDerivativeRules → ChainRuleAlongCurve → St_ext → St_D := by
  intro _ _ _ hext n p q k
  refine ⟨?_, fun ℓ hℓ => ⟨fun L => ?_, fun f hf => ?_⟩⟩
  · obtain ⟨J, hJ⟩ := hext (GL (Fin n) ℂ → ℂ) {f | Sm f} (fun f => (antiholomorphicLeftField q p)^[k] f 1) (fun f hf f' hf' c => ⟨smooth_smul_add₃ hf hf' c, by
      show (antiholomorphicLeftField q p)^[k] (c • f + f') 1 = _
      rw [iterate_antiholomorphicLeftField_smul_add q p k f f' hf hf' c]; rfl⟩)
    exact ⟨J, fun f hf => hJ f hf⟩
  · refine ⟨k, 1, fun f hf B hB => ?_⟩
    rw [hℓ f hf.1, iterate_leftField_one_eq_iterate_rightField_one q p k f hf.1, one_mul]
    exact bound_iterate_rightElementaryField q p k 0 f hf.1 B (by rwa [zero_add]) [] le_rfl 1 (by simp [IsUnitaryGL])
  · funext g
    show ℓ (fun x => f (x * g)) = _
    rw [hℓ _ (smooth_translate_right hf g), iterate_antiholomorphicLeftField_mul_right]
    show (antiholomorphicLeftField q p)^[k] f (1 * g) = _
    rw [one_mul]

end GeneralLinearForms.Proofs₂.BolInvariantFields
