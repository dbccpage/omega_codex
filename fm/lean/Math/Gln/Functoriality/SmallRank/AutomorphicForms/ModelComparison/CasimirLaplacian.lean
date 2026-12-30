import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.SO2Invariants
import Gln.Functoriality.SmallRank.AutomorphicForms.MaassForms.GreenFormula
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.MatrixGroups
import Gln.Functoriality.SmallRank.AutomorphicForms.ModelComparison.CuspidalTransport
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.SymplecticFiniteVolume
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open Matrix Filter Topology MeasureTheory UpperHalfPlane
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
open MaassForm
abbrev UpperHalfPlaneSet₄ : Set ℂ := {w | 0 < w.im}
theorem integral_mul_fderiv_upperHalfPlane {c c' η : ℂ → ℂ} {v : ℂ} (hc : ContinuousOn c UpperHalfPlaneSet₄) (hc' : ContinuousOn c' UpperHalfPlaneSet₄)
    (d : ∀ w ∈ UpperHalfPlaneSet₄, HasLineDerivAt ℝ c (c' w) w v) (h : IsComplexTestFunction η) :
    ∫ w, c w * fderiv ℝ η w v = -∫ w, c' w * η w :=
  integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (B := ContinuousLinearMap.mul ℝ ℂ)
    (h.int hc') ((h.d v).int hc) (h.int hc) (fun w hw => d w (h.sub hw))
    fun w _ => (h.sm.differentiable (by simp) w).hasFDerivAt.hasLineDerivAt v
theorem weak' {c c1 c11 c2 c22 η : ℂ → ℂ} {μ : ℂ} (h0 : ContinuousOn c UpperHalfPlaneSet₄) (h1 : ContinuousOn c1 UpperHalfPlaneSet₄)
    (h11 : ContinuousOn c11 UpperHalfPlaneSet₄) (h2 : ContinuousOn c2 UpperHalfPlaneSet₄) (h22 : ContinuousOn c22 UpperHalfPlaneSet₄)
    (d1 : ∀ w ∈ UpperHalfPlaneSet₄, HasLineDerivAt ℝ c (c1 w) w 1) (d11 : ∀ w ∈ UpperHalfPlaneSet₄, HasLineDerivAt ℝ c1 (c11 w) w 1)
    (d2 : ∀ w ∈ UpperHalfPlaneSet₄, HasLineDerivAt ℝ c (c2 w) w Complex.I)
    (d22 : ∀ w ∈ UpperHalfPlaneSet₄, HasLineDerivAt ℝ c2 (c22 w) w Complex.I)
    (e : ∀ w ∈ UpperHalfPlaneSet₄, -(w.im : ℂ) ^ 2 * (c11 w + c22 w) = μ * c w) (h : IsComplexTestFunction η) :
    -∫ w, c w * Laplacian.laplacian η w = μ * ∫ w, c w * (η w / (w.im : ℂ) ^ 2) := by
  simp only [h.lap, mul_add]
  rw [integral_add (((h.d _).d _).int h0) (((h.d _).d _).int h0), integral_mul_fderiv_upperHalfPlane h0 h1 d1 (h.d _), integral_mul_fderiv_upperHalfPlane h0 h2 d2 (h.d _),
    integral_mul_fderiv_upperHalfPlane h1 h11 d11 h, integral_mul_fderiv_upperHalfPlane h2 h22 d22 h, neg_neg, neg_neg, ← integral_add (h.int h11) (h.int h22),
    ← integral_neg, ← integral_const_mul]
  congr 1
  ext w
  by_cases z : η w = 0
  · simp [z]
  have hw : 0 < w.im := h.sub (subset_tsupport η z)
  have := e w hw
  have n : (w.im : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  field_simp
  linear_combination this
theorem eig_uniq {c : ℂ → ℂ} {a b : ℂ} (h0 : ContinuousOn c UpperHalfPlaneSet₄) {w} (hw : w ∈ UpperHalfPlaneSet₄) (hn : c w ≠ 0)
    (h : ∀ η, IsComplexTestFunction η → a * ∫ w, c w * (η w / (w.im : ℂ) ^ 2) = b * ∫ w, c w * (η w / (w.im : ℂ) ^ 2)) : a = b := by
  by_contra ne
  have hc : ContinuousOn (fun w => c w / (w.im : ℂ) ^ 2) UpperHalfPlaneSet₄ := h0.div (by fun_prop)
    fun w hw => pow_ne_zero 2 (by exact_mod_cast ne_of_gt hw)
  have := isOpenU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hc.locallyIntegrableOn isOpenU.measurableSet) fun g a b s => by
      have := h (fun w => (g w : ℂ)) ⟨Complex.ofRealCLM.contDiff.comp a, b.comp_left (g := Complex.ofReal) rfl,
        (tsupport_comp_subset (g := Complex.ofReal) rfl g).trans s⟩
      rw [← (mul_eq_mul_right_iff.1 this).resolve_left ne]
      congr 1; ext w; simp; ring
  have := Measure.eqOn_open_of_ae_eq (g := fun _ => 0) ((ae_restrict_iff' isOpenU.measurableSet).2 this)
    isOpenU hc continuousOn_const hw
  exact div_ne_zero hn (pow_ne_zero 2 (by exact_mod_cast ne_of_gt hw)) this
def sec (w : ℂ) : G2R := matrixExpGL HalfCartanMatrixElement (-Real.log w.im) * matrixExpGL UpperNilpotentMatrix (-w.re)
variable {P Φ} (S : Sys P Φ) {u : G2R → ℂ}
include S
theorem Sys.dx (h : u ∈ P) (w : ℂ) :
    HasLineDerivAt ℝ (fun w => Φ u (sec w)) (-Φ (LieDerivativeGL UpperNilpotentMatrix u) (sec w)) w 1 := by
  have := (S.der h UpperNilpotentMatrix (sec w)).scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)
  refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp [sec, mul_assoc, ← expG_add, add_comm]
theorem Sys.dy (h : u ∈ P) {w : ℂ} (hw : w ∈ UpperHalfPlaneSet₄) : HasLineDerivAt ℝ (fun w => Φ u (sec w))
    ((-Φ (LieDerivativeGL HalfCartanMatrixElement u) (sec w) + w.re * Φ (LieDerivativeGL UpperNilpotentMatrix u) (sec w)) / w.im) w Complex.I := by
  have hw : 0 < w.im := hw
  have l : HasDerivAt (fun t : ℝ => -(Real.log (w.im + t) - Real.log w.im)) (-(w.im)⁻¹) 0 := by
    simpa using ((((hasDerivAt_id (0 : ℝ)).const_add w.im).log (by simpa using hw.ne')).sub_const _).fun_neg
  have := (S.der h ((matrixExpGL UpperNilpotentMatrix w.re).val * HalfCartanMatrixElement * ((matrixExpGL UpperNilpotentMatrix w.re)⁻¹).val) (sec w)).scomp_of_eq (0 : ℝ) l (by simp)
  have e : (matrixExpGL UpperNilpotentMatrix w.re).val * HalfCartanMatrixElement * ((matrixExpGL UpperNilpotentMatrix w.re)⁻¹).val = HalfCartanMatrixElement + (-w.re) • UpperNilpotentMatrix := by
    rw [← expG_neg, exp_N, exp_N]
    ext i j; fin_cases i <;> fin_cases j <;> simp [HalfCartanMatrixElement, UpperNilpotentMatrix, mul_apply]; ring
  simp only [expG_conj, Function.comp_def] at this
  rw [e, LD_add_left (S.sm h), LD_smul_left (S.sm h), map_add, map_smul] at this
  refine (this.congr_deriv (by simp; ring)).congr_of_eventuallyEq (.of_forall fun t => ?_)
  simp only [sec, expG_neg UpperNilpotentMatrix, mul_assoc, inv_mul_cancel_left]
  rw [← mul_assoc, ← expG_add]
  congr 3
  simp
  ring
theorem Sys.rel (h : u ∈ P) {w : ℂ} (hw : w ∈ UpperHalfPlaneSet₄) : Φ (LieDerivativeGL LowerNilpotentMatrix u) (sec w) =
    (w.re ^ 2 + w.im ^ 2) * Φ (LieDerivativeGL UpperNilpotentMatrix u) (sec w) - 2 * w.re * Φ (LieDerivativeGL HalfCartanMatrixElement u) (sec w) := by
  have hw : 0 < w.im := hw
  have l := S.map_lieDerivativeGL_conj_rotation_eq_zero h (sec w)
  have : ((sec w)⁻¹).val * RotationGeneratorMatrix * (sec w).val =
      ((w.re ^ 2 + w.im ^ 2) / w.im) • UpperNilpotentMatrix + ((-2 * w.re / w.im) • HalfCartanMatrixElement + (-1 / w.im) • LowerNilpotentMatrix) := by
    rw [mul_assoc, Units.inv_mul_eq_iff_eq_mul, sec, Units.val_mul, exp_N, HalfCartanMatrixElement, exp_D]
    have x : w.im = Real.exp (-Real.log w.im * (-1 / 2)) * (Real.exp (-Real.log w.im * (1 / 2)))⁻¹ := by
      rw [← Real.exp_neg, ← Real.exp_add, ← Real.exp_log hw]; congr 1; simp; ring
    have p := Real.exp_ne_zero (-Real.log w.im * (-1 / 2))
    have q := Real.exp_ne_zero (-Real.log w.im * (1 / 2))
    generalize Real.exp (-Real.log w.im * (-1 / 2)) = a at *
    generalize Real.exp (-Real.log w.im * (1 / 2)) = b at *
    rw [x]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_apply, RotationGeneratorMatrix, UpperNilpotentMatrix, LowerNilpotentMatrix] <;> field_simp <;> ring
  rw [this, LD_add_left (S.sm h), LD_add_left (S.sm h), LD_smul_left (S.sm h), LD_smul_left (S.sm h), LD_smul_left (S.sm h)] at l
  simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at l
  have n : (w.im : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  push_cast at l
  field_simp at l
  linear_combination -l
theorem Sys.lam (hc : ∀ u ∈ P, ContinuousOn (fun w => Φ u (sec w)) UpperHalfPlaneSet₄) (h : u ∈ P) {μ lam : ℂ}
    (e : CasimirGL2 u = -μ • u) {c : ℍ → ℂ} (we : WeakEig lam c)
    (hcu : ∀ w ∈ UpperHalfPlaneSet₄, c (ofComplex w) = star (Φ u (sec w))) {w} (hw : w ∈ UpperHalfPlaneSet₄) (hn : Φ u (sec w) ≠ 0) :
    lam = star μ := by
  have a := S.ld h HalfCartanMatrixElement
  have n := S.ld h UpperNilpotentMatrix
  have i : ∀ w ∈ UpperHalfPlaneSet₄, (w.im : ℂ) ≠ 0 := fun w hw => by exact_mod_cast ne_of_gt hw
  have st {f f' : ℂ → ℂ} {v} (d : ∀ w ∈ UpperHalfPlaneSet₄, HasLineDerivAt ℝ f (f' w) w v) :
      ∀ w ∈ UpperHalfPlaneSet₄, HasLineDerivAt ℝ (fun w => star (f w)) (star (f' w)) w v := fun w hw => HasDerivAt.star (d w hw)
  let G : (G2R → ℂ) → ℂ → ℂ := fun u w => Φ u (sec w)
  let Y : (G2R → ℂ) → ℂ → ℂ := fun u w => (-G (LieDerivativeGL HalfCartanMatrixElement u) w + w.re * G (LieDerivativeGL UpperNilpotentMatrix u) w) / w.im
  have cY : ∀ u ∈ P, ContinuousOn (Y u) UpperHalfPlaneSet₄ := fun u h =>
    ((hc _ (S.ld h _)).neg.add (ContinuousOn.mul (by fun_prop) (hc _ (S.ld h _)))).div (by fun_prop) i
  refine eig_uniq (c := fun w => star (G u w)) (hc u h).star hw (by simpa using hn) fun η t => ?_
  have r1 := t.congr hcu
  rw [← weak' (μ := star μ) (c1 := fun w => star (-G (LieDerivativeGL UpperNilpotentMatrix u) w)) (c11 := fun w => star (- -G (LieDerivativeGL UpperNilpotentMatrix (LieDerivativeGL UpperNilpotentMatrix u)) w))
    (c2 := fun w => star (Y u w)) (c22 := fun w => star ((-Y (LieDerivativeGL HalfCartanMatrixElement u) w + w.re * Y (LieDerivativeGL UpperNilpotentMatrix u) w - Y u w) / w.im))
    (hc u h).star (hc _ n).neg.star (hc _ (S.ld n _)).neg.neg.star (cY u h).star
    ((((cY _ a).neg.add (ContinuousOn.mul (by fun_prop) (cY _ n))).sub (cY u h)).div (by fun_prop) i).star
    (st fun w _ => S.dx h w) (st fun w _ => HasDerivAt.neg (S.dx n w)) (st fun w hw => S.dy h hw)
    (st fun w hw => ?_) (fun w hw => ?_) t]
  · have k (θ : ℂ → ℂ) (z : ∀ w, η =ᶠ[𝓝 w] 0 → θ w = 0) :
        (fun w => c (ofComplex w) * θ w) = fun w => star (G u w) * θ w := funext fun w => by
      by_cases x : w ∈ tsupport η
      · rw [hcu w (t.sub x)]
      · simp [z w (notMem_tsupport_iff_eventuallyEq.1 x)]
    rw [← k _ fun w x => by simp [x.eq_of_nhds], ← k _ fun w x => by
      rw [(InnerProductSpace.laplacian_congr_nhds x).eq_of_nhds,
        IsComplexTestFunction.lap (η := 0) ⟨contDiff_const, HasCompactSupport.zero, by simp⟩]; simp]
    exact (we η t.sm t.cs t.sub).symm
  · have x : HasDerivAt (fun s : ℝ => (((w + s • Complex.I).im : ℝ) : ℂ)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add w.im).ofReal_comp
    have := ((HasDerivAt.fun_neg (S.dy a hw)).fun_add (HasDerivAt.const_mul (w.re : ℂ) (S.dy n hw))).fun_div x
      (by simpa using i w hw)
    refine (this.congr_deriv ?_).congr_of_eventuallyEq (.of_forall fun s => by simp [Y, G])
    have := i w hw
    simp only [Y, G, zero_smul, add_zero]
    field_simp
  · have NM : UpperNilpotentMatrix * LowerNilpotentMatrix - LowerNilpotentMatrix * UpperNilpotentMatrix = (2 : ℝ) • HalfCartanMatrixElement := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [HalfCartanMatrixElement, UpperNilpotentMatrix, LowerNilpotentMatrix, mul_apply]
    have AN : HalfCartanMatrixElement * UpperNilpotentMatrix - UpperNilpotentMatrix * HalfCartanMatrixElement = UpperNilpotentMatrix := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [HalfCartanMatrixElement, UpperNilpotentMatrix, LowerNilpotentMatrix, mul_apply]
    have e1 := congrFun (congrArg Φ e) (sec w)
    have e2 := congrFun (congrArg Φ (LD_LD_commutator (S.sm h) HalfCartanMatrixElement UpperNilpotentMatrix)) (sec w)
    have e3 := S.rel n hw
    rw [CasimirGL2, LD_LD_commutator (S.sm h) UpperNilpotentMatrix LowerNilpotentMatrix, NM, LD_smul_left (S.sm h)] at e1
    rw [AN] at e2
    simp only [map_add, map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
    have := i w hw
    have f : -(w.im : ℂ) ^ 2 * (- -G (LieDerivativeGL UpperNilpotentMatrix (LieDerivativeGL UpperNilpotentMatrix u)) w +
        (-Y (LieDerivativeGL HalfCartanMatrixElement u) w + w.re * Y (LieDerivativeGL UpperNilpotentMatrix u) w - Y u w) / w.im) = μ * G u w := by
      simp only [Y, G]
      push_cast at e1
      field_simp
      linear_combination -e1 + e3 - w.re * e2
    simpa using congrArg star f
end AutomorphicRepresentationsGL.CM
end
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
open SymplecticTransfer
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
structure Uni (ν : Measure H) (σ : Submodule ℂ (H → ℂ)) (J : G2R →* H) (P : Submodule ℂ (G2R → ℂ))
    (T : (G2R → ℂ) →ₗ[ℂ] (H → ℂ)) : Prop where
  inv : IsRightInvariantSpace σ
  l2 : ∀ ψ ∈ σ, Continuous ψ ∧ MemLp ψ 2 ν
  nrm : ∀ ψ ∈ σ, ∀ y, eLpNorm (rt y ψ) 2 ν = eLpNorm ψ 2 ν
  cont : Continuous J
  gk : IsGK P
  map : IsGKModuleMap J P σ T
variable {ν : Measure H} [SFinite ν] {σ J P T} (U : Uni ν σ J P T)
include U
theorem Uni.der (ℓ : (H → ℂ) →ₗ[ℂ] ℂ) {C : NNReal} (hℓ : ∀ ψ ∈ σ, ‖ℓ ψ‖ₑ ≤ C * eLpNorm ψ 2 ν) {f} (h : f ∈ P) (X) :
    HasDerivAt (fun t => ℓ (rt (J (matrixExpGL X t)) (T f))) (ℓ (T (LieDerivativeGL X f))) 0 := by
  have h1 := (U.gk f h).2.2.2 X
  have h2 := (U.gk _ h1).2.2.2 X
  have m0 := (U.map _ h).1
  have m1 := (U.map _ h1).1
  have m2 := (U.map _ h2).1
  exact Der.lin (ν := ν) (y := fun t => J (matrixExpGL X t)) (U.cont.comp (exp_cont X)) (fun s t => by rw [expG_add, map_mul])
    ((U.map _ h).2.2 X) ((U.map _ h1).2.2 X) (U.l2 _ m1).1 (U.l2 _ m2).1 (fun s => (U.nrm _ m2 _).le)
    (U.l2 _ m2).2.eLpNorm_ne_top U.inv m0 m1 ℓ hℓ
omit U in
def phi (J : G2R →* H) (ℓ : (H → ℂ) →ₗ[ℂ] ℂ) (T : (G2R → ℂ) →ₗ[ℂ] (H → ℂ)) : (G2R → ℂ) →ₗ[ℂ] (G2R → ℂ) :=
  LinearMap.pi fun h => ℓ ∘ₗ rtL (J h) ∘ₗ T
omit U in
theorem rightTranslate_rightTranslate₃ (a b : H) (f : H → ℂ) : rt a (rt b f) = rt (a * b) f := by ext; simp [rt, mul_assoc]
theorem Uni.sys (ℓ : (H → ℂ) →ₗ[ℂ] ℂ) {C : NNReal} (hℓ : ∀ ψ ∈ σ, ‖ℓ ψ‖ₑ ≤ C * eLpNorm ψ 2 ν)
    (hK : ∀ ψ ∈ σ, ∀ θ, ℓ (rt (J (rot θ)) ψ) = ℓ ψ) : Sys P (phi J ℓ T) := by
  refine ⟨U.gk, fun f h => ⟨trivial, fun k hk => funext fun g => ?_, fun X g => ?_⟩, fun f h θ g => ?_⟩
  · show ℓ (rt (J g) (T (rt k f))) = ℓ (rt (J (g * k)) (T f))
    rw [(U.map f h).2.1 k hk, rightTranslate_rightTranslate₃, map_mul]
  · have := U.der (ℓ ∘ₗ rtL (J g)) (C := C)
      (fun ψ m => (hℓ _ (U.inv _ _ m)).trans (by rw [U.nrm ψ m])) h X
    simp only [LinearMap.comp_apply, rightTranslateLinear_apply, rightTranslate_rightTranslate₃, ← map_mul] at this
    exact this
  · show ℓ (rt (J (rot θ * g)) (T f)) = ℓ (rt (J g) (T f))
    rw [map_mul, ← rightTranslate_rightTranslate₃, hK _ (U.inv _ _ (U.map f h).1)]
theorem Uni.real {f} (h : f ∈ P) (h0 : eLpNorm (T f) 2 ν ≠ 0) {μ : ℂ} (e : CasimirGL2 f = μ • f) : star μ = μ := by
  let τ0 : σ →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun ψ => (U.l2 _ ψ.2).2.toLp _
      map_add' := fun a b => MemLp.toLp_add _ _
      map_smul' := fun c a => MemLp.toLp_const_smul _ _ }
  obtain ⟨τ, hτ⟩ := τ0.exists_extend
  have nτ : ∀ ψ ∈ σ, ‖τ ψ‖ₑ = eLpNorm ψ 2 ν := fun ψ m => by
    rw [show τ ψ = τ0 ⟨ψ, m⟩ from LinearMap.congr_fun hτ ⟨ψ, m⟩]; exact Lp.enorm_toLp (U.l2 _ m).2
  have n2 (y) : ∀ ψ ∈ σ, ‖τ (rt y ψ)‖ = ‖τ ψ‖ := fun ψ m => by
    rw [← toReal_enorm, nτ _ (U.inv _ _ m), U.nrm _ m, ← nτ _ m, toReal_enorm]
  have iv (y) {a b} (ha : a ∈ σ) (hb : b ∈ σ) : inner ℂ (τ (rt y a)) (τ (rt y b)) = inner ℂ (τ a) (τ b) := by
    simp only [inner_eq_sum_norm_sq_div_four, ← rightTranslateLinear_apply, ← map_smul, ← map_add, ← map_sub]
    simp only [rightTranslateLinear_apply]
    rw [n2 _ _ (add_mem ha hb), n2 _ _ (sub_mem ha hb), n2 _ _ (add_mem ha (σ.smul_mem _ hb)),
      n2 _ _ (sub_mem ha (σ.smul_mem _ hb))]
  have d (b : Lp ℂ 2 ν) {f} (h : f ∈ P) (X) := U.der (innerₛₗ ℂ b ∘ₗ τ) (C := ‖b‖₊) (fun ψ m => by
    rw [← nτ ψ m]
    exact ENNReal.coe_le_coe.2 (nnnorm_inner_le_nnnorm b (τ ψ))) h X
  have sk {f g} (hf : f ∈ P) (hg : g ∈ P) (X) :
      inner ℂ (τ (T g)) (τ (T (LieDerivativeGL X f))) = -inner ℂ (τ (T (LieDerivativeGL X g))) (τ (T f)) := by
    have a := d (τ (T g)) hf X
    have b := ((d (τ (T f)) hg X).scomp_of_eq (0 : ℝ) (hasDerivAt_neg (0 : ℝ)) (by simp)).star
    refine a.unique ((b.congr_deriv (by simp)).congr_of_eventuallyEq (.of_forall fun t => ?_))
    simp only [LinearMap.comp_apply, innerₛₗ_apply_apply, Function.comp_apply, RCLike.star_def, inner_conj_symm]
    rw [← iv (J (matrixExpGL X (-t))) (U.map g hg).1 (U.inv _ _ (U.map f hf).1), rightTranslate_rightTranslate₃, ← map_mul, ← expG_add,
      neg_add_cancel, expG_zero, map_one, show rt 1 (T f) = T f by ext; simp [rt]]
  have l (X) := (U.gk f h).2.2.2 X
  have : inner ℂ (τ (T f)) (τ (T (CasimirGL2 f))) = inner ℂ (τ (T (CasimirGL2 f))) (τ (T f)) := by
    simp only [CasimirGL2, map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      sk (l _) h, sk h (l _), neg_neg]
    simp [map_ofNat]; ring
  rw [e, map_smul, map_smul, inner_smul_left, inner_smul_right] at this
  refine (mul_right_cancel₀ (fun z => h0 ?_) this).symm
  rw [← nτ _ (U.map f h).1, inner_self_eq_zero.1 z, enorm_zero]
omit U in
theorem Sys.nz {Φ} (S : Sys P Φ) (hZ : ∀ f ∈ P, ∀ g t, Φ f (g * matrixExpGL 1 t) = Φ f g) {f} (h : f ∈ P) (h0 : Φ f ≠ 0) :
    ∃ f ∈ P, ∃ w ∈ UpperHalfPlaneSet₄, Φ f (sec w) ≠ 0 := by
  obtain ⟨g, hg⟩ := Function.ne_iff.1 h0
  obtain ⟨θ, b⟩ := exists_mul_cos_add_mul_sin_eq_zero (g.val 1 0) (-g.val 0 0)
  replace hg : Φ f (rot θ * g) ≠ 0 := by rw [S.left f h θ]; exact hg
  have b : (rot θ * g).val 1 0 = 0 := by simp [exp_W, mul_apply]; linarith
  generalize rot θ * g = g at hg b
  have d := g.det_ne_zero
  rw [det_fin_two, b, mul_zero, sub_zero, mul_ne_zero_iff] at d
  have ex {x : ℝ} (hx : x ≠ 0) : ∃ s p : ℝ, s * s = 1 ∧ x = s * Real.exp p * Real.exp p := by
    refine ⟨x / |x|, Real.log |x| / 2, ?_, ?_⟩
    · field_simp; simp
    · rw [mul_assoc, ← Real.exp_add, add_halves, Real.exp_log (abs_pos.2 hx)]; field_simp
  obtain ⟨s, p, hs, hp⟩ := ex d.1
  obtain ⟨s', q, hs', hq⟩ := ex d.2
  let k : G2R := ⟨!![s, 0; 0, s'], !![s, 0; 0, s'], by simp [hs, hs', one_fin_two], by simp [hs, hs', one_fin_two]⟩
  have hk : k ∈ UnitaryMaximalCompact ℝ (Fin 2) := Loc.mem_unitaryMaximalCompact.2 (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [k, mul_apply, hs, hs'])
  let w : ℂ := ⟨-(g.val 0 1 * s') / (Real.exp p * Real.exp p), Real.exp (2 * (q - p))⟩
  refine ⟨_, (S.gk f h).2.2.1 k hk, w, Real.exp_pos _, ?_⟩
  rw [← hZ _ ((S.gk f h).2.2.1 k hk) _ (p + q), (S.map f h).2.1 k hk]
  convert hg using 1
  refine congrArg (Φ f) (Units.ext ?_)
  show ((sec w * matrixExpGL 1 (p + q)) * k).val = _
  rw [sec, one_fin_two, HalfCartanMatrixElement]
  simp only [Units.val_mul, exp_D, exp_N, w, Real.log_exp]
  rw [show -(2 * (q - p)) * (1 / 2) = p + -q by ring, show -(2 * (q - p)) * (-1 / 2) = q + -p by ring]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [k, mul_apply, Real.exp_add, Real.exp_neg, b, hp, hq] <;> field_simp
  linear_combination g.val 0 1 * hs'
end AutomorphicRepresentationsGL.CM
end
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open NumberField Matrix Filter Topology MeasureTheory UpperHalfPlane
open scoped MatrixGroups
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
open SymplecticTransfer MaassForm
open AdelicSymplecticBasics (Pl)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} (hA : T.HeckeAbs)
abbrev o2 : Fin 2 ≃o Fin 2 := OrderIso.refl _
def RealPlaceInclusion₂ (w : RP F) : G2R →* AdelicGL2NormOne F S0 := (pE o2 hA).comp (jR w)
theorem continuous_scalarExp {n : ℕ} : Continuous (Loc.aa : ℝ → AutomorphicRepresentationsGL.GA F (Fin n)) := by
  have s {A : Type} [CommRing A] [TopologicalSpace A] :
      Continuous (GeneralLinearGroup.scalar (Fin n) : Aˣ → GL (Fin n) A) :=
    Units.continuous_map ((continuous_pi fun _ => continuous_id).matrix_diagonal)
  have c := Loc.continuous_realExpIdele₂ (K := F)
  exact ((continuous_pi fun w => s.comp ((continuous_apply w).comp c.fst.fst)).prodMk
    (continuous_pi fun w => s.comp ((continuous_apply w).comp c.fst.snd))).prodMk (s.comp c.snd)
theorem continuous_JJ (w : RP F) : Continuous (RealPlaceInclusion₂ (S0 := S0) hA w) := by
  classical
  have j : Continuous (jR (ι := Fin 2) w) := by
    refine Continuous.prodMk (Continuous.prodMk (continuous_pi fun w' => ?_) continuous_const) continuous_const
    by_cases h : w' = w
    · subst h; simpa using continuous_id'
    · simpa [h] using continuous_const
  have t : Continuous (Loc.tau : AutomorphicRepresentationsGL.GA F (Fin 2) → ℝ) :=
    (((Loc.continuous_ideleNorm₄ hA).comp Loc.continuous_adelicDet₂).log fun g => (Loc.ideleNorm_pos₃ hA _).ne').div_const _
  exact (AdelicGLNormOneEquiv S0 _).continuous.comp (((continuous_scalarExp.comp (t.comp j).neg).mul j).subtype_mk _)
def sl (g : G2R) (h : g.val.det = 1) : SL(2, ℝ) := ⟨g.val, h⟩
variable [Subsingleton (InfinitePlace F)]
instance : Subsingleton (RP F) := inferInstanceAs (Subsingleton {w : InfinitePlace F // w.IsReal})
theorem liftR_sl_JJ (w : RP F) (g h) : IsRealPlaceLift (sl g h) (RealPlaceInclusion₂ (S0 := S0) hA w g) := by
  have : AdelicGLEquiv S0 o2.toEquiv (jR w g) = (realPlaceLift₂ F S0 (sl g h)).1 :=
    Prod.ext (Units.ext (Matrix.ext fun a b => (EE_jR_fst_val_apply S0 o2.toEquiv w g a b).trans
      (Prod.ext (funext fun w' => if_pos (Subsingleton.elim _ _)) rfl))) (EE_snd_eq_one_of_snd_eq_one S0 _ rfl)
  have e : RealPlaceInclusion₂ (S0 := S0) hA w g = realPlaceLift₂ F S0 (sl g h) := by
    rw [← pE_EE_symm o2 hA (realPlaceLift₂ F S0 _), ← this, ContinuousMulEquiv.symm_apply_apply]; rfl
  rw [e]; exact isRealPlaceLift_realPlaceLift _
theorem eq_realInclusion_mul (w : RP F) (g : AutomorphicRepresentationsGL.GA F (Fin 2)) : g = jR w (g.1.1 w) * (1, g.2) := by
  refine Prod.ext (Prod.ext (funext fun w' => ?_) (Subsingleton.elim _ _)) (one_mul _).symm
  obtain rfl := Subsingleton.elim w w'
  simp [jR]
theorem JJ_apply_one_parameter (w : RP F) (t : ℝ) : RealPlaceInclusion₂ (S0 := S0) hA w (matrixExpGL 1 t) = 1 := by
  have : jR w (matrixExpGL 1 t) = (Loc.aa t : AutomorphicRepresentationsGL.GA F (Fin 2)) := by
    rw [eq_realInclusion_mul w (Loc.aa t), show (Loc.aa t : AutomorphicRepresentationsGL.GA F (Fin 2)).2 = 1 from map_one (GeneralLinearGroup.scalar _)]
    refine (congrArg _ (Units.ext ?_)).trans (mul_one _).symm
    rw [one_fin_two, exp_D]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Loc.aa, scA, aI, GeneralLinearGroup.scalar]
  show AdelicGLNormOneEquiv S0 _ (Loc.pr hA (jR w _)) = 1
  rw [this, pr_aa_eq_one, map_one]
theorem irr_ex {H : Type} [Group H] [TopologicalSpace H] [MeasurableSpace H] {Γ 𝒩} {μ : Measure H} {D σ}
    (cu : CuspRep Γ 𝒩 μ D σ) (nrm : ∀ ψ ∈ σ, ∀ y, eLpNorm (rt y ψ) 2 (μ.restrict D) = eLpNorm ψ 2 (μ.restrict D))
    (ℓ : (H → ℂ) →ₗ[ℂ] ℂ) {C : NNReal} (bd : ∀ ψ ∈ σ, ‖ℓ ψ‖ₑ ≤ C * eLpNorm ψ 2 (μ.restrict D))
    (h0 : ∃ ψ ∈ σ, ℓ ψ ≠ 0) {ψ} (m : ψ ∈ σ) (n : ψ ≠ 0) : ∃ g, ℓ (rt g ψ) ≠ 0 := by
  by_contra! z
  have rr (a b : H) (f : H → ℂ) : rt a (rt b f) = rt (a * b) f := by ext; simp [rt, mul_assoc]
  let σ' := σ ⊓ ⨅ g, LinearMap.ker (ℓ ∘ₗ rtL g)
  have ms {ψ} : ψ ∈ σ' ↔ ψ ∈ σ ∧ ∀ g, ℓ (rt g ψ) = 0 := by simp [σ']
  have ci : ClosedInv Γ 𝒩 μ D σ' := by
    refine ⟨fun ψ m => cu.1.1 m.1, fun y ψ m => ms.2 ⟨cu.1.2.1 _ _ m.1, fun g => by
      rw [rr, (ms.1 m).2]⟩, fun φ c a => ?_⟩
    have m : φ ∈ σ := cu.1.2.2 φ c fun ε hε => let ⟨φ', a, b⟩ := a ε hε; ⟨φ', a.1, b⟩
    refine ms.2 ⟨m, fun g => ?_⟩
    refine enorm_eq_zero.1 (le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) zero_le)
    obtain ⟨φ', a, b⟩ := a (ε / (C + 1)) (ENNReal.div_pos (by exact_mod_cast hε.ne') (by finiteness))
    have := bd _ (cu.1.2.1 g _ (sub_mem m a.1))
    rw [nrm _ (sub_mem m a.1), ← rightTranslateLinear_apply, map_sub, map_sub, rightTranslateLinear_apply, rightTranslateLinear_apply, (ms.1 a).2, sub_zero] at this
    rw [zero_add]
    exact this.trans ((mul_le_mul' le_self_add b.le).trans ENNReal.mul_div_le)
  rcases cu.2.2 σ' inf_le_left ci with e | e
  · exact n (e.le (ms.2 ⟨m, z⟩))
  · obtain ⟨ψ, m, n⟩ := h0
    have := (ms.1 (e.ge m)).2 1
    rw [show rt 1 ψ = ψ by ext; simp [rt]] at this
    exact n this
def RR' : (AutomorphicRepresentationsGL.GA F (Fin 2) → ℂ) →ₗ[ℂ] (AdelicGL2NormOne F S0 → ℂ) :=
  LinearMap.funLeft ℂ ℂ fun g => (AdelicGLEquiv S0 o2.toEquiv).symm g.1
theorem restrict_extend₃ (ψ : AdelicGL2NormOne F S0 → ℂ) : RR' (ext o2 hA ψ) = ψ := funext (ext_symm o2 hA ψ)
theorem isLieCompactModuleMap_JJ_of_jR (ρ : CuspFin F S0 (Fin 2)) (w : RP F) {P T} (hT : IsGKModuleMap (jR w) P (C0 o2 hA ρ).1 T) :
    IsGKModuleMap (RealPlaceInclusion₂ hA w) P ρ.ρ (RR' ∘ₗ T) := fun f h => by
  obtain ⟨⟨ψ, m, e⟩, a, b⟩ := hT f h
  have r (g) : RR' (rt g (T f)) = rt (pE o2 hA g) (RR' (S0 := S0) (T f)) := by rw [← e, ← extend_rightTranslate₂, restrict_extend₃, restrict_extend₃]
  refine ⟨by rw [LinearMap.comp_apply, ← e, restrict_extend₃]; exact m, fun k hk => ?_, fun X y => ?_⟩
  · rw [LinearMap.comp_apply, a k hk, r]; rfl
  · exact (b X ((AdelicGLEquiv S0 o2.toEquiv).symm y.1)).congr_of_eventuallyEq
      (.of_forall fun t => (congrFun (r (jR w (matrixExpGL X t))) y).symm)
theorem isLieCompactModuleMap_rightTranslate_comp {H : Type} [Group H] {J : G2R →* H} {P σ T} (hT : IsGKModuleMap J P σ T) (i : IsRightInvariantSpace σ) {g : H}
    (cm : ∀ h, g * J h = J h * g) : IsGKModuleMap J P σ (rtL g ∘ₗ T) := fun f h => by
  obtain ⟨m, a, b⟩ := hT f h
  refine ⟨i _ _ m, fun k hk => ?_, fun X y => ?_⟩
  · ext y; simp [a k hk, rt, mul_assoc, cm]
  · simpa [rt, mul_assoc, cm] using b X (y * g)
theorem setup (ρ : CuspFin F S0 (Fin 2)) (x : HilbertCompletionVector ρ) (h0 : x.Λ ≠ 0) (w : RP F)
    {P} (gk : IsGK P) (hM : Maps (jR w) P (C0 o2 hA ρ).1) : ∃ (T : _) (ℓ : (AdelicGL2NormOne F S0 → ℂ) →ₗ[ℂ] ℂ) (C : NNReal),
    Uni (ρ.m.μ.restrict ρ.m.D) ρ.ρ (RealPlaceInclusion₂ hA w) P T ∧ (∀ ψ m, ℓ ψ = star (x.Λ ⟨ψ, m⟩)) ∧
    (∀ ψ ∈ ρ.ρ, ‖ℓ ψ‖ₑ ≤ C * eLpNorm ψ 2 (ρ.m.μ.restrict ρ.m.D)) ∧ ∃ f ∈ P, phi (RealPlaceInclusion₂ hA w) ℓ T f ≠ 0 := by
  obtain ⟨T, hT, f, hf, f0⟩ := hM
  have := ρ.m.haar
  have := LocalHarmonicAnalysis.unimodL ρ.m
  have cu := ρ.cusp
  have nrm : ∀ ψ ∈ ρ.ρ, ∀ y, eLpNorm (rt y ψ) 2 (ρ.m.μ.restrict ρ.m.D) = eLpNorm ψ 2 (ρ.m.μ.restrict ρ.m.D) :=
    fun ψ m y => WhittakerL2Bounds.eLpNorm_mul_right_restrict ρ.m.fd (cu.1.1 m).2.1 y
  let ℓ0 : ρ.ρ →ₗ[ℂ] ℂ :=
    { toFun := fun ψ => star (x.Λ ψ)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp [map_smulₛₗ] }
  obtain ⟨ℓ, hℓ⟩ := ℓ0.exists_extend
  have eℓ (ψ) (m : ψ ∈ ρ.ρ) : ℓ ψ = star (x.Λ ⟨ψ, m⟩) := LinearMap.congr_fun hℓ ⟨ψ, m⟩
  obtain ⟨C, hC⟩ := x.bd
  have bd : ∀ ψ ∈ ρ.ρ, ‖ℓ ψ‖ₑ ≤ C * eLpNorm ψ 2 (ρ.m.μ.restrict ρ.m.D) := fun ψ m => by
    rw [eℓ ψ m]; simpa [enorm] using hC ⟨ψ, m⟩
  have G := isLieCompactModuleMap_JJ_of_jR hA ρ w hT
  obtain ⟨g, hg⟩ := irr_ex cu nrm ℓ bd (by
    obtain ⟨ψ, n⟩ := DFunLike.ne_iff.1 h0
    exact ⟨ψ.1, ψ.2, by rw [eℓ _ ψ.2]; simpa using n⟩) (G f hf).1 (fun z => f0 (by
    obtain ⟨ψ, m, e⟩ := (hT f hf).1
    rw [LinearMap.comp_apply, ← e, restrict_extend₃] at z
    rw [← e, z, map_zero]))
  obtain ⟨g, rfl⟩ : ∃ g', pE o2 hA g' = g := ⟨_, pE_EE_symm o2 hA g⟩
  refine ⟨rtL (pE o2 hA (1, g.2)) ∘ₗ RR' ∘ₗ T, ℓ, C, ⟨cu.1.2.1, fun ψ m => ⟨(cu.1.1 m).1, (cu.1.1 m).2.2.1⟩, nrm,
    continuous_JJ hA w, gk, isLieCompactModuleMap_rightTranslate_comp G cu.1.2.1 fun h => ?_⟩, eℓ, bd, f, hf, fun z => hg ?_⟩
  · exact (map_mul _ _ _).symm.trans ((congrArg _ (by simp [jR])).trans (map_mul (pE o2 hA) (jR w h) _))
  · have := congrFun z (g.1.1 w)
    rw [eq_realInclusion_mul w g, map_mul, ← rightTranslate_rightTranslate₃]
    exact this
theorem rotation_smul_I {g : G2R} {h} {c s : ℝ} (e : g.val = !![c, s; -s, c]) : sl g h • I = I := by
  refine UpperHalfPlane.ext ?_
  have d : c * c + s * s = 1 := by rw [e] at h; simpa using h
  have n : (-s * Complex.I + c : ℂ) ≠ 0 := fun z => by
    have := Complex.ext_iff.1 z
    simp at this; simp [this] at d
  rw [coe_specialLinearGroup_apply]
  simp only [sl, e]
  simp only [of_apply, cons_val', cons_val_zero, cons_val_one, cons_val_fin_one, Algebra.algebraMap_self,
    RingHom.id_apply, coe_I, Complex.ofReal_neg]
  rw [div_eq_iff n]
  linear_combination s * Complex.I_mul_I
theorem fin' {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H] [BorelSpace H]
    {ν : Measure H} [SFinite ν] {σ J P T} (U : Uni ν σ J P T) {ℓ : (H → ℂ) →ₗ[ℂ] ℂ} {C : NNReal} {lam : ℂ}
    (bd : ∀ ψ ∈ σ, ‖ℓ ψ‖ₑ ≤ C * eLpNorm ψ 2 ν) {f} (hf : f ∈ P) (nz : phi J ℓ T f ≠ 0)
    (hZ : ∀ t, J (matrixExpGL 1 t) = 1) (key : ∀ ψ ∈ σ, ∃ c : ℍ → ℂ, Continuous c ∧ WeakEig lam c ∧ ∀ (g : G2R) h,
      ℓ (rt (J g⁻¹) ψ) = star (c (sl g h • I))) :
    (¬ ∀ f ∈ P, NoFix f) ∧ ∀ μ : ℂ, (∀ f ∈ P, CasimirGL2 f = -μ • f) → lam = μ := by
  have S := U.sys ℓ bd fun ψ m θ => by
    obtain ⟨c, -, -, d⟩ := key ψ m
    have s := Real.sin_sq_add_cos_sq θ
    have a := d (rot (-θ)) (by rw [exp_W]; simp; linarith)
    have b := d 1 (by simp)
    rw [show (rot (-θ))⁻¹ = rot θ by rw [rot, expG_neg, inv_inv]] at a
    rw [inv_one, map_one, show rt 1 ψ = ψ by ext; simp [rt]] at b
    rw [a, b]
    rw [rotation_smul_I (exp_W (-θ)), rotation_smul_I (c := 1) (s := 0) (by simp [one_fin_two])]
  refine ⟨fun n => nz (S.vanish n hf), fun μ hμ => ?_⟩
  have k2 : ∀ u ∈ P, ∃ c : ℍ → ℂ, Continuous c ∧ WeakEig lam c ∧ ∀ z ∈ UpperHalfPlaneSet₄,
      c (ofComplex z) = star (phi J ℓ T u (sec z)) := fun u h => by
    obtain ⟨c, a, b, d⟩ := key _ (U.map u h).1
    refine ⟨c, a, b, fun z hz => ?_⟩
    have e : ((sec z)⁻¹).val = !![Real.exp (Real.log z.im / 2), z.re * (Real.exp (Real.log z.im / 2))⁻¹;
        0, (Real.exp (Real.log z.im / 2))⁻¹] := by
      rw [sec, _root_.mul_inv_rev, ← expG_neg, ← expG_neg, Units.val_mul, exp_N, HalfCartanMatrixElement, exp_D, ← Real.exp_neg]
      ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply] <;> ring_nf <;> simp
    have := d (sec z)⁻¹ (by rw [e]; simp)
    rw [inv_inv] at this
    refine Eq.trans ?_ (congrArg star this).symm
    rw [star_star]
    refine congrArg c (UpperHalfPlane.ext ?_)
    rw [coe_specialLinearGroup_apply, coe_ofComplex_of_im_pos hz]
    simp only [sl, e]
    have y : (z.im : ℂ) = Real.exp (Real.log z.im / 2) * Real.exp (Real.log z.im / 2) := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, add_halves, Real.exp_log hz]
    have n := Real.exp_ne_zero (Real.log z.im / 2)
    generalize Real.exp (Real.log z.im / 2) = r at y n ⊢
    have : (r : ℂ) ≠ 0 := by exact_mod_cast n
    simp
    field_simp
    rw [← z.re_add_im, y]; simp; ring
  obtain ⟨u, hu, z, hz, hn⟩ := S.nz (fun f h g t => by
    show ℓ (rt (J _) _) = ℓ (rt (J _) _)
    rw [map_mul, hZ, mul_one]) hf nz
  obtain ⟨c, -, b, d⟩ := k2 u hu
  have l := S.lam (fun u h => by
    obtain ⟨c, a, -, d⟩ := k2 u h
    refine ((a.comp_continuousOn fun z hz => (contMDiffAt_ofComplex (n := 0)
      hz).continuousAt.continuousWithinAt).star).congr fun z hz => ?_
    simp [d z hz]) hu (hμ u hu) b d hz hn
  have r := U.real hu (fun e => hn (enorm_eq_zero.1 (le_antisymm ((bd _ (U.inv _ _ (U.map u hu).1)).trans
    (by rw [U.nrm _ (U.map u hu).1, e, mul_zero])) zero_le))) (hμ u hu)
  rw [l, ← neg_inj, ← star_neg, r]
theorem main (ρ : CuspFin F S0 (Fin 2)) (x : HilbertCompletionVector ρ) {lam : ℂ} (h0 : x.Λ ≠ 0) (hw : x.IsWeightZeroVector lam) (w : RP F)
    {P} (gk : IsGK P) (hM : Maps (jR w) P (C0 o2 hA ρ).1) :
    (¬ ∀ f ∈ P, NoFix f) ∧ ∀ μ : ℂ, (∀ f ∈ P, CasimirGL2 f = -μ • f) → lam = μ := by
  obtain ⟨T, ℓ, C, U, eℓ, bd, f, hf, nz⟩ := setup hA ρ x h0 w gk hM
  have fm : IsFiniteMeasure (ρ.m.μ.restrict ρ.m.D) := ⟨by simpa using LocalHarmonicAnalysis.symplectic_finite_volume F S0 ρ.m⟩
  have : SigmaFinite (ρ.m.μ.restrict ρ.m.D) := @IsFiniteMeasure.toSigmaFinite _ _ _ fm
  have : SFinite (ρ.m.μ.restrict ρ.m.D) := @instSFiniteOfSigmaFinite _ _ _ this
  have key (ψ) (m : ψ ∈ ρ.ρ) : ∃ c : ℍ → ℂ, Continuous c ∧ WeakEig lam c ∧ ∀ (g : G2R) h,
      ℓ (rt (RealPlaceInclusion₂ hA w g⁻¹) ψ) = star (c (sl g h • I)) := by
    obtain ⟨c, a, b, d⟩ := hw ⟨ψ, m⟩
    exact ⟨c, a, b, fun g h => by rw [← d _ _ (liftR_sl_JJ hA w g h), map_inv, eℓ _ (U.inv _ _ m)]; rfl⟩
  exact fin' U bd hf nz (JJ_apply_one_parameter hA w) key
end AutomorphicRepresentationsGL.CM
end
end
section
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.unusedSimpArgs false
open NumberField Matrix Filter Topology MeasureTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace AutomorphicRepresentationsGL.CM
open SymplecticTransfer MaassForm SymmetricPowerDeduction
open AdelicSymplecticBasics (Pl)
variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {S0 : Finset (Pl F)} (hA : T.HeckeAbs)
  [Subsingleton (InfinitePlace F)]
theorem casimir_eigenvalue_of_realParameter (ρ : CuspFin F S0 (Fin 2)) (x : HilbertCompletionVector ρ) {lam : ℂ} (h0 : x.Λ ≠ 0) (hw : x.IsWeightZeroVector lam) (w : RP F)
    {φ} (h : HasRealParameter (jR w) (C0 o2 hA ρ).1 φ) : ∃ (ε ε' : Bool) (s₁ s₂ : ℂ),
    toRealWeilRep φ = ({(ε, s₁), (ε', s₂)}, 0) ∧ lam = 1 / 4 - ((s₁ - s₂) / 2) ^ 2 := by
  obtain ⟨β, a, ε, hc, -, rfl, hM⟩ := h
  obtain ⟨n, m⟩ := main hA ρ x h0 hw w (isLieKModule_realStandardModule β a ε) hM
  by_cases e : β.blk 0 = β.blk 1
  · refine (n fun f hf => ?_).elim
    have : Fintype.card (β.B (β.blk 0)) = 2 := by
      rw [Fintype.card_subtype, Finset.filter_true_of_mem (by simp [Fin.forall_fin_two, e])]; simp
    rw [hc] at this
    rcases ha : a (β.blk 0) with ⟨c | c, y⟩
    · simp [ha, RI.dim] at this
    · exact std_nofix e ha hf
  · have inj : Function.Injective β.blk := fun i j => by
      fin_cases i <;> fin_cases j <;> simp [e, Ne.symm e]
    have : ∀ i, ∃ c y, a (β.blk i) = (.inl c, y) := fun i => by
      have : Fintype.card (β.B (β.blk i)) = 1 :=
        Fintype.card_eq_one_iff.2 ⟨⟨i, rfl⟩, fun j => Subtype.ext (inj j.2)⟩
      rw [hc] at this
      rcases ha : a (β.blk i) with ⟨c | c, y⟩
      · exact ⟨c, y, rfl⟩
      · simp [ha, RI.dim] at this
    choose c y hy using this
    have ch : realInducingCharacter β a ε = fun i => chR (c i).1.toNat (y i + (c i).2 * Complex.I) := funext fun i => by
      simp only [realInducingCharacter, hy]
    refine ⟨(c 0).1, (c 1).1, y 0 + (c 0).2 * Complex.I, y 1 + (c 1).2 * Complex.I, ?_, m _ fun f hf => ?_⟩
    · have : (Finset.univ : Finset (Fin β.r)).val = {β.blk 0, β.blk 1} := by
        rw [← Finset.map_univ_equiv (Equiv.ofBijective _ ⟨inj, β.surj⟩)]; rfl
      rw [this]
      simp [toRealWeilRep, hy, Multiset.insert_eq_cons, ← Multiset.cons_zero, -Multiset.cons_zero,
        Multiset.filterMap_cons]
      exact ⟨rfl, rfl⟩
    · have := std_le β a ε hf
      rw [ch] at this
      rw [cas_eq_smul_of_mem_prin this, neg_sub]
instance : Subsingleton (InfinitePlace RatAsTotallyRealField.K) := by
  have a := InfinitePlace.card_add_two_mul_card_eq_rank RatAsTotallyRealField.K
  have b := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces RatAsTotallyRealField.K
  have c : Module.finrank ℚ RatAsTotallyRealField.K = 1 := IntermediateField.finrank_bot
  exact Fintype.card_le_one_iff_subsingleton.1 (by omega)
end AutomorphicRepresentationsGL.CM
namespace AutomorphicRepresentationsGL
open CM SymmetricPowerDeduction MaassForm
variable [Fact CharCusp]
theorem realVec (hC : T.Cusps) (hA : T.HeckeAbs) (hI : T.LocInf) {X : GaloisHodgeTateData} (D : AutomorphicComparison.AutomorphicDictionary (world X))
    (hD : ∀ v₀ (ρ : SymplecticTransfer.CuspFin RatAsTotallyRealField.K {v₀} (Fin 2)), (D.cusp RatAsTotallyRealField v₀).cusp ρ 0 = unitaryCuspFormOf hA ρ 0) : RealVec D := by
  intro v₀ ρ x lam w h0 hw
  rw [hD]
  have e := unitaryCuspFormOf_eq hA hC ρ 0 o2
  rw [CC_zero _ _ hC] at e
  have : AutomorphicData.reP ((world X).par (unitaryCuspFormOf hA ρ 0 : UC RatAsTotallyRealField.K)) w = (C0 o2 hA ρ).parR ⟨w, RatAsTotallyRealField.tr.isReal w⟩ := by
    refine (Multiset.map_id' _).trans ?_
    show (unitaryCuspFormOf hA ρ 0).1.2.parR _ = _
    rw [e]
  rw [this]
  exact casimir_eigenvalue_of_realParameter hA ρ x h0 hw _ ((((hI _ _ _).1 _).1 _).2 rfl)
theorem realVec' (hF : FlathTheorem) (hC : T.Cusps) (hA : T.HeckeAbs) (hH : LocalLanglandsGL) (hL : T.LocalComponentsAdmissible) (hI : T.LocInf)
    {X : GaloisHodgeTateData} (D : AutomorphicComparison.AutomorphicDictionary (world X)) (hR) (hD : ∀ v₀, D.cusp RatAsTotallyRealField v₀ = cuspFormDictionary₂ hF hC hA hH hL D.R hR RatAsTotallyRealField {v₀}) :
    RealVec D := realVec hC hA hI D fun v₀ ρ => by rw [hD]; rfl
end AutomorphicRepresentationsGL
end
end
