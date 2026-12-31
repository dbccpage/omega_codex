import Gln.Functoriality.SmallRank.LFunctions.LocalRankinSelberg.MirabolicEmbeddings
open NumberField IsDedekindDomain Matrix Filter Topology MeasureTheory
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace ArtinGaloisProofs.a5_l5
open SymplecticTransfer AdelicSymplecticBasics SymplecticTransfer.LB LocalHarmonicAnalysis LocalHarmonicAnalysis.WeilRepresentationPresentation LocalHarmonicAnalysis.GelfandKazhdan LocalHarmonicAnalysis.MirabolicRankinSelberg
variable {F k : Type} [Field F] [NumberField F] [Field k] [NumberField k] {v : Pl F} {w : Pl k} {d n : ℕ}
  {ψ : AddChar (Fv F v) Circle} {c : ℤ}
  {V E : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup E] [Module ℂ E]
  {π : Representation ℂ (GG n w) V}
structure IsSmoothAdditiveFamily (π : Representation ℂ (GG n w) V) (x : (Fin d → Fv F v) → GG n w) : Prop where
  s : Smooth π
  c : Continuous x
  a : ∀ u w, x (u + w) = x u * x w
variable {x : (Fin d → Fv F v) → GG n w} (H : IsSmoothAdditiveFamily π x)
include H
theorem IsSmoothAdditiveFamily.x0 : x 0 = 1 := (mul_eq_left (a := x 0)).1 (by rw [← H.a, add_zero])
theorem IsSmoothAdditiveFamily.lc (y : V) : IsLocallyConstant fun u => π (x u) y := (GelfandKazhdan.orb_lc H.s y).comp_continuous H.c
theorem IsSmoothAdditiveFamily.int (f : SchwartzBruhatSpace d v) (y : V) (ℓ : V →ₗ[ℂ] ℂ) : Integrable (fun u => f.1 u * ℓ (π (x u) y)) (integralVectorHaar d v) :=
  (f.2.1.mul ((H.lc y).comp ℓ)).continuous.integrable_of_hasCompactSupport f.2.2.mul_right
theorem IsSmoothAdditiveFamily.ex (y : V) (f : SchwartzBruhatSpace d v) : ∃ z, ∀ ℓ : V →ₗ[ℂ] ℂ, ℓ z = ∫ u, f.1 u * ℓ (π (x u) y) ∂integralVectorHaar d v := by
  simpa using ex_int' (φ := fun u => f.1 u • π (x u) y) ((f.2.1.prodMk (H.lc y)).comp fun p => p.1 • p.2)
    (f.2.2.mono fun u hu c => hu (by simp [c])) (integralVectorHaar d v)
def IsSmoothAdditiveFamily.p0 (y : V) (f : SchwartzBruhatSpace d v) : V := (H.ex y f).choose
theorem IsSmoothAdditiveFamily.p0_app (y f) (ℓ : V →ₗ[ℂ] ℂ) : ℓ (H.p0 y f) = ∫ u, f.1 u * ℓ (π (x u) y) ∂integralVectorHaar d v :=
  (H.ex y f).choose_spec ℓ
def IsSmoothAdditiveFamily.pf : V →ₗ[ℂ] SchwartzBruhatSpace d v →ₗ[ℂ] V := LinearMap.mk₂ ℂ H.p0
  (fun y y' f => dual_ext fun ℓ => by
    simp only [map_add, H.p0_app, mul_add]; exact integral_add (H.int _ _ _) (H.int _ _ _))
  (fun r y f => dual_ext fun ℓ => by
    simp only [map_smul, H.p0_app, smul_eq_mul, ← integral_const_mul, mul_left_comm])
  (fun y f f' => dual_ext fun ℓ => by
    simp only [map_add, H.p0_app, Submodule.coe_add, Pi.add_apply, add_mul]
    exact integral_add (H.int _ _ _) (H.int _ _ _))
  (fun r y f => dual_ext fun ℓ => by
    simp only [map_smul, H.p0_app, smul_eq_mul, ← integral_const_mul, Submodule.coe_smul,
      Pi.smul_apply, mul_assoc])
theorem IsSmoothAdditiveFamily.apply_integratedAction_eq_integral (y f) (ℓ : V →ₗ[ℂ] ℂ) : ℓ (H.pf y f) = ∫ u, f.1 u * ℓ (π (x u) y) ∂integralVectorHaar d v :=
  (H.ex y f).choose_spec ℓ
omit H in
def FourierOperatorInverse (h : Cond ψ c) : SchwartzBruhatEnd d v := (h.W_unit.unit⁻¹).val
omit H in
theorem fourierOperator_fourierOperatorInverse (h : Cond ψ c) (φ : SchwartzBruhatSpace d v) : h.W (FourierOperatorInverse h φ) = φ := LinearMap.congr_fun h.W_unit.mul_val_inv φ
omit H in
theorem fourierOperatorInverse_eq (h : Cond ψ c) {φ f : SchwartzBruhatSpace d v} (e : h.W f = φ) : FourierOperatorInverse h φ = f :=
  e ▸ LinearMap.congr_fun h.W_unit.val_inv_mul f
variable (h : Cond ψ c)
def IsSmoothAdditiveFamily.act : V →ₗ[ℂ] SchwartzBruhatSpace d v →ₗ[ℂ] V := H.pf.compl₂ (FourierOperatorInverse h)
theorem IsSmoothAdditiveFamily.act_app (y φ) (ℓ : V →ₗ[ℂ] ℂ) : ℓ (H.act h y φ) = ∫ u, (FourierOperatorInverse h φ).1 u * ℓ (π (x u) y) ∂integralVectorHaar d v :=
  H.apply_integratedAction_eq_integral _ _ ℓ
theorem IsSmoothAdditiveFamily.apply_act_eq_of_eigen (y φ) (ℓ : V →ₗ[ℂ] ℂ) (ξ) (e : ∀ u, (FourierOperatorInverse h φ).1 u ≠ 0 → ℓ (π (x u) y) = ψ (u ⬝ᵥ ξ) * ℓ y) :
    ℓ (H.act h y φ) = φ.1 ξ * ℓ y := by
  conv_rhs => rw [← fourierOperator_fourierOperatorInverse h φ, h.W_apply, ← integral_mul_const]
  rw [H.act_app]; congr 1; funext u
  by_cases c : (FourierOperatorInverse h φ).1 u = 0
  · simp [c]
  · rw [e u c, mul_assoc]
theorem IsSmoothAdditiveFamily.act_ext (L L' : V →ₗ[ℂ] E) {y y'} (e : ∀ u, L (π (x u) y) = L' (π (x u) y')) (φ) :
    L (H.act h y φ) = L' (H.act h y' φ) := dual_ext fun ℓ => by
  rw [show ℓ (L _) = _ from H.act_app h y φ (ℓ ∘ₗ L), show ℓ (L' _) = _ from H.act_app h y' φ (ℓ ∘ₗ L')]
  simp [e]
theorem IsSmoothAdditiveFamily.act_conj {g : GG n w} {a : GG d v} (e : ∀ u, g * x u = x (a.val *ᵥ u) * g) (y φ) :
    π g (H.act h y φ) = H.act h (π g y) (opM a φ) := dual_ext fun ℓ => by
  have n : ((‖a.val.det‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 a.det_ne_zero).ne'
  have dt : ‖(invTranspose a).val.det‖⁻¹ = ‖a.val.det‖ := by
    show ‖((a⁻¹).valᵀ).det‖⁻¹ = _
    rw [det_transpose]; simp
  have : FourierOperatorInverse h (opM a φ) = ((‖a.val.det‖ : ℝ) : ℂ)⁻¹ • opM (invTranspose a) (FourierOperatorInverse h φ) := fourierOperatorInverse_eq h (by
    rw [map_smul, ← Module.End.mul_apply, h.weylOperator_mul_leviOperator, dt, LinearMap.smul_apply, inv_smul_smul₀ n, Module.End.mul_apply,
      fourierOperator_fourierOperatorInverse]; rfl)
  have i := vec_integral_vecMul (integralVectorHaar d v) (invTranspose a) fun w => (FourierOperatorInverse h φ).1 w * ℓ (π (x (a.val *ᵥ w)) (π g y))
  have e2 : ∀ u, a.val *ᵥ (u ᵥ* (invTranspose a).val) = u := fun u => by
    show a.val *ᵥ (u ᵥ* (a⁻¹).valᵀ) = u
    rw [vecMul_transpose, mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mulVec]
  simp only [e2, dt] at i
  rw [show ℓ (π g _) = _ from H.act_app h y φ (ℓ ∘ₗ π g), H.act_app, this]
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul, leviOperator_apply]
  rw [i, inv_mul_cancel_left₀ n]
  simp only [LinearMap.comp_apply, ← Module.End.mul_apply, ← map_mul, e]
theorem IsSmoothAdditiveFamily.act_tr (u0 y φ) : H.act h (π (x u0) y) φ = H.act h y (h.mul (· ⬝ᵥ u0) (by fun_prop) φ) :=
  dual_ext fun ℓ => by
  have : FourierOperatorInverse h (h.mul (· ⬝ᵥ u0) (by fun_prop) φ) = cmp (Homeomorph.subRight u0) (FourierOperatorInverse h φ) := fourierOperatorInverse_eq h
    (Subtype.ext (funext fun ξ => by
      conv_rhs => rw [← fourierOperator_fourierOperatorInverse h φ]
      rw [h.W_apply, ← integral_add_right_eq_self _ u0]
      show ∫ u, (FourierOperatorInverse h φ).1 (u + u0 - u0) * _ ∂_ = (ψ (ξ ⬝ᵥ u0) : ℂ) * (h.W _).1 ξ
      rw [h.W_apply, ← integral_const_mul]
      simp only [add_sub_cancel_right, add_dotProduct, AddChar.map_add_eq_mul, Circle.coe_mul, dotProduct_comm u0]
      congr 1; funext u; ring))
  rw [H.act_app, H.act_app, this]
  conv_rhs => rw [← integral_add_right_eq_self _ u0]
  congr 1; funext u
  show _ = (FourierOperatorInverse h φ).1 (u + u0 - u0) * _
  rw [add_sub_cancel_right, H.a, map_mul]; rfl
theorem IsSmoothAdditiveFamily.act_comm (u0 y φ) : π (x u0) (H.act h y φ) = H.act h (π (x u0) y) φ := by
  simpa using H.act_conj h (g := x u0) (a := 1) (fun u => by simp [← H.a, add_comm]) y φ
theorem IsSmoothAdditiveFamily.act_ind (y) : ∀ᶠ N : ℕ in atTop, H.act h y (ind d v N) = y := by
  obtain ⟨ε, hε, e⟩ := Metric.eventually_nhds_iff.1 ((H.lc y).eventually_eq 0)
  obtain ⟨k, hk⟩ := exists_residueCard_zpow_le (v := v) (half_pos hε)
  filter_upwards [eventually_ge_atTop (c - k).toNat] with N hN
  refine dual_ext fun ℓ => (H.apply_act_eq_of_eigen h y _ ℓ 0 fun u hu => ?_).trans (by
    rw [show (ind d v N).1 0 = 1 from if_pos (norm_zero.le.trans (residueCard_zpow_pos _).le), one_mul])
  rw [fourierOperatorInverse_eq h (f := ((qv v ^ (d * (c - N)) : ℝ) : ℂ)⁻¹ • ind d v (c - N)) (by
    rw [map_smul, h.W_ind, inv_smul_smul₀ (qC _), sub_sub_cancel])] at hu
  have : ‖u‖ ≤ qv v ^ (c - N) := by by_contra c; exact hu (by simp [ind, c])
  rw [e (by rw [dist_zero_right]; exact (this.trans ((residueCard_zpow_mono (by omega)).trans hk)).trans_lt (half_lt_self hε)), H.x0]
  simp
theorem IsSmoothAdditiveFamily.kill (L : V →ₗ[ℂ] E) (e : ∀ y φ, φ.1 0 = 0 → L (H.act h y φ) = 0) (u y) : L (π (x u) y) = L y := by
  obtain ⟨N, a, b⟩ := ((H.act_ind h y).and (H.act_ind h (π (x u) y))).exists
  rw [← b, H.act_tr, ← sub_eq_zero]
  conv_lhs => rw [← a]
  rw [a, ← map_sub]
  nth_rewrite 2 [← a]
  rw [← map_sub]
  exact e _ _ (by simp [Cond.mul])

end ArtinGaloisProofs.a5_l5
