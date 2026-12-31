import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Conjugates.Galois
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Conjugates.Cotangent

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Conjugates
open Matrix MvPowerSeries ProP.Family
open ProP.Count (Mat)
open ProP.Comparison (hasTaylor_const hasTaylor_apply)
open ProP.Comparison.Model (vanishing mem_vanishing mem_vanishing_zero mem_vanishing_one mul_mem_vanishing
  eq_of_sub_mem_vanishing exists_eq_add_single map_pderiv)

variable {ι : ℂ ≃+* ℂ_[2]} {g n : ℕ} {Ω Ω' : Mat g ℂ} {σ : ℂ ≃+* ℂ} {f f' h h' : (Fin (g + g) → ℂ) → ℂ}
  {per per' : Mat (g + g) ℂ}

theorem mem_vanishing_succ {F : MvPowerSeries (Fin g) ℂ} (value : constantCoeff F = 0)
    (deriv : ∀ k, pderiv k F ∈ vanishing _ _ n) : F ∈ vanishing _ _ (n + 1) := mem_vanishing.2 fun d hd => by
  obtain rfl | ne := eq_or_ne d 0
  · exact value
  obtain ⟨e, k, rfl⟩ := exists_eq_add_single ne
  simpa [coeff_pderiv, Nat.cast_add_one_ne_zero] using mem_vanishing.1 (deriv k) e (by simpa using hd)

theorem frameGerm_const (c : ℂ) : frameGerm per (fun _ => c) = C c := (hasTaylor_const c).tc_eq

theorem frameGerm_add (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0) :
    frameGerm per (f + h) = frameGerm per f + frameGerm per h :=
  ((hasTaylor_frameGerm per hf).add (hasTaylor_frameGerm per hh)).tc_eq

theorem frameGerm_mul (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0) :
    frameGerm per (f * h) = frameGerm per f * frameGerm per h :=
  ((hasTaylor_frameGerm per hf).mul (hasTaylor_frameGerm per hh)).tc_eq

theorem frameGerm_smul (hf : AnalyticAt ℂ f 0) (c : ℂ) : frameGerm per (c • f) = C c * frameGerm per f :=
  ((hasTaylor_frameGerm per hf).const_mul c).tc_eq

theorem coeff_frameGerm_comp_smul (hf : AnalyticAt ℂ f 0) (c : ℂ) (d) :
    coeff d (frameGerm per fun x => f (c • x)) = c ^ d.degree * coeff d (frameGerm per f) := by
  have e (z : Fin g → ℂ) : Fin.append (c • z) (0 : Fin g → ℂ) = c • Fin.append z 0 :=
    funext (Fin.addCases (by simp) (by simp [-Fin.natAdd_eq_addNat]))
  have := ((hasTaylor_frameGerm per hf).comp (φ := (c • ·)) (Ψ := (fun _ : Fin g => c) • X)
    (fun i => by simpa [smul_eq_C_mul] using (hasTaylor_apply i).const_mul c) (smul_zero _)).tc_eq
  simp only [e, mulVec_smul] at this
  rw [frameGerm, this, ← rescale_eq_subst, coeff_rescale, Finsupp.prod, Finset.prod_pow_eq_pow_sum]
  rfl

variable (σ per per' f f') in
def defect : MvPowerSeries (Fin g) ℂ := map (σ : ℂ →+* ℂ) (frameGerm per f) - frameGerm per' f'

namespace Conjugation
variable {K : Conjugation σ Ω Ω'}

theorem Takes.constantCoeff_defect (a : K.Takes f f') : constantCoeff (defect σ f f' per per') = 0 := by
  simp [defect, constantCoeff_frameGerm, a.origin]

theorem Takes.defect_add (a : K.Takes f f') (b : K.Takes h h') :
    defect σ (f + h) (f' + h') per per' = defect σ f f' per per' + defect σ h h' per per' := by
  simp only [defect, frameGerm_add (a.1 0) (b.1 0), frameGerm_add (a.2 0) (b.2 0), map_add]
  ring

theorem Takes.defect_mul (a : K.Takes f f') (b : K.Takes h h') : defect σ (f * h) (f' * h') per per' =
    defect σ f f' per per' * map (σ : ℂ →+* ℂ) (frameGerm per h) + defect σ h h' per per' * frameGerm per' f' := by
  simp only [defect, frameGerm_mul (a.1 0) (b.1 0), frameGerm_mul (a.2 0) (b.2 0), map_mul]
  ring

variable (K n per per') in
def agreeing : Subalgebra ℂ ((Fin (g + g) → ℂ) → ℂ) where
  carrier := {f | ∃ f', K.Takes f f' ∧ defect σ f f' per per' ∈ vanishing _ _ n}
  add_mem' := fun ⟨_, a, p⟩ ⟨_, b, q⟩ => ⟨_, a.add b, by rw [a.defect_add b]; exact add_mem p q⟩
  mul_mem' := fun ⟨_, a, p⟩ ⟨_, b, q⟩ => ⟨_, a.mul b, by
    rw [a.defect_mul b]
    exact add_mem (Ideal.mul_mem_right _ _ p) (Ideal.mul_mem_right _ _ q)⟩
  algebraMap_mem' c := ⟨_, K.takes_const c, by
    change defect σ (fun _ => c) _ _ _ ∈ _
    simp [defect, frameGerm_const]⟩

theorem ofDegree_le_agreeing_zero (H : HasCoordinates ι Ω) : ofDegree Ω 1 ≤ (K.agreeing 0 per per').toSubmodule :=
  ofDegree_le H fun s _ => ⟨_, K.takes_form s, mem_vanishing_zero⟩

theorem Takes.fderiv_eq_zero (a : K.Takes f f') (hf : f ∈ stationary (K.agreeing n per per')) : fderiv ℂ f' 0 = 0 := by
  suffices ∃ h', K.Takes f h' ∧ HasFDerivAt (𝕜 := ℂ) h' 0 0 from this.elim fun _ b => b.1.unique a ▸ b.2.fderiv
  clear a
  induction hf using Submodule.span_induction with
  | mem p hp =>
    obtain rfl | ⟨f, ⟨f', a, -⟩, h, ⟨h', b, -⟩, f0, h0, rfl⟩ := hp
    · exact ⟨_, K.takes_const 1, hasFDerivAt_const ..⟩
    · exact ⟨_, a.mul b, by simpa [← a.origin, ← b.origin, f0, h0] using
        (a.2 0).differentiableAt.hasFDerivAt.mul (b.2 0).differentiableAt.hasFDerivAt⟩
  | zero => exact ⟨_, K.takes_const 0, hasFDerivAt_const ..⟩
  | add _ _ _ _ a b => exact a.elim fun _ a => b.elim fun _ b => ⟨_, a.1.add b.1, by simpa using a.2.add b.2⟩
  | smul c _ _ a => exact a.elim fun _ a => ⟨_, a.1.smul c, by simpa using a.2.const_smul (σ c)⟩

theorem stationary_le : stationary (K.agreeing n per per') ≤ (K.agreeing (n + 1) per per').toSubmodule := by
  refine Submodule.span_le.2 ?_
  rintro _ (rfl | ⟨f, ⟨f', a, p⟩, h, ⟨h', b, q⟩, f0, h0, rfl⟩)
  · exact Subalgebra.one_mem _
  refine ⟨_, a.mul b, ?_⟩
  rw [a.defect_mul b]
  refine add_mem (mul_mem_vanishing p ?_) (mul_mem_vanishing q ?_) <;>
    simp [mem_vanishing_one, constantCoeff_frameGerm, ← a.origin, f0, h0]

theorem double_mem_agreeing (hf : f ∈ K.agreeing n per per') : (fun x => f ((2 : ℂ) • x)) ∈ K.agreeing n per per' ∧
    (fun x => f ((2 : ℂ) • x)) + (-2 ^ n : ℂ) • f ∈ K.agreeing (n + 1) per per' := by
  obtain ⟨f', a, p⟩ := hf
  have b := a.comp_smul 2
  rw [Int.cast_ofNat] at b
  have e (d) : coeff d (defect σ (fun x => f ((2 : ℂ) • x)) (fun x => f' ((2 : ℂ) • x)) per per') =
      2 ^ d.degree * coeff d (defect σ f f' per per') := by
    simp [defect, coeff_frameGerm_comp_smul (a.1 0), coeff_frameGerm_comp_smul (a.2 0), map_ofNat, mul_sub]
  have e' (c : ℂ) : defect σ (c • f) (σ c • f') per per' = C (σ c) * defect σ f f' per per' := by
    simp [defect, frameGerm_smul (a.1 0), frameGerm_smul (a.2 0), mul_sub]
  rw [mem_vanishing] at p
  refine ⟨⟨_, b, mem_vanishing.2 fun d hd => by rw [e, p d hd, mul_zero]⟩, _, b.add (a.smul _),
    mem_vanishing.2 fun d hd => ?_⟩
  rw [b.defect_add (a.smul _), map_add, e, e', coeff_C_mul]
  obtain lt | rfl := Nat.lt_succ_iff_lt_or_eq.1 hd
  exacts [by simp [p d lt], by simp [map_ofNat]]

variable (H : HasCoordinates ι Ω) {M : Model ι Ω} {M' : Model ι Ω'} (hr : ∀ j, K.form (M.r j) = M'.r j)
include H hr

theorem form_mem_agreeing_succ (ih : ofDegree Ω 1 ≤ (K.agreeing n M.per M'.per).toSubmodule) (j) :
    M.form j ∈ K.agreeing (n + 1) M.per M'.per := by
  by_cases resonant : n = if j = none then 2 else 1
  · have a := hr j ▸ K.takes_form (M.r j)
    have first (k) : constantCoeff (pderiv k (defect σ (M.form j) (M'.form j) M.per M'.per)) = 0 := by
      simp [defect, Model.form, ← map_pderiv, M.frame.deriv, M'.frame.deriv]
    refine ⟨_, a, mem_vanishing_succ a.constantCoeff_defect fun k => ?_⟩
    subst resonant
    cases j
    · exact mem_vanishing_succ (first k) fun k' => by
        simp [mem_vanishing_one, defect, Model.form, ← map_pderiv, M.frame.hessian, M'.frame.hessian]
    · exact mem_vanishing_one.2 (first k)
  obtain ⟨mem, double⟩ := double_mem_agreeing (ih (M.form_mem j))
  have eigen := stationary_le (double_sub_mem H ih (fun _ ⟨_, a, _⟩ => (a.1 0).differentiableAt) M j mem)
  generalize (if j = none then 2 else 1) = m at resonant eigen
  have ne : (2 ^ n - 2 ^ m : ℂ) ≠ 0 := sub_ne_zero.2 (mod_cast (Nat.pow_right_injective le_rfl).ne resonant)
  refine ((K.agreeing (n + 1) M.per M'.per).toSubmodule.smul_mem_iff ne).1 ?_
  convert Submodule.sub_mem _ eigen double using 1
  module

theorem ofDegree_le_agreeing (n) : ofDegree Ω 1 ≤ (K.agreeing n M.per M'.per).toSubmodule := by
  induction n with
  | zero => exact ofDegree_le_agreeing_zero H
  | succ n ih =>
    refine ofDegree_le H fun s int => ?_
    obtain ⟨c, -, hc⟩ := exists_sub_sum_mem H ih M (s := s - thetaForm Ω s 0 • M.r none)
      (by simpa using int.sub ((M.parameters.integral none).smul int.origin)) (by simp [M.parameters.value])
    have mem (c : ℂ) (j) := Subalgebra.smul_mem _ (form_mem_agreeing_succ H hr ih j) c
    simpa [Model.form] using add_mem (Subalgebra.add_mem _ (stationary_le hc)
      (sum_mem (t := .univ) fun a _ => mem (c a) (some a))) (mem (thetaForm Ω s 0) none)

theorem map_frameGerm (s) :
    map (σ : ℂ →+* ℂ) (frameGerm M.per (thetaForm Ω s)) = frameGerm M'.per (thetaForm Ω' (K.form s)) :=
  eq_of_sub_mem_vanishing fun n => by
    obtain ⟨_, a, p⟩ := ofDegree_le_agreeing H hr n (thetaForm_mem K.source s)
    rwa [a.unique (K.takes_form s)] at p

end Conjugation
end MainClauses.AnabelianReciprocity.ProP.Two.Model.Conjugates
