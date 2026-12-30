import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Homomorphisms.Quotients
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Homomorphisms.Zarhin

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Homs
open Matrix MvPowerSeries ProP.Family
open ProP.Count (Mat)
open ProP.Comparison (ThetaLaw ThetaSystem hasTaylor_apply)
open Reduction.Fock (riemannForm_swap)

variable {ι : ℂ ≃+* ℂ_[2]} {g g' : ℕ} {Ω : Mat g ℂ} {Ω' : Mat g' ℂ} (M : Model ι Ω) (M' : Model ι Ω')

structure IsAbelianIntegral (f : (Fin (g + g) → ℂ) → ℂ) (ξ : Fin (g + g) → ℂ) (h : MvPowerSeries (Fin g) ℂ_[2]) :
    Prop where
  analyticAt : ∀ x, AnalyticAt ℂ f x
  isHorizontal : IsHorizontal Ω (riemannForm ℤ g) f
  period : ∀ (n : Fin (g + g) → ℤ) x, letI a i : ℂ := 4 * n i
    cocycle (riemannForm ℤ g) a x * f (x + a) = f x + ξ ⬝ᵥ a * M.form none x
  series_eq : h * M.series (M.form none) = M.series f

theorem analyticAt_dotProduct {d : ℕ} (ξ x : Fin d → ℂ) : AnalyticAt ℂ (ξ ⬝ᵥ ·) x :=
  Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (analyticAt_pi_iff.1 analyticAt_id i)

theorem periodMatrix_dotProduct_inv_mulVec (j x) : M.per j ⬝ᵥ M.per⁻¹ *ᵥ x = x j := congrFun (periodMatrix_mulVec_inv_mulVec M x) j

theorem isAbelianIntegral_log (k) :
    IsAbelianIntegral M ((M.per (Fin.castAdd g k) ⬝ᵥ ·) * M.form none) (M.per (Fin.castAdd g k)) (M.law.log k) := by
  obtain ⟨analytic, horizontal, period⟩ := form_mem_riemannForm M none
  refine ⟨fun x => (analyticAt_dotProduct _ x).mul (analytic x), fun v hv x => ?_, fun n x => ?_, ?_⟩
  · have : M.per (Fin.castAdd g k) ⬝ᵥ v = 0 := (periods_mulVec_eq_zero M).1 hv k
    simp [this, horizontal v hv, mul_left_comm]
  · simp only [Pi.mul_apply, dotProduct_add, ← period n x]
    ring
  · rw [M.series_mul (analyticAt_dotProduct _ _) (analytic 0)]
    refine congrArg (· * _) ?_
    simp only [series, frameGerm, periodMatrix_dotProduct_inv_mulVec, Fin.append_left, (hasTaylor_apply k).tc_eq, map_X]
    exact (M.isNormalised.isTangent.expand_X k).symm

theorem hasDerivAt_cocycle (a x v : Fin (g + g) → ℂ) :
    HasDerivAt (fun t : ℂ => cocycle (riemannForm ℤ g) a (x + t • v))
      (cocycle (riemannForm ℤ g) a x * (Real.pi * Complex.I * -(v ⬝ᵥ riemannForm ℂ g *ᵥ a))) 0 := by
  simpa only [cocycle_riemannForm, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul, zero_mul,
    add_zero, riemannForm_swap v a] using (((hasDerivAt_mul_const (x := 0) (a ⬝ᵥ riemannForm ℂ g *ᵥ v)).const_add
      (a ⬝ᵥ riemannForm ℂ g *ᵥ x)).const_mul (Real.pi * Complex.I)).cexp

theorem exists_isAbelianIntegral_zeta (k) : ∃ f, IsAbelianIntegral M f (M.per (Fin.natAdd g k)) (M.law.zeta k) := by
  obtain ⟨analytic, horizontal, period⟩ := form_mem_riemannForm M none
  obtain ⟨v, hv⟩ : ∃ v, v = M.per⁻¹ *ᵥ Fin.append (Pi.single k 1) 0 := ⟨_, rfl⟩
  have legendre (x) : M.per (Fin.natAdd g k) ⬝ᵥ x = 2 * Real.pi * Complex.I * (v ⬝ᵥ riemannForm ℂ g *ᵥ x) := by
    rw [← smul_eq_mul _ (v ⬝ᵥ _), ← dotProduct_smul, ← smul_mulVec, ← M.frame.legendre, ← mulVec_mulVec, ← mulVec_mulVec,
      dotProduct_mulVec, vecMul_transpose, hv, periodMatrix_mulVec_inv_mulVec, Reduction.dotProduct_riemannForm_mulVec]
    simp [Pi.single_apply, mulVec, -Fin.natAdd_eq_addNat]
  have line (x) : HasDerivAt (fun t : ℂ => M.form none (x + t • v)) (fderiv ℂ (M.form none) x v) 0 :=
    (analytic x).differentiableAt.hasFDerivAt.hasLineDerivAt v
  refine ⟨fun x => fderiv ℂ (M.form none) x v + M.per (Fin.natAdd g k) ⬝ᵥ x * 2⁻¹ * M.form none x,
    fun x => ?_, fun a ha x => ?_, fun n x => ?_, ?_⟩
  · exact (((ContinuousLinearMap.apply ℂ ℂ v).analyticAt _).comp (analytic x).fderiv).add
      (((analyticAt_dotProduct _ x).mul analyticAt_const).mul (analytic x))
  · have := line (x + a)
    simp only [add_right_comm x a, horizontal a ha] at this
    simp only [this.unique ((hasDerivAt_cocycle a x v).fun_mul (line x)), horizontal a ha, dotProduct_add, legendre a,
      zero_smul, add_zero]
    ring
  · specialize period n
    generalize (fun i => (4 * n i : ℂ)) = a at period
    have := (hasDerivAt_cocycle a x v).fun_mul (line (x + a))
    simp only [add_right_comm x a, period, zero_smul, add_zero] at this
    simp only [(line x).unique this, ← period x, dotProduct_add, legendre a]
    ring
  have taylor := (hasTaylor_frameGerm M.per (analytic 0)).hasTaylor_pderiv k
  trans M.isNormalised.isTangent.expand (pderiv k (M.system.form none))
  · rw [← M.isNormalised.mul_inv_mul (pderiv k _), map_mul, series, ← system_form]
    rfl
  rw [system_form, ← ProP.Comparison.Model.map_pderiv, ← taylor.tc_eq, series, frameGerm]
  congr 3
  funext z
  have shift (t : ℂ) : Fin.append (z + t • Pi.single k 1) (0 : Fin g → ℂ) =
      Fin.append z 0 + t • Fin.append (Pi.single k 1) 0 :=
    funext (Fin.addCases (by simp) (by simp [-Fin.natAdd_eq_addNat]))
  have := ((analytic _).comp ((analyticAt_mulVec M.per⁻¹ _).comp
    (analyticAt_append_zero z))).differentiableAt.hasFDerivAt.hasLineDerivAt (Pi.single k 1)
  simp only [HasLineDerivAt, Function.comp_def, shift, mulVec_add, mulVec_smul, ← hv] at this
  simp only [periodMatrix_dotProduct_inv_mulVec, Fin.append_right, Pi.zero_apply, zero_mul, add_zero]
  exact this.unique (line _)

theorem exists_isAbelianIntegral_sum {J : Type} [Fintype J] {ξ : J → _} {h : J → _}
    (H : ∀ j, ∃ f, IsAbelianIntegral M f (ξ j) (h j)) (c : J → ℂ) :
    ∃ f, IsAbelianIntegral M f (∑ j, c j • ξ j) (∑ j, ι (c j) • h j) := by
  induction (Finset.univ : Finset J) using Finset.cons_induction with
  | empty => exact ⟨fun _ => 0, fun _ => analyticAt_const, by simp [IsHorizontal], by simp, by simp [series_const]⟩
  | cons j s _ ih =>
    obtain ⟨⟨f, hf⟩, u, hu⟩ := And.intro (H j) ih
    rw [Finset.sum_cons, Finset.sum_cons]
    refine ⟨c j • f + u, fun x => (hf.analyticAt x).const_smul.add (hu.analyticAt x), fun v hv x => ?_, fun n x => ?_, ?_⟩
    · simp [hf.isHorizontal v hv, hu.isHorizontal v hv, mul_add, mul_left_comm]
    · simp only [Pi.add_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct, smul_eq_mul]
      linear_combination c j * hf.period n x + hu.period n x
    · rw [M.series_add (hf.analyticAt 0).const_smul (hu.analyticAt 0), M.series_smul (hf.analyticAt 0), add_mul,
        smul_eq_C_mul, mul_assoc, hf.series_eq, hu.series_eq]

theorem exists_isAbelianIntegral (i) : ∃ f, IsAbelianIntegral M f (Pi.single i 1) (M.integrals i) := by
  have := exists_isAbelianIntegral_sum M (ξ := fun j => M.per j) (h := M.law.quasiLog) (Fin.addCases
    (fun k => ⟨_, by simpa only [ThetaLaw.quasiLog, Fin.append_left] using isAbelianIntegral_log M k⟩)
    fun k => by simpa only [ThetaLaw.quasiLog, Fin.append_right] using exists_isAbelianIntegral_zeta M k) (M.per⁻¹ i)
  rwa [show ∑ j, M.per⁻¹ i j • M.per j = Pi.single i 1 by
    ext; simp [← Matrix.mul_apply, nonsing_inv_mul _ (isUnit_det_periodMatrix₂ M), one_eq_pi_single]] at this

theorem exists_quotient_eq_sub {φ} (hφ : IsHom Ω Ω' φ) (i) :
    ∃ f ∈ thetaFunctions Ω (φᵀ * riemannForm ℤ g' * φ + riemannForm ℤ g),
      M.quotient f ((fun x => M'.form none (φ.map Int.cast *ᵥ x)) * M.form none) =
        subst (M.mapSeries M' φ) (M'.integrals i) - ∑ j, (φ i j : ℂ_[2]) • M.integrals j := by
  obtain ⟨f', hf'⟩ := exists_isAbelianIntegral M' i
  obtain ⟨f, hf⟩ := exists_isAbelianIntegral_sum M (exists_isAbelianIntegral M) (φ.map Int.cast i)
  rw [← pi_eq_sum_univ'] at hf
  have hϑ := form_mem_riemannForm M none
  have hϑ' := form_mem_riemannForm M' none
  have pulled := pullback_mem hϑ' hφ
  have analytic (x) : AnalyticAt ℂ (fun x => f' (φ.map Int.cast *ᵥ x)) x :=
    (hf'.analyticAt _).comp (analyticAt_mulVec _ x)
  have entire (x) := ((analytic x).mul (hϑ.1 x)).sub ((pulled.1 x).mul (hf.analyticAt x))
  refine ⟨_, ⟨entire, fun v hv x => ?_, fun n x => ?_⟩, ?_⟩
  · obtain ⟨A, hA⟩ := hφ
    have hv' : periods Ω' *ᵥ φ.map Int.cast *ᵥ v = 0 := by rw [mulVec_mulVec, hA, ← mulVec_mulVec, hv, mulVec_zero]
    simp only [Pi.sub_apply, Pi.mul_apply, mulVec_add, cocycle_add, cocycle_pullback, hf.isHorizontal v hv,
      hf'.isHorizontal _ hv', hϑ.2.1 v hv, hϑ'.2.1 _ hv']
    ring
  · have period := hf'.period (φ *ᵥ n) (φ.map Int.cast *ᵥ x)
    rw [show (fun i => (4 * (φ *ᵥ n) i : ℂ)) = φ.map Int.cast *ᵥ fun i => (4 * n i : ℂ) by
      ext; simp [mulVec, dotProduct, Finset.mul_sum, mul_left_comm], ← cocycle_pullback, ← mulVec_add,
      single_one_dotProduct, mulVec] at period
    simp only [Pi.sub_apply, Pi.mul_apply, cocycle_add, mul_sub]
    rw [mul_mul_mul_comm, period, hϑ.2.2, mul_mul_mul_comm, pulled.2.2, hf.period]
    ring
  have ne : M'.form none 0 ≠ 0 := by simp [form_origin]
  have natural := (subst_quotient M M' φ (hf'.analyticAt 0) hf'.isHorizontal hϑ' ne).symm
  rw [(quotient_eq_iff M' ne).2 hf'.series_eq, quotient_eq_iff M (by simpa)] at natural
  have sum := M.series_add (entire 0) ((pulled.1 0).mul (hf.analyticAt 0))
  rw [sub_add_cancel, M.series_mul (analytic 0) (hϑ.1 0), M.series_mul (pulled.1 0) (hf.analyticAt 0), ← natural,
    ← hf.series_eq] at sum
  simp only [Matrix.map_apply, map_intCast] at sum
  rw [quotient_eq_iff M (by simp [form_origin]), M.series_mul (pulled.1 0) (hϑ.1 0)]
  linear_combination sum

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Homs
