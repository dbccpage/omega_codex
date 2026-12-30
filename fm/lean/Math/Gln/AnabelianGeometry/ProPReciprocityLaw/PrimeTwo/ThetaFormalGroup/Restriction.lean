import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.StoneVonNeumann

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model
open Matrix ProP.Family Reduction.Fock Tropical Sections
open ProP.Count (Mat)

variable {ι : ℂ ≃+* ℂ_[2]} {g k : ℕ} {Ω : Mat g ℂ} {f u : (Fin (g + g) → ℂ) → ℂ} {B : Mat (g + g) ℤ}

theorem eq_zero_of_torsion (hΩ : IsPeriodMatrix Ω) (hf : f ∈ thetaFunctions Ω B) (h : ∀ x, f (toComplex x) = 0) :
    f = 0 := funext fun x => by
  obtain ⟨y, v, hv, rfl⟩ := exists_eq_real_add hΩ x
  have : Continuous f := continuous_iff_continuousAt.2 fun x => (hf.1 x).continuousAt
  rw [hf.2.1 v hv]
  exact mul_eq_zero_of_right _ ((DenseRange.piMap fun _ => Rat.denseRange_cast).induction_on
    (p := fun y : _ → ℝ => f (fun i => y i) = 0) y (isClosed_eq (by fun_prop) continuous_const) h)

namespace Sections

def restrictToRealPoints : ((Fin (g + g) → ℂ) → ℂ) →ₐ[ℂ] RealCharacteristicFunction g := AlgHom.pi fun x => Pi.evalAlgHom ℂ _ fun i => (x i : ℂ)

theorem restrictToRealPoints_apply (x) : restrictToRealPoints f x = f fun i => x i := rfl

def restrict : ((Fin (g + g) → ℂ) → ℂ) →ₐ[ℂ] RealCharacteristicFunction g := (dilate 4).comp restrictToRealPoints

theorem restrict_toReal (x) : restrict f (toReal x) = f (toComplex ((4 : ℚ) • x)) :=
  dilate_toReal (f := restrictToRealPoints f) 4 x

theorem restrict_quarter (x) : restrict f (toReal ((4⁻¹ : ℚ) • x)) = f (toComplex x) := by
  rw [restrict_toReal, smul_inv_smul₀ four_ne_zero]

theorem restrict_origin : restrict f (toReal 0) = f 0 := by rw [restrict_toReal, smul_zero, map_zero]

theorem restrict_mem_integralFunctions : restrict f ∈ integralFunctions ι g ↔ SupLE ι 1 f :=
  ⟨fun h x => restrict_quarter (f := f) x ▸ h _, fun h x => restrict_toReal (f := f) x ▸ h _⟩

theorem eq_of_restrict_eq (hΩ : IsPeriodMatrix Ω) (hf : f ∈ thetaFunctions Ω B) (hu : u ∈ thetaFunctions Ω B)
    (h : restrict f = restrict u) : f = u :=
  sub_eq_zero.1 (eq_zero_of_torsion hΩ (sub_mem hf hu) fun x => by
    rw [← restrict_quarter (f := f - u), map_sub, h, sub_self, Pi.zero_apply])

theorem cocycle_nsmul (a x) : cocycle (k • riemannForm ℤ g) a x =
    Complex.exp (k * (Real.pi * Complex.I * (a ⬝ᵥ riemannForm ℂ g *ᵥ x))) := by
  rw [Complex.exp_nat_mul, ← cocycle_riemannForm]
  induction k with
  | zero => simp [cocycle]
  | succ k ih => rw [succ_nsmul, cocycle_add, ih, pow_succ]

theorem weyl_restrictToRealPoints (a x) : weyl (k • riemannForm ℚ g) a (restrictToRealPoints f) x =
    cocycle (k • riemannForm ℤ g) (fun i => a i) (fun i => x i) * f ((fun i => (x i : ℂ)) + fun i => (a i : ℂ)) := by
  rw [weyl_apply, cocycle_nsmul, phase, Matrix.map_smul _ k (map_nsmul _ k), Reduction.Rosati.map_riemannForm,
    smul_mulVec, dotProduct_smul]
  exact congrArg₂ (Complex.exp · * f ·) (by simp [Reduction.dotProduct_riemannForm_mulVec]; ring) (by ext; simp)

theorem restrictToRealPoints_mem_sections_cauchyRiemann (hf : f ∈ ofDegree Ω k) : restrictToRealPoints f ∈ sections Ω (k • riemannForm ℚ g) := by
  have df : Differentiable ℂ f := fun x => (hf.1 x).differentiableAt
  refine ⟨df.continuous.comp (by fun_prop), fun L ⟨hL, v, hv⟩ a => ?_⟩
  let l (t i) : ℂ := L t i
  let b (i) : ℂ := a i
  let c (t) := k * (Real.pi * Complex.I * ((l t - t • l 1 + b + b) ⬝ᵥ riemannForm ℂ g *ᵥ l 1 -
    b ⬝ᵥ riemannForm ℂ g *ᵥ l 1))
  have key (t) : weyl (k • riemannForm ℚ g) a (restrictToRealPoints f) (L t) = Complex.exp (t * c t) * f (t • l 1 + b) := by
    rw [weyl_restrictToRealPoints]
    change cocycle _ b (l t) * f (l t + b) = _
    rw [show l t + b = t • l 1 + b + (l t - t • l 1) by abel,
      hf.2.1 _ (by simp [l, mulVec_sub, mulVec_smul, hv]), ← mul_assoc, cocycle_nsmul, cocycle_nsmul,
      ← Complex.exp_add]
    simp only [c, mulVec_add, mulVec_smul, dotProduct_add, dotProduct_smul, sub_dotProduct, add_dotProduct,
      smul_dotProduct, riemannForm_swap b (l _), smul_eq_mul]
    ring_nf
  have hc : Continuous c := by fun_prop
  have hd : DifferentiableAt ℂ (fun t => t * c t) 0 :=
    (hasDerivAt_iff_tendsto_slope.2 <| hc.continuousWithinAt.tendsto.congr' <|
      eventually_nhdsWithin_of_forall fun t (ht : t ≠ 0) => by simp [slope, ht]).differentiableAt
  simp only [key]
  exact hd.cexp.mul ((df _).comp 0 (by fun_prop))

theorem isTheta_restrict (hf : f ∈ ofDegree Ω k) : IsTheta Ω (k * 16) 0 (restrict f) := by
  have form : (k * 16) • riemannForm ℚ g = (4 : ℚ) ^ 2 • k • riemannForm ℚ g := by module
  refine ⟨form ▸ dilate_mem_sections (restrictToRealPoints_mem_sections_cauchyRiemann hf) 4, fun n => ?_⟩
  rw [form, restrict, AlgHom.comp_apply, weyl_dilate, show k * 16 = 2 ^ 2 * (4 * k) by ring, pow_mul,
    ← semicharacter_nsmul, semicharacter_two_nsmul, zero_dotProduct, Rat.cast_zero, Forms.Siegel.e_zero,
    one_pow, one_mul, one_smul]
  refine congrArg _ (funext fun x => ?_)
  rw [weyl_restrictToRealPoints, restrictToRealPoints_apply, ← hf.2.2 n fun i => x i]
  simp [toReal_apply]

theorem restrictToRealPoints_thetaForm (s : (Fin (g + g) → ZMod 4) → ℂ) :
    ∑ l, s l • weylTheta Ω (characteristic l) = restrictToRealPoints (thetaForm Ω s) := funext fun x => by
  refine (Finset.sum_apply ..).trans (.trans (Finset.sum_congr rfl fun l _ => congrArg (s l * ·) ?_)
    (thetaForm_ofReal s x).symm)
  rw [weylTheta, weyl_apply, phase, Reduction.Rosati.map_riemannForm,
    show toReal (characteristic l) = fun i => ((l i).val / 4 : ℝ) by
      ext; simp [toReal_apply, characteristic, -ZMod.natCast_val]]
  have (z : ℂ) : 2 * Real.pi * Complex.I * (z / 2) = Real.pi * Complex.I * z := by ring
  exact congrArg (Complex.exp · * _) (this _)

theorem exists_restrict_eq (hΩ : IsPeriodMatrix Ω) {F} (hF : IsTheta Ω 16 0 F) :
    ∃ s, restrict (thetaForm Ω s) = F :=
  let ⟨s, hs⟩ := exists_eq_sum (m := 4) hΩ hF
  ⟨s, (congrArg (dilate 4) ((restrictToRealPoints_thetaForm s).symm.trans hs)).trans (dilate_dilate_inv four_ne_zero)⟩

end Sections

theorem formsAreBasis : FormsAreBasis := fun g Ω hΩ => by
  refine ⟨(injective_iff_map_eq_zero _).2 fun s zero => funext fun β => ?_,
    le_antisymm (Set.range_subset_iff.2 (thetaForm_mem hΩ)) fun f hf =>
      (exists_restrict_eq hΩ (isTheta_restrict hf)).imp fun s => eq_of_restrict_eq hΩ (thetaForm_mem hΩ s) hf⟩
  obtain ⟨x, hx⟩ := Reduction.exists_theta_ne_zero hΩ
  have (c : (Fin (g + g) → ZMod 4) → ℂ) (hc : ∑ l, c l • weylTheta Ω (characteristic l) = 0) (l) : c l = 0 := by
    simpa [weylTheta, weyl_apply, hx, phase, Forms.Siegel.e] using
      congrFun (sum_character_smul_shift hc l) (x - toReal (characteristic l))
  exact this s ((restrictToRealPoints_thetaForm s).trans ((congrArg restrictToRealPoints zero).trans (map_zero _))) β

end MainClauses.AnabelianReciprocity.ProP.Two.Model
