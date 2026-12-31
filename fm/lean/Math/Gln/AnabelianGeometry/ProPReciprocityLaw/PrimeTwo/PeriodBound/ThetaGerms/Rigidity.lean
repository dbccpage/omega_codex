import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ThetaGerms.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.SiegelChart.Existence
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Homomorphisms
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Isogenies.IsogenyGerm

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Germs

open Filter Topology Matrix MumfordTateTateForms.LG ProP.Family
open ProP.Count (Mat)
open Two.Comparison (riemannForm_eq periods_mulVec)
open Complex (I)

variable {g : ℕ} {Ω : Mat g ℂ}

theorem hasDerivAt_line {f : (Fin g → ℂ) → ℂ} (h : AnalyticAt ℂ f 0) (x) :
    HasDerivAt (fun t : ℂ => f (t • x)) (fderiv ℂ f 0 x) 0 := by
  simpa [HasLineDerivAt] using h.differentiableAt.hasFDerivAt.hasLineDerivAt x

theorem thetaGerm_immerses (hg : 0 < g) (h : IsPeriodMatrix Ω) (x) : (∃ β, thetaGerm Ω 1 0 β x ≠ 0) ∧
    ((∀ β, fderiv ℂ (thetaGerm Ω 1 0 β) 0 x = 0) → periods Ω *ᵥ x = 0) := by
  obtain ⟨K₀, n, Φ, Z, hS, -, hF, w, hw, rfl⟩ := exists_chart (l := 3) (by decide) hg h
  obtain ⟨β, ν, -, germ⟩ := germsInChart _ _ _ Φ Z 0 3 hS hF
  obtain ⟨Θ, -, -, -, -, hθ⟩ := hF.klein w hw
  have eq (i u) : ν w * thetaGerm (Z w) 1 0 (β i) u =
      Complex.exp (-((Φ.η w *ᵥ u) ⬝ᵥ (Φ.P w *ᵥ u)) / 2) * Θ.θ i (Φ.P w *ᵥ u) := by
    rw [(germ w hw).2, show MumfordTateTateForms.rq 1 (8 • 0) = (0 : Fin (g + g) → ℂ) by ext; simp [MumfordTateTateForms.rq]]
    simp [Raw.Ψ, hθ]
  obtain ⟨i, hi⟩ := Θ.nz (Φ.P w *ᵥ x)
  refine ⟨⟨β i, right_ne_zero_of_mul ((eq i x).trans_ne (mul_ne_zero (Complex.exp_ne_zero _) hi))⟩,
    fun zero => ?_⟩
  obtain ⟨A, hA, hP⟩ := LevelRing.W.P_eq hF hS hw
  refine eq_zero_of_mulVec_eq_zero hA ?_
  rw [mulVec_mulVec, ← normalizedPeriods_eq_periods, ← hP]
  refine Θ.imm 0 _ 0 fun i => ?_
  have left := (hasDerivAt_line (analyticAt_germ h 1 0 (β i) 0) x).const_mul (ν w)
  simp only [eq, zero, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at left
  have right := (((hasDerivAt_id' 0).fun_mul ((hasDerivAt_id' 0).mul_const
    ((Φ.η w *ᵥ x) ⬝ᵥ (Φ.P w *ᵥ x)))).fun_neg.div_const 2).cexp.fun_mul
    (hasDerivAt_line (Θ.an i 0 trivial) (Φ.P w *ᵥ x))
  simpa using right.unique left

theorem isotropic (h : Ω.IsSymm) {x y} (hx : periods Ω *ᵥ x = 0) (hy : periods Ω *ᵥ y = 0) :
    x ⬝ᵥ riemannForm ℂ g *ᵥ y = 0 := by
  rw [periods_mulVec, add_eq_zero_iff_neg_eq] at hx hy
  rw [riemannForm_eq, ← hx, ← hy, dotProduct_neg, dotProduct_neg, dotProduct_mulVec, ← mulVec_transpose, h,
    dotProduct_comm, sub_self]

theorem isUnit_riemannForm : IsUnit (riemannForm ℂ g) :=
  .of_mul_eq_one (-riemannForm ℂ g) (by simp [Motives.Subvarieties.riemannForm_mul_self])

theorem eq_of_thetaJet_eq (h : IsPeriodMatrix Ω) {T T' : Mat (g + g) ℂ} (hT : IsUnit T)
    (form : Tᵀ * riemannForm ℂ g * T = T'ᵀ * riemannForm ℂ g * T')
    (jets : ∀ β, thetaJet Ω T 1 0 β = thetaJet Ω T' 1 0 β) : T = T' := by
  obtain rfl | hg := g.eq_zero_or_pos
  · exact Matrix.ext fun i => i.elim0
  have an (T : Mat (g + g) ℂ) (β) : AnalyticOnNhd ℂ (fun u => thetaGerm Ω 1 0 β (T *ᵥ u)) .univ :=
    fun u _ => (analyticAt_germ h ..).comp (analyticAt_mulVec T u)
  have germs (β) : ∀ u, thetaGerm Ω 1 0 β (T *ᵥ u) = thetaGerm Ω 1 0 β (T' *ᵥ u) :=
    congrFun ((an T β).eq_of_eventuallyEq (an T' β)
      ((hasTaylor_thetaJet h T 1 0 β).eventuallyEq (jets β ▸ hasTaylor_thetaJet h T' 1 0 β)))
  have hodge (u) : periods Ω *ᵥ (T' *ᵥ u - T *ᵥ u) = 0 := (thetaGerm_immerses hg h _).2 fun β => by
    have line := hasDerivAt_line (analyticAt_germ h 1 0 β 0)
    rw [map_sub, sub_eq_zero]
    exact (line _).unique (by simpa only [← mulVec_smul, germs] using line (T *ᵥ u))
  have one (u) : Complex.exp (Real.pi * I * ((T' *ᵥ u - T *ᵥ u) ⬝ᵥ riemannForm ℂ g *ᵥ T *ᵥ u)) = 1 := by
    obtain ⟨β, hβ⟩ := (thetaGerm_immerses hg h (T *ᵥ u)).1
    rw [← mul_eq_right₀ hβ, ← Two.Comparison.thetaGerm_add h.1 (hodge u), add_sub_cancel, germs]
  have quadratic (u) : (T' *ᵥ u - T *ᵥ u) ⬝ᵥ riemannForm ℂ g *ᵥ T *ᵥ u = 0 := by
    by_contra ne
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_eq_mul_self ((T' *ᵥ u - T *ᵥ u) ⬝ᵥ riemannForm ℂ g *ᵥ T *ᵥ u)⁻¹
    have := one (t • u)
    simp only [mulVec_smul, ← smul_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc t, ← ht,
      inv_mul_cancel₀ ne] at this
    norm_num at this
  refine transpose_injective ((isUnit_riemannForm.mul hT).mul_left_injective
    (ext_iff_mulVec.2 fun v => dotProduct_eq _ _ fun u => ?_))
  have same := form_mulVec T (riemannForm ℂ g) u v
  rw [form, ← form_mulVec] at same
  have iso := isotropic h.1 (hodge u) (hodge v)
  have hu := quadratic u
  have hv := quadratic v
  have huv := quadratic (u + v)
  simp only [← mulVec_mulVec, dotProduct_comm _ u, dotProduct_mulVec u, vecMul_transpose]
  simp only [riemannForm_eq] at same iso hu hv huv ⊢
  simp only [mulVec_add, map_add, map_sub, add_dotProduct, dotProduct_add, sub_dotProduct,
    dotProduct_sub] at iso hu hv huv
  linear_combination (same + iso - huv + hu + hv) / 2

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Germs
