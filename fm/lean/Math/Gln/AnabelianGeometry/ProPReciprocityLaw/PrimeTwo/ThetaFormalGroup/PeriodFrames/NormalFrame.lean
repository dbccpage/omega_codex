import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.PeriodFrames.Basic
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.PeriodFrames.AlgebraicGenerators

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
open Matrix MvPowerSeries ProP.Family
open ProP.Count (Mat firstKind)
open ProP.Comparison (HasTaylor hasTaylor hasTaylor_apply)

variable {ι : ℂ ≃+* ℂ_[2]} {g : ℕ} {Ω : Mat g ℂ} {per : Mat (g + g) ℂ} {f : (Fin (g + g) → ℂ) → ℂ}

theorem exists_matrix (U V : Matrix (Fin g) (Fin (g + g)) ℂ) :
    ∃ per : Mat (g + g) ℂ, firstKind per = U ∧ ∀ x, per *ᵥ x = Fin.append (U *ᵥ x) (V *ᵥ x) :=
  ⟨of (Fin.append (fun i => U i) fun i => V i), by ext; simp [firstKind], fun x =>
    funext <| Fin.addCases (by simp [mulVec]) (by simp [mulVec, -Fin.natAdd_eq_addNat])⟩

theorem exists_isFrame (hΩ : Ω.IsSymm) {A : Mat g ℂ} (hA : IsUnit A) :
    ∃ per, IsFrame Ω per ∧ firstKind per = A * periods Ω := by
  obtain ⟨per, first, e⟩ := exists_matrix (A * periods Ω)
    (-(2 * Real.pi * Complex.I : ℂ) • (A⁻¹ᵀ * firstKind (1 : Mat (g + g) ℂ)))
  refine ⟨per, ⟨legendre_iff.2 fun x y => ?_, A, hA, first⟩, first⟩
  have dual (a z : Fin g → ℂ) : A⁻¹ᵀ *ᵥ a ⬝ᵥ A *ᵥ z = a ⬝ᵥ z := by
    rw [mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.1 hA),
      one_mulVec]
  have top (x : Fin (g + g) → ℂ) : firstKind 1 *ᵥ x = fun i => x (Fin.castAdd g i) :=
    funext fun i => congrFun (one_mulVec x) _
  rw [e, e, riemannForm_append, riemannForm_eq_periods hΩ, dotProduct_comm]
  simp only [smul_mulVec, ← mulVec_mulVec, smul_dotProduct, dual, top, smul_eq_mul]
  ring

theorem IsFrame.exists_shear (h : IsFrame Ω per) {S : Mat g ℂ} (hS : S.IsSymm) : ∃ per', IsFrame Ω per' ∧
    firstKind per' = firstKind per ∧ ∀ z : Fin g → ℂ, per'⁻¹ *ᵥ Fin.append z 0 = per⁻¹ *ᵥ Fin.append z (S *ᵥ z) := by
  obtain ⟨per', first, e⟩ := exists_matrix (firstKind per) (per.submatrix (Fin.natAdd g) id - S * firstKind per)
  have shear (z w : Fin g → ℂ) : per' *ᵥ per⁻¹ *ᵥ Fin.append z w = Fin.append z (w - S *ᵥ z) := by
    rw [e, sub_mulVec, ← mulVec_mulVec, h.firstKind_mulVec]
    congr 2
    exact funext fun a => (congrFun (h.mulVec_inv_mulVec _) (Fin.natAdd g a)).trans (Fin.append_right ..)
  have h' : IsFrame Ω per' := by
    refine ⟨legendre_iff.2 fun x y => ?_, first ▸ h.filtration⟩
    obtain ⟨z, w, rfl⟩ := h.exists_eq x
    obtain ⟨z', w', rfl⟩ := h.exists_eq y
    rw [shear, shear, riemannForm_append, dotProduct_sub, sub_dotProduct, dotProduct_mulVec z, ← mulVec_transpose, hS]
    linear_combination -2 * h.riemannForm_eq_legendre_relation z w z' w'
  exact ⟨per', h', first, fun z => by rw [← sub_self (S *ᵥ z), ← shear, h'.inv_mulVec_mulVec]⟩

theorem exists_hasTaylor_exp {q : (Fin g → ℂ) → ℂ} {P} (h : HasTaylor q P) :
    ∃ E, HasTaylor (fun z => Complex.exp (q z)) E ∧ ∀ a, pderiv a E = E * pderiv a P :=
  have T := hasTaylor h.1.cexp'
  ⟨_, T, fun a => (T.hasTaylor_pderiv a).unique (T.mul (h.hasTaylor_pderiv a)) <| h.1.eventually_analyticAt.mono fun z hz => by
    simp [MumfordTateTateForms.partialDerivAt, hz.differentiableAt.hasFDerivAt.cexp.fderiv]⟩

theorem IsFrame.exists_hessian_eq_zero (h : IsFrame Ω per) (hf : f ∈ ofDegree Ω 1) (one : f 0 = 1) :
    ∃ per', IsFrame Ω per' ∧ firstKind per' = firstKind per ∧
      ∀ a b, constantCoeff (pderiv a (pderiv b (frameGerm per' f))) = 0 := by
  obtain ⟨S, hS⟩ : ∃ S : Mat g ℂ, ∀ a b, constantCoeff (pderiv a (pderiv b (frameGerm per f))) = S a b :=
    ⟨of fun _ _ => _, fun _ _ => rfl⟩
  have symm : S.IsSymm := .ext fun a b => by
    simp [← hS, ProP.Comparison.Model.constantCoeff_pderiv, coeff_pderiv, Finsupp.single_apply, add_comm, eq_comm]
  obtain ⟨per', h', first, e⟩ := h.exists_shear symm
  obtain ⟨E, hE, deriv⟩ := exists_hasTaylor_exp <| (HasTaylor.sum .univ fun i =>
    (HasTaylor.sum .univ fun j => (hasTaylor_apply j).const_mul (S i j)).mul (hasTaylor_apply i)).const_mul (-2⁻¹)
  have germ := (hasTaylor_frameGerm per' (hf.1 0)).unique (hE.mul (hasTaylor_frameGerm per (hf.1 0))) <|
    .of_forall fun z => by
      rw [e, h.apply_eq hf]
      simp [dotProduct, mulVec, div_eq_inv_mul]
  refine ⟨per', h', first, fun a b => ?_⟩
  suffices S a b + -(2⁻¹ * (S b a + S a b)) = 0 by
    simpa [germ, deriv, hE.constantCoeff_eq, hS, constantCoeff_frameGerm, one, pderiv_X, Pi.single_apply,
      Finset.sum_add_distrib] using this
  rw [symm.apply a b]
  ring

theorem fderiv_eq_zero_of_even (hf : AnalyticAt ℂ f 0) (even : f.Even) : fderiv ℂ f 0 = 0 := by
  ext v
  have := (hasDerivAt_line hf (-v)).unique (f₁' := fderiv ℂ f 0 v) (by simpa [even _] using hasDerivAt_line hf v)
  simpa [CharZero.neg_eq_self_iff] using this

def differential (hΩ : IsPeriodMatrix Ω) : (Quarter g → ℂ) →ₗ[ℂ] (Fin (g + g) → ℂ) →L[ℂ] ℂ where
  toFun s := fderiv ℂ (thetaForm Ω s) 0
  map_add' s t := by
    rw [map_add, fderiv_add ((thetaForm_mem hΩ s).1 0).differentiableAt ((thetaForm_mem hΩ t).1 0).differentiableAt]
  map_smul' c s := by rw [map_smul, fderiv_const_smul ((thetaForm_mem hΩ s).1 0).differentiableAt, RingHom.id_apply]

theorem fderiv_thetaForm (hΩ : IsPeriodMatrix Ω) (s) : fderiv ℂ (thetaForm Ω s) 0 = differential hΩ s := rfl

theorem exists_isUnit_differentials (immerse : LefschetzImmersionAtOrigin₂) (hΩ : IsPeriodMatrix Ω) (H : HasCoordinates ι Ω) {r}
    (hr : AreParameters ι Ω r) :
    ∃ A : Mat g ℂ, IsUnit A ∧ ∀ a x, differential hΩ (r (some a)) x = ((A * periods Ω) *ᵥ x) a := by
  obtain ⟨per, h, first⟩ := exists_isFrame hΩ.1 isUnit_one
  let A : Mat g ℂ := of fun a b => constantCoeff (pderiv b (frameGerm per (thetaForm Ω (r (some a)))))
  have e (a) (z w : Fin g → ℂ) : differential hΩ (r (some a)) (per⁻¹ *ᵥ Fin.append z w) = (A *ᵥ z) a :=
    h.fderiv_origin (thetaForm_mem hΩ _) z w
  refine ⟨A, mulVec_injective_iff_isUnit.1 <| (injective_iff_map_eq_zero A.mulVecLin).2 fun z (hz : A *ᵥ z = 0) =>
    (h.periods_eq_zero_iff z 0).1 (immerse g Ω _ 0 hΩ fun s => ?_), fun a x => ?_⟩
  · obtain ⟨ε, hε, small⟩ := exists_supLE_smul H (thetaForm_mem hΩ s)
    obtain ⟨c, pos, lt⟩ := ι.surjective.exists.1 (NormedField.exists_norm_lt ℂ_[2] hε)
    have hs := small c lt
    obtain ⟨b, -, hb⟩ := hr.span (c • s - (c * thetaForm Ω s 0) • r none)
      (by simpa using hs.sub ((hr.integral none).smul hs.origin)) (by simp [hr.value])
    have even := fderiv_eq_zero_of_even ((thetaForm_mem hΩ _).1 0) hr.even
    rw [fderiv_thetaForm hΩ] at hb even ⊢
    simpa [even, e, hz, show c ≠ 0 by simpa using pos] using congr($hb (per⁻¹ *ᵥ Fin.append z 0))
  · obtain ⟨z, w, rfl⟩ := h.exists_eq x
    rw [e, ← mulVec_mulVec, ← Matrix.one_mul (periods Ω), ← first, h.firstKind_mulVec]

theorem parametersGiveModels (immerse : LefschetzImmersionAtOrigin₂) (coordinates : CoordinatesExist ι) :
    ParametersGiveModels ι := fun g Ω r hΩ good hr => by
  obtain ⟨A, hA, e⟩ := exists_isUnit_differentials immerse hΩ (coordinates g Ω hΩ good) hr
  obtain ⟨per₀, h₀, first₀⟩ := exists_isFrame hΩ.1 hA
  obtain ⟨per, h, first, hessian⟩ := h₀.exists_hessian_eq_zero (thetaForm_mem hΩ (r none)) (by simp [hr.value])
  refine ⟨⟨r, per, hΩ, good, hr, h.legendre, h.filtration, fun j => (constantCoeff_frameGerm per).trans (hr.value j),
    fun j b => ?_, hessian⟩, rfl⟩
  rw [constantCoeff_pderiv_frameGerm per ((thetaForm_mem hΩ _).1 0)]
  cases j with
  | none => simp [fderiv_eq_zero_of_even ((thetaForm_mem hΩ _).1 0) hr.even]
  | some a =>
    rw [fderiv_thetaForm hΩ, e, ← first₀, ← first, h.firstKind_mulVec]
    simp [Pi.single_apply]

end MainClauses.AnabelianReciprocity.ProP.Two.Model.Frames
