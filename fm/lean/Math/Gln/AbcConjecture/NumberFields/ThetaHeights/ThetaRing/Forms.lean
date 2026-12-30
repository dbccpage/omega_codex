module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaForms.Statements

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

theorem isFormOfDegree_zero (d : ℕ) : IsFormOfDegree d (0 : BaseRing g) :=
  ⟨0, fun x => by
    show (0 : ℂ) = _
    simp⟩

theorem IsFormOfDegree.add {d : ℕ} {F G : BaseRing g} (hF : IsFormOfDegree d F) (hG : IsFormOfDegree d G) :
    IsFormOfDegree d (F + G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ + f' τ, fun x => ?_⟩
  show F.1 x + G.1 x = _
  rw [hf, hf']
  ring

theorem IsFormOfDegree.mul {d e : ℕ} {F G : BaseRing g} (hF : IsFormOfDegree d F) (hG : IsFormOfDegree e G) :
    IsFormOfDegree (d + e) (F * G) := by
  obtain ⟨f, hf⟩ := hF
  obtain ⟨f', hf'⟩ := hG
  refine ⟨fun τ => f τ * f' τ, fun x => ?_⟩
  show F.1 x * G.1 x = _
  rw [hf, hf', pow_add]
  ring

theorem IsFormOfDegree.smul {d : ℕ} {F : BaseRing g} (hF : IsFormOfDegree d F) (c : ℂ) :
    IsFormOfDegree d (c • F) := by
  obtain ⟨f, hf⟩ := hF
  refine ⟨fun τ => c * f τ, fun x => ?_⟩
  show c * F.1 x = _
  rw [hf]
  ring

theorem isFormOfDegree_algebraMap (c : ℂ) : IsFormOfDegree 0 (algebraMap ℂ (BaseRing g) c) := by
  refine ⟨fun _ => c, fun x => ?_⟩
  show c = _
  rw [pow_zero, one_mul]

theorem isFormOfDegree_baseScale : IsFormOfDegree 1 (baseScale g) := by
  refine ⟨fun _ => 1, fun x => ?_⟩
  show x.1 none = _
  rw [pow_one, mul_one]

theorem isFormOfDegree_thetaNull (M : ℕ) (c : Characteristic g M) : IsFormOfDegree 1 (thetaNull M c) := by
  refine ⟨fun τ => thetaConstant M τ c, fun x => ?_⟩
  rw [thetaNull_apply, pow_one]

theorem isFormOfDegree_gradientForm (M : ℕ) (E : Fin g → Characteristic g M) :
    IsFormOfDegree (g + 2) (gradientForm M E) := by
  exact ⟨fun τ => gradientDeterminant M τ E, gradientForm_apply M E⟩

private def coneWeight (κ : ℂ) : BaseIndex g → ℂ := fun o => o.elim κ fun _ => 1

private theorem extend_weight_mul {d : ℕ} {F : BaseRing g} (hF : IsFormOfDegree d F) (κ : ℂ) {z : BaseIndex g → ℂ}
    (hz : z ∈ baseOpen g) :
    smoothRing.extend F (coneWeight κ * z) = κ ^ d * smoothRing.extend F z := by
  obtain ⟨f, hf⟩ := hF
  have hm : baseMatrix (coneWeight κ * z) = baseMatrix z := by
    simp [baseMatrix, coneWeight]
  have hz' : coneWeight κ * z ∈ baseOpen g := by
    show Siegel (baseMatrix (coneWeight κ * z))
    rw [hm]
    exact hz
  rw [smoothRing.extend_coe F ⟨_, hz'⟩ |>.trans (hf _), smoothRing.extend_coe F ⟨_, hz⟩ |>.trans (hf _)]
  simp only [hm, Pi.mul_apply, coneWeight, Option.elim_none, mul_pow]
  ring

private theorem derivation_weight_mul {d : ℕ} {F : BaseRing g} (hF : IsFormOfDegree d F) {κ : ℂ} (hκ : κ ≠ 0)
    (x y : baseOpen g) (hxy : ∀ o, x.1 o = coneWeight κ o * y.1 o) (t : BaseIndex g) :
    (smoothRing.derivation (baseOpen g) (Pi.single t 1) F).1 x =
      κ ^ d * ((coneWeight κ t)⁻¹ * (smoothRing.derivation (baseOpen g) (Pi.single t 1) F).1 y) := by
  classical
  have hw : coneWeight κ t ≠ 0 := by
    cases t with
    | none => exact hκ
    | some p => exact one_ne_zero
  set v : BaseIndex g → ℂ := (coneWeight κ t)⁻¹ • Pi.single t 1 with hvdef
  have hline : ∀ u : ℂ, x.1 + u • Pi.single t 1 = coneWeight κ * (y.1 + u • v) := by
    intro u
    funext o
    simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, hvdef, smul_eq_mul, hxy o]
    by_cases ho : o = t
    · subst ho
      simp only [Pi.single_eq_same]
      field_simp
    · simp [Pi.single_eq_of_ne ho]
  have hl : HasDerivAt (fun u : ℂ => y.1 + u • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add y.1
  have hE : HasFDerivAt (smoothRing.extend F) (fderiv ℂ (smoothRing.extend F) y.1) (y.1 + (0 : ℂ) • v) := by
    rw [zero_smul, add_zero]
    exact (smoothRing.differentiableAt_extend F y.2).hasFDerivAt
  have h1 := (hE.comp_hasDerivAt (0 : ℂ) hl).const_mul (κ ^ d)
  have hU : (fun u : ℂ => y.1 + u • v) ⁻¹' (baseOpen g : Set (BaseIndex g → ℂ)) ∈ nhds (0 : ℂ) := by
    refine hl.continuousAt.preimage_mem_nhds ?_
    rw [zero_smul, add_zero]
    exact (baseOpen g).isOpen.mem_nhds y.2
  refine smoothRing.derivation_apply_of_hasDerivAt _ F (F := smoothRing.extend F)
    (fun z => (smoothRing.extend_coe F z).symm) x ?_
  rw [smoothRing.derivation_apply]
  have hval : fderiv ℂ (smoothRing.extend F) y.1 v =
      (coneWeight κ t)⁻¹ * fderiv ℂ (smoothRing.extend F) y.1 (Pi.single t 1) := by
    rw [hvdef, map_smul, smul_eq_mul]
  rw [← hval]
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [hU] with u hu
  simp only [Function.comp_apply]
  rw [hline u, extend_weight_mul hF κ hu]

private theorem jacobian_val_of_scale {F : BaseIndex g → BaseRing g} {d : BaseIndex g → ℕ}
    (h : ∀ s, IsFormOfDegree (d s) (F s)) {κ : ℂ} (hκ : κ ≠ 0) (x y : baseOpen g)
    (hxy : ∀ o, x.1 o = coneWeight κ o * y.1 o) :
    (smoothRing.jacobian F).1 x = κ ^ (∑ s, d s) * κ⁻¹ * (smoothRing.jacobian F).1 y := by
  have hval : ∀ z : baseOpen g, (smoothRing.jacobian F).1 z =
      (Matrix.of fun s t => (smoothRing.derivation (baseOpen g) (Pi.single t 1) (F s)).1 z).det := fun z =>
    (RingHom.map_det (smoothRing.value z).toRingHom _).trans rfl
  have hA : (Matrix.of fun s t => (smoothRing.derivation (baseOpen g) (Pi.single t 1) (F s)).1 x) =
      Matrix.of fun s t => κ ^ d s * (Matrix.of fun s t => (coneWeight κ t)⁻¹ *
        (smoothRing.derivation (baseOpen g) (Pi.single t 1) (F s)).1 y) s t := by
    ext s t
    rw [Matrix.of_apply, Matrix.of_apply, Matrix.of_apply, derivation_weight_mul (h s) hκ x y hxy t]
  have hB := Matrix.det_mul_row (fun t => (coneWeight κ t)⁻¹)
    (Matrix.of fun s t => (smoothRing.derivation (baseOpen g) (Pi.single t 1) (F s)).1 y)
  simp only [Matrix.of_apply] at hB
  rw [hval, hval, hA, Matrix.det_mul_column, hB, Finset.prod_pow_eq_pow_sum, Fintype.prod_option]
  simp [coneWeight]
  ring

theorem isFormOfDegree_modularJacobian {F : BaseIndex g → BaseRing g} {d : BaseIndex g → ℕ}
    (h : ∀ s, IsFormOfDegree (d s) (F s)) : IsFormOfDegree (∑ s, d s + 2 * g + 2) (modularJacobian F) := by
  classical
  have h2 : (2 * (Real.pi : ℂ) * I) ^ Fintype.card (SiegelIndex g) ≠ 0 :=
    pow_ne_zero _ Complex.two_pi_I_ne_zero
  refine ⟨fun τ => if hτ : ∃ y : baseOpen g, baseMatrix y.1 = τ ∧ y.1 none = 1 then
    ((2 * Real.pi * I) ^ Fintype.card (SiegelIndex g))⁻¹ * (smoothRing.jacobian F).1 hτ.choose else 0,
    fun x => ?_⟩
  have hx : Siegel (baseMatrix x.1) := x.2
  have hv : ∀ G : BaseRing g, G.1 x = smoothRing.value x G := fun _ => rfl
  have hκ : smoothRing.value x (baseScale g) = x.1 none := rfl
  rw [hv, modularJacobian, map_smul, map_mul, map_pow, hκ, ← hv, smul_eq_mul]
  by_cases h0 : x.1 none = 0
  · rw [h0, zero_pow (by omega), zero_pow (by omega)]
    simp
  have hτ : ∃ y : baseOpen g, baseMatrix y.1 = baseMatrix x.1 ∧ y.1 none = 1 := exists_baseOpen hx 1
  dsimp only
  simp only [hτ, ↓reduceDIte]
  obtain ⟨hy, hy1⟩ := hτ.choose_spec
  rw [jacobian_val_of_scale h h0 x hτ.choose fun o => ?_]
  · rw [show 2 * g + 3 = 2 * g + 2 + 1 by ring, pow_succ, add_assoc, pow_add]
    field_simp
    ring
  cases o with
  | none => simp [hy1, coneWeight]
  | some p =>
    have := congrFun (siegelMatrix_injective hy) p
    show x.1 (some p) = 1 * _
    rw [one_mul]
    exact this.symm

theorem eq_zero_of_sum_isFormOfDegree {D : ℕ} {G : ℕ → BaseRing g} (h : ∀ d, IsFormOfDegree d (G d))
    (hs : ∑ d ∈ Finset.range D, G d = 0) : ∀ d < D, G d = 0 := by
  classical
  choose f hf using h
  intro d hd
  refine Subtype.ext (funext fun x => ?_)
  have hx : Siegel (baseMatrix x.1) := x.2
  have hP : ∀ κ : ℂ, (∑ e ∈ Finset.range D, Polynomial.C (f e (baseMatrix x.1)) * Polynomial.X ^ e).eval κ =
      (0 : Polynomial ℂ).eval κ := by
    intro κ
    obtain ⟨z, hz, hzκ⟩ := exists_baseOpen hx κ
    have hsz := congrArg (fun F : BaseRing g => smoothRing.value z F) hs
    simp only [map_sum, map_zero] at hsz
    rw [Polynomial.eval_zero, Polynomial.eval_finsetSum, ← hsz]
    refine Finset.sum_congr rfl fun e _ => ?_
    show _ = (G e).1 z
    rw [hf e z, hz, hzκ]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  have hP0 := Polynomial.funext hP
  have hc := congrArg (fun p : Polynomial ℂ => p.coeff d) hP0
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero,
    Finset.sum_ite_eq, Finset.mem_range, hd, ite_true] at hc
  rw [hf d x, hc, mul_zero]
  rfl

end AbcNumberFields.ThetaHeights
