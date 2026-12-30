import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Conjugates
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Dictionary
import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Disc
import Gln.AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.RingsAndSystems

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Family.Varieties
open Matrix MvPolynomial MumfordTateTateForms MumfordTateTateForms.LG

namespace Traces

section forms
variable {κ : Type} [Fintype κ]

def differential (F : MvPolynomial κ ℂ) (x v : κ → ℂ) : ℂ := v ⬝ᵥ fun i => eval x (pderiv i F)

omit [Fintype κ] in
theorem map_eval_eq (σ : ℂ ≃+* ℂ) (F : MvPolynomial κ ℂ) (x : κ → ℂ) :
    σ (eval x F) = eval (σ ∘ x) (MvPolynomial.map σ.toRingHom F) := by
  rw [eval_map]; exact eval₂_comp σ.toRingHom x F

theorem map_differential (σ : ℂ ≃+* ℂ) (F : MvPolynomial κ ℂ) (x v : κ → ℂ) :
    σ (differential F x v) = differential (MvPolynomial.map σ.toRingHom F) (σ ∘ x) (σ ∘ v) := by
  simp only [differential, dotProduct, map_sum, map_mul, map_eval_eq, pderiv_map, Function.comp_apply]

theorem hasDerivAt_eval (F : MvPolynomial κ ℂ) {f : ℂ → κ → ℂ} {v : κ → ℂ}
    (h : ∀ i, HasDerivAt (f · i) (v i) 0) :
    HasDerivAt (fun t => eval (f t) F) (differential F (f 0) v) 0 := by
  rw [differential, ← LevelRing.E.ev_grad]
  exact (LevelRing.H.ev_diff (f := id) differentiable_apply F (f 0)).hasFDerivAt.comp_hasDerivAt 0
    (hasDerivAt_pi.2 h)

def Takes (H : κ → MvPolynomial κ ℂ) (x y : κ → ℂ) : Prop :=
  ∀ i j, eval x (H i) * y j = eval x (H j) * y i

theorem Takes.smul {H : κ → MvPolynomial κ ℂ} {x y : κ → ℂ} {e : ℕ} (h : Takes H x y)
    (hH : ∀ i, (H i).IsHomogeneous e) (a b : ℂ) : Takes H (a • x) (b • y) := fun i j => by
  simp only [LevelRing.E.hom_smul (hH _), Pi.smul_apply, smul_eq_mul]
  linear_combination a ^ e * b * h i j

end forms

variable {g : ℕ} {Ω Ω' L L' : Mat ℂ g} {o : Quarter g} {φ φ' : Mx g ℤ} {σ : ℂ ≃+* ℂ} {e : ℕ}
  {H : Quarter g → MvPolynomial (Quarter g) ℂ}

def affine (Ω : Mat ℂ g) (o : Quarter g) (u : Fin g → ℂ) (i : Quarter g) : ℂ :=
  AH.hth Ω (ch i) u / AH.hth Ω (ch o) u

def tangent (Ω : Mat ℂ g) (o : Quarter g) : Matrix (Quarter g) (Fin g) ℂ :=
  LinearMap.toMatrix' <| LinearMap.pi fun i => (null Ω o ^ 2)⁻¹ •
    (null Ω o • (fderiv ℂ (AH.hth Ω (ch i)) 0).toLinearMap -
      null Ω i • (fderiv ℂ (AH.hth Ω (ch o)) 0).toLinearMap)

theorem tangent_mulVec (v i) : (tangent Ω o *ᵥ v) i =
    (fderiv ℂ (AH.hth Ω (ch i)) 0 v * null Ω o - null Ω i * fderiv ℂ (AH.hth Ω (ch o)) 0 v) /
      null Ω o ^ 2 := by
  rw [tangent, LinearMap.toMatrix'_mulVec]
  simp only [LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul,
    ContinuousLinearMap.coe_coe]
  ring

theorem tangent_mulVec_self (v) : (tangent Ω o *ᵥ v) o = 0 := by rw [tangent_mulVec]; ring

theorem rc_zero {n : ℕ} : rc (0 : Fin n → ℝ) = 0 := funext fun _ => Complex.ofReal_zero

theorem rc_mulVec (φ : Mx g ℤ) (x) :
    rc (φ.map (Int.cast : ℤ → ℝ) *ᵥ x) = φ.map (Int.cast : ℤ → ℂ) *ᵥ rc x := by
  ext i; simp [rc, mulVec, dotProduct]

theorem thetaCharacteristic_zero_eq_null (h : IsPeriodMatrix Ω) (i) : AH.hth Ω (ch i) 0 = null Ω i := by
  simpa [rc_zero, LevelRing.H.fac, LevelRing.H.nu, x0_eq_coord, null] using (LevelRing.H.thetaChar_eq_factor_mul h i 0).symm

theorem affine_periods (h : IsPeriodMatrix Ω) (x) :
    affine Ω o (periods Ω *ᵥ rc x) = (coord Ω x o)⁻¹ • coord Ω x := by
  ext i
  rw [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, ← x0_eq_coord, ← x0_eq_coord, LevelRing.H.thetaChar_eq_factor_mul h,
    LevelRing.H.thetaChar_eq_factor_mul h, mul_div_mul_left _ _ (LevelRing.H.fac_ne x)]
  rfl

theorem affine_zero (h : IsPeriodMatrix Ω) : affine Ω o 0 = (null Ω o)⁻¹ • null Ω := by
  simpa [rc_zero, null] using affine_periods (o := o) h 0

theorem eval_affine (h : IsPeriodMatrix Ω) {F} (hF : F ∈ LevelRing.It Ω) (c : ℂ) (u) :
    eval (c • affine Ω o u) F = 0 := by
  obtain ⟨x, rfl⟩ := AH.periodMatrix_mulVec_ofReal_surjective h u
  rw [normalizedPeriods_eq_periods, affine_periods h, smul_smul, LevelRing.E.hom_smul hF.1.choose_spec, ← thetaCoordinate_eq_coord, hF.2,
    mul_zero]

section chart
variable (h : IsPeriodMatrix Ω) (ho : null Ω o ≠ 0)
include h ho

theorem affine_zero_self : affine Ω o 0 o = 1 := by simp [affine_zero h, ho]

theorem hasDerivAt_affine (v i) :
    HasDerivAt (fun t : ℂ => affine Ω o (t • v) i) ((tangent Ω o *ᵥ v) i) 0 := by
  have d (i : Quarter g) : HasDerivAt (fun t : ℂ => AH.hth Ω (ch i) (t • v))
      (fderiv ℂ (AH.hth Ω (ch i)) 0 v) 0 := by
    simpa [HasLineDerivAt] using (AH.holomorphicTheta_differentiable h (ch i) 0).hasFDerivAt.hasLineDerivAt v
  simpa only [tangent_mulVec, zero_smul, thetaCharacteristic_zero_eq_null h, affine] using
    (d i).fun_div (d o) (by rwa [zero_smul, thetaCharacteristic_zero_eq_null h])

theorem tangent_injective : Function.Injective (tangent Ω o).mulVec := by
  refine (injective_iff_map_eq_zero (tangent Ω o).mulVecLin).2 fun v hv => ?_
  refine LevelRing.H.nu_imm (LevelRing.stk.facts g) LevelRing.rieRow_of PeriodBoundSiegelFamilies.sup h 0 v
    (fderiv ℂ (AH.hth Ω (ch o)) 0 v / null Ω o) fun i => ?_
  have k : (tangent Ω o *ᵥ v) i = 0 := congrFun hv i
  rw [tangent_mulVec, div_eq_iff (pow_ne_zero 2 ho)] at k
  rw [LevelRing.H.nu, thetaCharacteristic_zero_eq_null h]
  field_simp
  linear_combination k

theorem differential_eq_zero {F} (hF : F ∈ LevelRing.It Ω) (c : ℂ) (v) :
    differential F (affine Ω o 0) (c • affine Ω o 0 + tangent Ω o *ᵥ v) = 0 := by
  have d := hasDerivAt_eval F (f := fun t => (1 + t * c) • affine Ω o (t • v))
    (v := c • affine Ω o 0 + tangent Ω o *ᵥ v) fun i => by
      simpa using ((hasDerivAt_mul_const (x := (0 : ℂ)) c).const_add 1).fun_mul (hasDerivAt_affine h ho v i)
  simp only [eval_affine h hF] at d
  simpa using d.unique (hasDerivAt_const _ _)

theorem exists_tangent_eq {w : Quarter g → ℂ} (hw : ∀ F ∈ LevelRing.It Ω, differential F (affine Ω o 0) w = 0)
    (h0 : w o = 0) : ∃ v, tangent Ω o *ᵥ v = w := by
  let W := Submodule.span ℂ ((fun F i => eval (affine Ω o 0) (pderiv i F)) '' LevelRing.It Ω)
  have smooth : Module.finrank ℂ W + g + 1 = Fintype.card (Quarter g) := ((PeriodBoundSiegelFamilies.torus g Ω h).2.1 (affine Ω o 0)
    ⟨Function.ne_iff.2 ⟨o, by simp [affine_zero_self h ho]⟩, fun F hF => by
      simpa using eval_affine (o := o) h hF 1 0⟩).1
  let T := W.dualAnnihilator.comap (dotProductEquiv ℂ (Quarter g)).toLinearMap
  have mem {w} (hw : ∀ F ∈ LevelRing.It Ω, differential F (affine Ω o 0) w = 0) : w ∈ T :=
    (Submodule.mem_dualAnnihilator _).2 <|
      (Submodule.span_le (p := LinearMap.ker (dotProductEquiv ℂ (Quarter g) w))).2 <| by
        rintro _ ⟨F, hF, rfl⟩; exact hw F hF
  let f := (LinearMap.toSpanSingleton ℂ _ (affine Ω o 0)).coprod (tangent Ω o).mulVecLin
  have fo (x) : f x o = x.1 := by simp [f, affine_zero_self h ho, tangent_mulVec_self]
  have inj : Function.Injective f := fun x y k => by
    have k1 : x.1 = y.1 := by rw [← fo, k, fo]
    exact Prod.ext k1 (tangent_injective h ho (by simpa [f, k1] using k))
  have range : LinearMap.range f = T := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact mem fun F hF => differential_eq_zero h ho hF x.1 x.2
    · have k := Subspace.finrank_add_finrank_dualAnnihilator_eq W
      replace k := k.trans ((Module.finrank_fintype_fun_eq_card ℂ).trans smooth.symm)
      rw [LinearMap.finrank_range_of_inj inj,
        show Module.finrank ℂ T = _ from (LinearEquiv.ofSubmodule' _ _).finrank_eq]
      simp only [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]
      omega
  obtain ⟨x, rfl⟩ := range.ge (mem hw)
  exact ⟨x.2, by simp [f, (fo x).symm.trans h0]⟩

end chart

structure Represents (H : Quarter g → MvPolynomial (Quarter g) ℂ) (e : ℕ) (Ω : Mat ℂ g) (φ : Mx g ℤ) :
    Prop where
  homogeneous : ∀ i, (H i).IsHomogeneous e
  takes : ∀ x, Takes H (coord Ω x) (coord Ω (φ.map (Int.cast : ℤ → ℝ) *ᵥ x))

theorem Represents.differential_eq (R : Represents H e Ω φ) (h : IsPeriodMatrix Ω) (ho : null Ω o ≠ 0)
    (hL : periods Ω * φ.map (Int.cast : ℤ → ℂ) = L * periods Ω) (v i) :
    differential (H i) (affine Ω o 0) (tangent Ω o *ᵥ v) =
      differential (H o) (affine Ω o 0) (tangent Ω o *ᵥ v) * affine Ω o 0 i +
        eval (affine Ω o 0) (H o) * (tangent Ω o *ᵥ L *ᵥ v) i := by
  have k (u) : Takes H (affine Ω o u) (affine Ω o (L *ᵥ u)) := by
    obtain ⟨x, rfl⟩ := AH.periodMatrix_mulVec_ofReal_surjective h u
    rw [normalizedPeriods_eq_periods, mulVec_mulVec, ← hL, ← mulVec_mulVec, ← rc_mulVec, affine_periods h,
      affine_periods h]
    exact (R.takes x).smul R.homogeneous _ _
  have d (i j) := (hasDerivAt_eval (H i) (f := fun t => affine Ω o (t • v))
    (hasDerivAt_affine h ho v)).fun_mul (hasDerivAt_affine h ho (L *ᵥ v) j)
  have := (d i o).unique ((d o i).congr_of_eventuallyEq (.of_forall fun t => by
    simpa only [mulVec_smul] using k (t • v) i o))
  simpa only [zero_smul, affine_zero_self h ho, tangent_mulVec_self, mul_one, mul_zero, add_zero] using this

theorem exists_factor (h : IsPeriodMatrix Ω) {x x'} (k : Carries σ Ω Ω' x x') :
    ∃ c : ℂ, coord Ω' x' = c • σ ∘ coord Ω x := by
  obtain ⟨c, k⟩ := k
  refine ⟨c⁻¹, ?_⟩
  rw [k, inv_smul_smul₀]
  rintro rfl
  exact coord_ne_zero h x (funext fun i => by simpa using congrFun k i)

theorem exists_rat_carries (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (k : IsConjugate σ Ω Ω')
    (y : Fin (g + g) → ℚ) : ∃ x : Fin (g + g) → ℚ, Carries σ Ω Ω' (fun i => x i) fun i => y i := by
  obtain ⟨c, hc⟩ := exists_matrix_level h' h (isConjugate_inv h k)
  obtain ⟨N, N0, hN⟩ : ∃ N : ℕ, N ≠ 0 ∧ ∀ i, (y i).den ∣ N :=
    ⟨∏ i, (y i).den, Finset.prod_ne_zero_iff.2 fun i _ => (y i).den_nz,
      fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i)⟩
  have frac (i) : ∃ m : ℤ, (y i : ℝ) = m / N := by
    obtain ⟨d, rfl⟩ := hN i
    refine ⟨(y i).num * d, ?_⟩
    push_cast
    rw [mul_div_mul_right _ _ (Nat.cast_ne_zero.2 (right_ne_zero_of_mul N0)), Rat.cast_def]
  choose m hm using frac
  obtain ⟨U, hU, -⟩ := hc N N0
  obtain ⟨d, hd⟩ := exists_factor h' ⟨c, hU m⟩
  refine ⟨fun i => (U *ᵥ m) i / N, σ d, funext fun i => ?_⟩
  simp only [hm, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast, hd, Function.comp_apply,
    Pi.smul_apply, smul_eq_mul, map_mul]
  exact congrArg _ (σ.apply_symm_apply _)

theorem Represents.map (R : Represents H e Ω φ) (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω')
    (k : IsConjugate σ Ω Ω') (hφ : IsConjugateHom σ Ω Ω' Ω Ω' φ φ') :
    Represents (fun i => MvPolynomial.map σ.toRingHom (H i)) e Ω' φ' := by
  have hom (i) := (R.homogeneous i).map σ.toRingHom
  have c : Continuous (coord Ω') := thetaCoordinate_eq_coord Ω' ▸ continuous_pi (LevelRing.B.continuous_thetaChar h')
  have c' (F j) : Continuous fun x =>
      eval (coord Ω' x) F * coord Ω' (φ'.map (Int.cast : ℤ → ℝ) *ᵥ x) j :=
    ((continuous_eval F).comp c).mul
      ((continuous_apply j).comp (c.comp (continuous_const.matrix_mulVec continuous_id)))
  refine ⟨hom, fun x i j => ?_⟩
  refine (DenseRange.piMap fun _ => Rat.denseRange_cast).induction_on x
    (isClosed_eq (c' _ j) (c' _ i)) fun y => ?_
  obtain ⟨x, hx⟩ := exists_rat_carries h h' k y
  obtain ⟨a, ha⟩ := exists_factor h hx
  obtain ⟨b, hb⟩ := exists_factor h (hφ.2 _ _ hx)
  unfold Pi.map
  rw [ha, hb]
  refine Takes.smul (fun i j => ?_) hom a b i j
  simpa only [map_mul, map_eval_eq, Function.comp_apply] using congrArg σ (R.takes (fun i => x i) i j)

theorem Represents.trace_eq (R : Represents H e Ω φ) (h0 : ∃ i, eval (null Ω) (H i) ≠ 0)
    (h : IsPeriodMatrix Ω) (h' : IsPeriodMatrix Ω') (k : IsConjugate σ Ω Ω')
    (hφ : IsConjugateHom σ Ω Ω' Ω Ω' φ φ') (hL : periods Ω * φ.map (Int.cast : ℤ → ℂ) = L * periods Ω)
    (hL' : periods Ω' * φ'.map (Int.cast : ℤ → ℂ) = L' * periods Ω') : L'.trace = σ L.trace := by
  obtain ⟨o, ho⟩ : ∃ o, null Ω o ≠ 0 := Function.ne_iff.1 (null_ne_zero h)
  obtain ⟨c, hc⟩ := k.2
  have hc' (i) : σ (null Ω i) = c * null Ω' i := congrFun hc i
  obtain ⟨c0, ho'⟩ := mul_ne_zero_iff.1 (hc' o ▸ (map_ne_zero σ).2 ho)
  have origin : σ ∘ affine Ω o 0 = affine Ω' o 0 := funext fun i => by
    simp only [Function.comp_apply, affine, thetaCharacteristic_zero_eq_null h, thetaCharacteristic_zero_eq_null h', map_div₀, hc',
      mul_div_mul_left _ _ c0]
  have Ho : σ (eval (affine Ω o 0) (H o)) ≠ 0 := by
    obtain ⟨i, hi⟩ := h0
    have t := R.takes 0 i o
    rw [mulVec_zero] at t
    rw [map_ne_zero, affine_zero h, LevelRing.E.hom_smul (R.homogeneous o)]
    exact mul_ne_zero (by simp [ho]) (left_ne_zero_of_mul (t.symm.trans_ne (mul_ne_zero hi ho)))
  have ideal := (PeriodBoundSiegelFamilies.torus g Ω h).2.2 σ Ω' c h' (k.1 _ (by
    rw [ee, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff]; exact ⟨4, by push_cast; ring⟩))
    (by rwa [thetaNull_eq_null, thetaNull_eq_null])
  have lift (v) : ∃ v', tangent Ω' o *ᵥ v' = σ ∘ (tangent Ω o *ᵥ v) := by
    refine exists_tangent_eq h' ho' (fun F' hF' => ?_) (by simp [tangent_mulVec_self])
    obtain ⟨F, hF, rfl⟩ := ideal.ge hF'
    rw [← origin, ← map_differential]
    simpa using differential_eq_zero h ho hF 0 v
  choose b hb using lift
  obtain ⟨B, hB⟩ : ∃ B : Mat ℂ g, tangent Ω' o * B = (tangent Ω o).map σ :=
    ⟨of fun i j => b (Pi.single j 1) i, by
      ext i j
      exact (congrFun (hb (Pi.single j 1)) i).trans (by simp)⟩
  have conj {m : Type} (M : Matrix m (Fin g) ℂ) (v) : M.map σ *ᵥ σ ∘ v = σ ∘ (M *ᵥ v) :=
    funext fun i => (σ.toRingHom.map_mulVec M v i).symm
  have key (v) : tangent Ω' o *ᵥ B *ᵥ σ ∘ v = σ ∘ (tangent Ω o *ᵥ v) := by rw [mulVec_mulVec, hB, conj]
  have unit : IsUnit B := mulVec_injective_iff_isUnit.1 <| σ.surjective.comp_left.forall₂.2
    fun v w t => congrArg _ (tangent_injective h ho (σ.injective.comp_left (by
      simp only [← key, t])))
  have comm : L' * B = B * L.map σ := ext_iff_mulVec.2 <| σ.surjective.comp_left.forall.2 fun v => by
    refine tangent_injective h' ho' (funext fun i => ?_)
    have d := congrArg σ (R.differential_eq h ho hL v i)
    have d' := (R.map h h' k hφ).differential_eq h' ho' hL' (B *ᵥ σ ∘ v) i
    simp only [key, ← origin, ← map_differential, ← map_eval_eq, Function.comp_apply] at d'
    rw [d', map_add, map_mul, map_mul, add_right_inj, mul_right_inj' Ho] at d
    rwa [← mulVec_mulVec, ← mulVec_mulVec, conj, key]
  rw [AddMonoidHom.map_trace σ, ← trace_conj unit (L.map σ), ← comm,
    mul_nonsing_inv_cancel_right _ _ ((isUnit_iff_isUnit_det B).1 unit)]

theorem exists_represents {K₀ : IntermediateField ℚ ℂ} {n l : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g}
    {Z : LevelRing.Lin n g} {c z} (hS : LevelRing.Std Φ Z c) (hF : Φ.Fam l) (hz : z ∈ Φ.T) (hφ : LevelRing.Hom Φ z z φ) :
    ∃ H e, Represents H e (Z z) φ ∧ ∃ i, eval (null (Z z)) (H i) ≠ 0 := by
  obtain ⟨a, ha⟩ := hφ
  obtain ⟨e, s, H, hH, nz⟩ := PeriodBoundSiegelFamilies.tup _ _ _ Φ Z c l hS hF z hz φ a ha
  obtain ⟨t, i, hi⟩ := nz 0
  obtain ⟨β, hβ⟩ := hS.th
  obtain ⟨ν, ν0, hν⟩ := hβ z hz
  have factor (x) : ∃ d ≠ (0 : ℂ), coord (Z z) x ∘ β = d • fun i => Φ.θ i z (Φ.P z *ᵥ rc x) :=
    ⟨ν⁻¹ * LevelRing.H.fc Φ z x, mul_ne_zero (inv_ne_zero ν0) (Complex.exp_ne_zero _), funext fun i => by
      rw [Pi.smul_apply, smul_eq_mul, mul_assoc, eq_inv_mul_iff_mul_eq₀ ν0, Function.comp_apply,
        ← x0_eq_coord, ← hν]
      simp only [Raw.Ψ, LevelRing.H.fc, add_zero]⟩
  choose d d0 hd using factor
  refine ⟨fun i => rename β (H t (β.symm i)), e,
    ⟨fun i => (hH t _).1.rename_isHomogeneous, fun x i j => ?_⟩, β i, ?_⟩
  · have k : Takes (H t) (coord (Z z) x ∘ β) (coord (Z z) (φ.map (Int.cast : ℤ → ℝ) *ᵥ x) ∘ β) := by
      rw [hd, hd, rc_mulVec, mulVec_mulVec, show Φ.P z * φ.map (Int.cast : ℤ → ℂ) = _ from ha,
        ← mulVec_mulVec]
      exact Takes.smul (fun i j => (hH t i).2.2 j _) (fun i => (hH t i).1) _ _
    simpa [eval_rename] using k (β.symm i) (β.symm j)
  · simp only [eval_rename, β.symm_apply_apply, null, hd, LevelRing.E.hom_smul (hH t i).1, rc_zero, mulVec_zero]
    exact mul_ne_zero (pow_ne_zero _ (d0 0)) hi

end Traces

theorem trace_conjugate {K₀ : IntermediateField ℚ ℂ} {n g l : ℕ} [Fact l.Prime] {Φ : Raw K₀ n g}
    {Z : LevelRing.Lin n g} {c z} {σ : ℂ ≃+* ℂ} {Ω' L L' : Mat ℂ g} {φ φ' : Mx g ℤ} (hS : LevelRing.Std Φ Z c)
    (hF : Φ.Fam l) (hz : z ∈ Φ.T) (h' : IsPeriodMatrix Ω') (k : IsConjugate σ (Z z) Ω')
    (hφ : IsConjugateHom σ (Z z) Ω' (Z z) Ω' φ φ')
    (hL : periods (Z z) * φ.map (Int.cast : ℤ → ℂ) = L * periods (Z z))
    (hL' : periods Ω' * φ'.map (Int.cast : ℤ → ℂ) = L' * periods Ω') : L'.trace = σ L.trace := by
  obtain ⟨H, e, R, h0⟩ := Traces.exists_represents hS hF hz ((hom_iff_isHom hS hF hz hz).2 ⟨L, hL⟩)
  exact R.trace_eq h0 (hS.sieg z hz).1 h' k hφ hL hL'

end MainClauses.AnabelianReciprocity.ProP.Family.Varieties
