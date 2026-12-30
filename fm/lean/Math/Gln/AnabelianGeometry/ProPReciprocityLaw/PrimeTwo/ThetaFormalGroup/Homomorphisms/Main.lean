import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Homomorphisms.AbelianIntegrals
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.ThetaFormalGroup.Homomorphisms.FiniteExtensions

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Two.Model
open Matrix MvPowerSeries ProP.Family ProP.Comparison.Analytic
open ProP.Comparison (BoundedBy IsBounded evalAt evalAt_origin evalAt_mul)
open ProP.Count (Mat)

variable {ι : ℂ ≃+* ℂ_[2]}

namespace Homs
variable {g g' k : ℕ} {Ω : Mat g ℂ} {Ω' : Mat g' ℂ} {M : Model ι Ω} {f u : (Fin (g + g) → ℂ) → ℂ}
  {x : Fin (g + g) → ℚ} {φ : Matrix (Fin (g' + g')) (Fin (g + g)) ℤ}

theorem exists_supLE (H : HasCoordinates ι Ω) (hf : f ∈ ofDegree Ω k) : ∃ c, SupLE ι c f := by
  obtain ⟨n, a, t, e, he, eq⟩ := H.interpolation k 3 (by decide)
  refine ⟨∑ i, ‖ι (f (labelPoint a (t i)))‖, fun x => ?_⟩
  rw [← congrFun (eq f hf) (toComplex x), Finset.sum_apply, map_sum]
  exact norm_sum_le_of_le _ fun i _ => by simpa using mul_le_of_le_one_right (norm_nonneg _) ((he i).2 x)

theorem norm_eq_one_of_mul (bf : SupLE ι 1 f) (bu : SupLE ι 1 u) (h : ‖ι ((f * u) (toComplex x))‖ = 1) :
    ‖ι (f (toComplex x))‖ = 1 ∧ ‖ι (u (toComplex x))‖ = 1 := by
  rw [Pi.mul_apply, map_mul, norm_mul] at h
  exact ⟨(bf x).antisymm (h.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (bu x))),
    (bu x).antisymm (h.ge.trans (mul_le_of_le_one_left (norm_nonneg _) (bf x)))⟩

theorem ne_zero_of_norm {c : ℂ} (h : ‖ι c‖ = 1) : c ≠ 0 := fun e => by simp [e] at h

variable (M k) in
theorem quotient_eq_mul_inv (u0 : u 0 = 1) :
    M.quotient f u = M.quotient f (M.form none ^ k) * (M.quotient u (M.form none ^ k))⁻¹ := by
  rw [MvPowerSeries.eq_mul_inv_iff_mul_eq (by simp [constantCoeff_quotient, u0, form_origin]),
    quotient_mul_quotient M (by simp [u0])]

variable (S : HasSeries M)
include S

theorem boundedBy_quotient {c} (hf : f ∈ ofDegree Ω k) (hu : u ∈ ofDegree Ω k) (bf : SupLE ι c f)
    (bu : SupLE ι 1 u) (u0 : u 0 = 1) : BoundedBy c (M.quotient f u) := by
  rw [quotient_eq_mul_inv k M u0, ← mul_one c]
  exact (S.boundedBy k c f hf bf).mul
    (boundedBy_inv (S.boundedBy k 1 u hu bu) (by simp [constantCoeff_quotient, u0, form_origin]))

theorem norm_div_sub_lt (hx : ReducesToZero ι Ω x) (hf : f ∈ ofDegree Ω k) (bf : SupLE ι 1 f) :
    ‖ι (f (toComplex x) / M.form none (toComplex x) ^ k) - ι (f 0)‖ < 1 := by
  refine lt_of_le_of_lt ?_ (S.norm x hx).1
  simpa [S.evalAt_eq x hx k f hf, evalAt_origin, constantCoeff_quotient, form_origin] using
    (S.boundedBy k 1 f hf bf).norm_evalAt_sub_le (b := 0) (S.norm x hx).1 (by simp)

theorem norm_eq_one (hx : ReducesToZero ι Ω x) (hu : u ∈ ofDegree Ω k) (bu : SupLE ι 1 u) (u0 : u 0 = 1) :
    ‖ι (u (toComplex x))‖ = 1 := by
  have := norm_div_sub_lt S hx hu bu
  rw [sub_eq_add_neg, u0] at this
  simpa [(S.norm x hx).2] using IsUltrametricDist.norm_eq_of_add_norm_lt_max (this.trans_le (by simp))

theorem evalAt_quotient (hx : ReducesToZero ι Ω x) (hf : f ∈ ofDegree Ω k) (hu : u ∈ ofDegree Ω k)
    (bf : SupLE ι 1 f) (bu : SupLE ι 1 u) (u0 : u 0 = 1) :
    evalAt (M.point x) (M.quotient f u) = ι (f (toComplex x) / u (toComplex x)) := by
  have ne := pow_ne_zero k (ne_zero_of_norm (S.norm x hx).2)
  rw [← div_div_div_cancel_right₀ ne, map_div₀,
    eq_div_iff ((map_ne_zero ι).2 (div_ne_zero (ne_zero_of_norm (norm_eq_one S hx hu bu u0)) ne)),
    ← S.evalAt_eq x hx k f hf, ← S.evalAt_eq x hx k u hu, ← evalAt_mul (boundedBy_quotient S hf hu bf bu u0).isConvergent
      (S.boundedBy k 1 u hu bu).isConvergent (S.norm x hx).1, quotient_mul_quotient M (by simp [u0])]

theorem isBounded_integrals (H : HasCoordinates ι Ω) (M' : Model ι Ω') (hφ : IsHom Ω Ω' φ) (i) :
    IsBounded (subst (M.mapSeries M' φ) (M'.integrals i) - ∑ j, (φ i j : ℂ_[2]) • M.integrals j) := by
  obtain ⟨f, hf, eq⟩ := exists_quotient_eq_sub M M' hφ i
  obtain ⟨N, w, hw, bw, w0⟩ := exists_sub_mem_unitForms M M' hφ
  have mem {f} (hf : f ∈ thetaFunctions Ω (φᵀ * riemannForm ℤ g' * φ + riemannForm ℤ g)) :
      f * w ∈ ofDegree Ω (N + 1) := by
    have := SetLike.mul_mem_graded hf hw
    rwa [add_right_comm, add_sub_cancel, ← succ_nsmul] at this
  have hu := SetLike.mul_mem_graded (pullback_mem (form_mem_riemannForm M' none) hφ) (form_mem_riemannForm M none)
  rw [← eq, ← quotient_mul_mul M (hf.1 0) (hu.1 0) (hw.1 0) (by simp [w0])]
  exact (exists_supLE H (mem hf)).imp fun c bf => boundedBy_quotient S (mem hf) (mem hu) bf
    (((supLE_pullback φ (M'.parameters.integral none)).mul (M.parameters.integral none)).mul bw)
    (by simp [form_origin, w0])

omit S in
theorem represents (M' : Model ι Ω') (hφ : IsHom Ω Ω' φ) (integral : ∀ a, BoundedBy 1 (M.mapSeries M' φ a))
    (l : ℕ) [Fact l.Prime] : M.Represents M' (φ.map (Int.cast : ℤ → ℤ_[l])) (M.mapSeries M' φ) := by
  have zero := constantCoeff_mapSeries M M' φ
  refine ⟨zero, integral, fun f h ⟨k, s, hs, u, hu, bs, bu, u0, ⟨ρ, hρ, near⟩, values⟩ => ?_⟩
  obtain ⟨N, w, hw, bw, w0, mem⟩ := exists_factor M M' hφ k
  refine ⟨N, _, mem s hs, _, mem u hu, (supLE_pullback φ bs).mul bw, (supLE_pullback φ bu).mul bw, by simp [u0, w0],
    ⟨ρ, hρ, ?_⟩, fun a t unit => ?_⟩
  · rw [quotient_mul_mul M (analyticAt_pullback φ (hs.1 0)) (analyticAt_pullback φ (hu.1 0)) hw (by simp [w0]),
      ← subst_quotient M M' φ (hs.1 0) hs.2.1 hu (by simp [u0]), ← subst_sub (hasSubst_of_constantCoeff_zero zero)]
    exact near.subst zero integral
  obtain ⟨nu, nw⟩ : ‖ι (u (φ.map Int.cast *ᵥ labelPoint a t))‖ = 1 ∧ ‖ι (w (labelPoint a t))‖ = 1 :=
    norm_eq_one_of_mul (supLE_pullback φ bu) bw unit
  let m := φ *ᵥ fun j => ((PadicInt.toZModPow a (t j)).val : ℤ)
  obtain ⟨c, hc, eq⟩ := exists_unit_of_label ι (k • riemannForm ℤ g') (a := a) (t := φ.map Int.cast *ᵥ t) (m := m)
    fun i => by simp [m, mulVec, dotProduct]
  rw [show (toComplex fun i => 8 * m i / l ^ a) = φ.map Int.cast *ᵥ labelPoint a t by
    rw [labelPoint, ← toComplex_mulVec]
    refine congrArg _ (funext fun i => ?_)
    simp only [m, mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Finset.mul_sum, Finset.sum_div,
      Matrix.map_apply]
    exact Finset.sum_congr rfl fun j _ => by ring] at eq
  specialize values a (φ.map Int.cast *ᵥ t)
  rw [eq _ s hs, eq _ u hu, mul_div_mul_left _ _ (ne_zero_of_norm hc)] at values
  rw [Pi.mul_apply, Pi.mul_apply, mul_div_mul_right _ _ (ne_zero_of_norm nw)]
  exact values (by simp [hc, nu])

end Homs

open Homs in
theorem homsAreIntegral (coordinates : CoordinatesExist ι) (series : ModelsHaveSeries ι)
    (algebraic : GeneratorsAreAlgebraic ι) (jets : JetsAreRational ι) : HomsAreIntegral ι := by
  intro g g' Ω Ω' M M' φ hφ
  have H := coordinates g Ω M.isPeriodMatrix M.good
  have S := series g Ω M
  obtain ⟨N, w, hw, bw, w0, mem⟩ := exists_factor M M' hφ 1
  let s j := (fun x => M'.form j (φ.map Int.cast *ᵥ x)) * w
  have hs (j) : s j ∈ ofDegree Ω N := mem _ (M'.form_mem j)
  have bs (j) : SupLE ι 1 (s j) := (supLE_pullback φ (M'.parameters.integral j)).mul bw
  have s0 : s none 0 = 1 := by simp [s, form_origin, w0]
  have eq (a) : M.quotient (s (some a)) (s none) = M.mapSeries M' φ a := quotient_mul_mul M
    (analyticAt_pullback φ ((M'.form_mem _).1 0)) (analyticAt_pullback φ ((M'.form_mem _).1 0)) hw (by simp [w0])
  have zero := constantCoeff_mapSeries M M' φ
  have integral (a) : BoundedBy 1 (M.mapSeries M' φ a) := eq a ▸ boundedBy_quotient S (hs _) (hs _) (bs _) (bs _) s0
  refine ⟨zero, integral, isBounded_integrals S H M' hφ, fun _ _ hf _ => subst_quotient M M' φ (hf.1 0) hf.2.1,
    fun x hx => ?_, fun K _ hK => ?_, represents M' hφ integral⟩
  · have unit := (norm_eq_one_of_mul (supLE_pullback φ (M'.parameters.integral none)) bw
      (Homs.norm_eq_one S hx (hs none) (bs none) s0)).2
    refine ⟨fun r br r0 => ?_, fun a => ?_⟩
    · simpa [r0, unit, (S.norm x hx).2, toComplex_mulVec] using
        norm_div_sub_lt S hx (mem _ (thetaForm_mem M'.isPeriodMatrix r)) ((supLE_pullback φ br).mul bw)
    rw [← eq, evalAt_quotient S hx (hs _) (hs _) (bs _) (bs _) s0, point, toComplex_mulVec]
    exact congrArg ι (mul_div_mul_right _ _ (ne_zero_of_norm unit)).symm
  obtain ⟨n, v, hv, finite⟩ := exists_generates algebraic jets hK
  have regular (j) := isRegularSeries_quotient H S hv (hs j) (bs j)
  refine exists_field_congruent finite (boundedBy_of_generates S hv) (fun a => ?_) integral zero
  rw [← eq, quotient_eq_mul_inv N M s0]
  exact (regular _).mul ((regular _).inv (S.boundedBy N 1 _ (hs _) (bs _))
    (by simp [constantCoeff_quotient, s0, form_origin]))

end MainClauses.AnabelianReciprocity.ProP.Two.Model
