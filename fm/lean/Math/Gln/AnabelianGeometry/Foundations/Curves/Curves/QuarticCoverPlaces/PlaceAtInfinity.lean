import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.InfinitePlaceStatement

open Polynomial

namespace PadicSections
namespace K

universe u

private theorem isUnit_of_mul_sq_eq_sq {Om : Type u} [Field Om] {f c d : Om[X]} (hf : Squarefree f)
    (hc : c ≠ 0) (h : f * c ^ 2 = d ^ 2) : IsUnit f := by
  have h1 : c ^ 2 ∣ d ^ 2 := ⟨f, by rw [← h]; ring⟩
  obtain ⟨w, rfl⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 h1
  have h2 : f = w * w := by
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    apply mul_right_cancel₀ hc2
    rw [h]; ring
  have hw : IsUnit w := hf w ⟨1, by rw [h2, mul_one]⟩
  rw [h2]; exact hw.mul hw

private theorem curve_coord_x_ne_zero {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}
    (C : KCurve Om F f) : C.x ≠ 0 := by
  intro h
  exact C.tr ⟨X, X_ne_zero, by simp [h]⟩

private theorem aeval_mul_y_add_aeval_ne_zero {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}
    {g : ℕ} (C : KCurve Om F f) (hs : KSmooth f g) (p q : Om[X]) (hp : p ≠ 0)
    (h0 : aeval C.x p * C.y + aeval C.x q = 0) : False := by
  have he : aeval C.x (f * p ^ 2 - q ^ 2) = 0 := by
    have hy : C.y * aeval C.x p = -aeval C.x q := by linear_combination h0
    have : aeval C.x f * aeval C.x p ^ 2 = aeval C.x q ^ 2 := by
      rw [← C.eq]; linear_combination (C.y * aeval C.x p - aeval C.x q) * hy
    simp only [map_sub, map_mul, map_pow]; rw [this, sub_self]
  have hfc : f * p ^ 2 = q ^ 2 := by
    by_contra hne
    exact C.tr ⟨_, sub_ne_zero.2 hne, he⟩
  have hu := isUnit_of_mul_sq_eq_sq hs.2.2.1 hp hfc
  have := natDegree_eq_zero_of_isUnit hu
  rcases hs.2.2.2 with h | h <;> omega

private theorem aeval_inv_eq_aeval_reflect_mul {Om F : Type u} [Field Om] [Field F] [Algebra Om F] (x : F)
    (hx : x ≠ 0) (N : ℕ) (c : Om[X]) (hc : c.natDegree ≤ N) :
    aeval x⁻¹ c = aeval x (reflect N c) * x⁻¹ ^ N := by
  let : Invertible x⁻¹ := invertibleOfNonzero (inv_ne_zero hx)
  have h := eval₂_reflect_mul_pow (algebraMap Om F) x⁻¹ N c hc
  rw [invOf_eq_inv, inv_inv] at h
  rw [aeval_def, aeval_def, h]

private theorem eval_infinity_eq_zero_of_eval_coord_eq_zero {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}
    {g : ℕ} (C : KCurve Om F f) (hs : KSmooth f g) (w : Om) (hw : w ^ 2 = f.coeff (2 * g + 2))
    (u v : F) (hu : u * C.x = 1) (hv : v * C.x ^ (g + 1) = C.y)
    (P : Om[X][X]) (hP : eval₂ (aeval u).toRingHom v P = 0) :
    eval₂ (evalRingHom 0) w P = 0 := by
  have hx0 := curve_coord_x_ne_zero C
  have hu' : u = C.x⁻¹ := eq_inv_of_mul_eq_one_left hu
  have hu0 : u ≠ 0 := by rw [hu']; exact inv_ne_zero hx0
  have hfd : f.natDegree ≤ 2 * g + 2 := by rcases hs.2.2.2 with h | h <;> omega
  have hvf : v ^ 2 = aeval u (reflect (2 * g + 2) f) := by
    let : Invertible C.x := invertibleOfNonzero hx0
    have h := eval₂_reflect_mul_pow (algebraMap Om F) C.x (2 * g + 2) f hfd
    rw [invOf_eq_inv, ← aeval_def, ← aeval_def, ← C.eq, ← hu'] at h
    have hxn : C.x ^ (2 * g + 2) ≠ 0 := pow_ne_zero _ hx0
    have h2 : v ^ 2 * C.x ^ (2 * g + 2) = C.y ^ 2 := by rw [← hv]; ring
    exact (mul_right_cancel₀ hxn (h.trans h2.symm)).symm
  set q : Om[X][X] := X ^ 2 - Polynomial.C (reflect (2 * g + 2) f) with hq
  have hqm : q.Monic := monic_X_pow_sub_C _ two_ne_zero
  have hqd : q.natDegree = 2 := by rw [hq]; exact natDegree_X_pow_sub_C
  have hq1 : q ≠ 1 := by
    intro h
    have := congrArg natDegree h
    rw [hqd] at this
    simp at this
  have hdeg : (P %ₘ q).natDegree ≤ 1 := by
    have := natDegree_modByMonic_lt P hqm hq1
    rw [hqd] at this
    omega
  set c1 := (P %ₘ q).coeff 1
  set c0 := (P %ₘ q).coeff 0
  have hr : P %ₘ q = Polynomial.C c1 * X + Polynomial.C c0 := eq_X_add_C_of_natDegree_le_one hdeg
  have hdec := modByMonic_add_div P q
  rw [hr] at hdec
  have hqy : eval₂ (aeval u).toRingHom v q = 0 := by
    rw [hq, eval₂_sub, eval₂_X_pow, eval₂_C, hvf]
    exact sub_self _
  have hqab : eval₂ (evalRingHom 0) w q = 0 := by
    rw [hq, eval₂_sub, eval₂_X_pow, eval₂_C, coe_evalRingHom, ← coeff_zero_eq_eval_zero,
      coeff_reflect, revAt_zero, ← hw, sub_self]
  have h0 : aeval u c1 * v + aeval u c0 = 0 := by
    have := congrArg (eval₂ (aeval u).toRingHom v) hdec
    rw [hP, eval₂_add, eval₂_mul, hqy, zero_mul, add_zero, eval₂_add, eval₂_mul, eval₂_C,
      eval₂_C, eval₂_X] at this
    exact this
  set N := c1.natDegree + c0.natDegree
  have e1 := aeval_inv_eq_aeval_reflect_mul C.x hx0 N c1 (by omega)
  have e0 := aeval_inv_eq_aeval_reflect_mul C.x hx0 N c0 (by omega)
  rw [← hu'] at e1 e0
  have huN : u ^ N * C.x ^ N = 1 := by rw [← mul_pow, hu, one_pow]
  have hc1 : c1 = 0 := by
    by_contra hc
    have hr1 : reflect N c1 ≠ 0 := fun h => hc (reflect_eq_zero_iff.1 h)
    refine aeval_mul_y_add_aeval_ne_zero C hs (reflect N c1) (reflect N c0 * X ^ (g + 1)) hr1 ?_
    rw [map_mul, map_pow, aeval_X]
    linear_combination C.x ^ (g + 1) * C.x ^ N * h0 - C.x ^ (g + 1) * C.x ^ N * v * e1 -
      C.x ^ (g + 1) * C.x ^ N * e0 -
      C.x ^ (g + 1) * (aeval C.x (reflect N c1) * v + aeval C.x (reflect N c0)) * huN -
      aeval C.x (reflect N c1) * hv
  have hc0 : c0 = 0 := by
    rw [hc1, map_zero, zero_mul, zero_add, e0] at h0
    have hB : aeval C.x (reflect N c0) = 0 := by
      rcases mul_eq_zero.1 h0 with h | h
      · exact h
      · exact absurd (pow_eq_zero_iff'.1 h).1 hu0
    by_contra hc
    exact C.tr ⟨_, fun h => hc (reflect_eq_zero_iff.1 h), hB⟩
  rw [← hdec, hc1, hc0]
  simp [hqab]

theorem s4PlaceS2_proof : SmoothPointAtInfinityHasPlace.{u} := by
  intro Om F _ _ _ f g C hs w hw
  have hx0 := curve_coord_x_ne_zero C
  let ev : Om[X][X] →+* F := eval₂RingHom (aeval C.x⁻¹).toRingHom (C.y / C.x ^ (g + 1))
  let φ : Om[X][X] →+* Om := eval₂RingHom (evalRingHom 0) w
  let p1 : Om[X][X] := Polynomial.C X
  let p2 : Om[X][X] := X - Polynomial.C (Polynomial.C w)
  let J : Ideal Om[X][X] := Ideal.span {p1, p2}
  have hJ : J ≤ RingHom.ker φ := by
    rw [Ideal.span_le]
    intro p hp
    rcases hp with rfl | rfl <;> simp [φ, p1, p2, RingHom.mem_ker]
  let I : Ideal ev.range := Ideal.map ev.rangeRestrict J
  have hI : I ≠ ⊤ := by
    intro h
    have h1 : (1 : ev.range) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨P, hPJ, hP⟩ := (Ideal.mem_map_iff_of_surjective _ ev.rangeRestrict_surjective).1 h1
    have hP' : ev P = 1 := congrArg Subtype.val hP
    have h2 : eval₂ (aeval C.x⁻¹).toRingHom (C.y / C.x ^ (g + 1)) (P - 1) = 0 := by
      change ev (P - 1) = 0
      rw [map_sub, hP', map_one, sub_self]
    have h3 := eval_infinity_eq_zero_of_eval_coord_eq_zero C hs w hw C.x⁻¹ (C.y / C.x ^ (g + 1)) (inv_mul_cancel₀ hx0)
      (div_mul_cancel₀ _ (pow_ne_zero _ hx0)) (P - 1) h2
    have h4 : φ P = 0 := hJ hPJ
    have h5 : φ (P - 1) = 0 := h3
    rw [map_sub, h4, map_one, zero_sub, neg_eq_zero] at h5
    exact one_ne_zero h5
  obtain ⟨B, hAB, hBn⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hmem : ∀ p ∈ J, ev p ∈ B.nonunits := fun p hp =>
    hBn ⟨ev.rangeRestrict p, Ideal.mem_map_of_mem _ hp, rfl⟩
  have hx : C.x⁻¹ - algebraMap Om F 0 ∈ B.nonunits := by
    have := hmem p1 (Ideal.subset_span (Set.mem_insert _ _))
    simpa [ev, p1] using this
  have hy : C.y / C.x ^ (g + 1) - algebraMap Om F w ∈ B.nonunits := by
    have := hmem p2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simpa [ev, p2] using this
  have hconst : ∀ c : Om, algebraMap Om F c ∈ B := fun c =>
    hAB (RingHom.mem_range.2 ⟨Polynomial.C (Polynomial.C c), by simp [ev]⟩)
  have hx0' : C.x⁻¹ - algebraMap Om F 0 ≠ 0 := by
    rw [map_zero, sub_zero]; exact inv_ne_zero hx0
  have hne : B ≠ ⊤ := by
    intro hB
    rcases B.mem_nonunits_iff_or.1 hx with h | h
    · exact hx0' h
    · exact h (hB ▸ ValuationSubring.mem_top _)
  exact ⟨⟨B, hconst, hne⟩, B.mem_nonunits_iff.1 hx, B.mem_nonunits_iff.1 hy⟩

end K
end PadicSections
