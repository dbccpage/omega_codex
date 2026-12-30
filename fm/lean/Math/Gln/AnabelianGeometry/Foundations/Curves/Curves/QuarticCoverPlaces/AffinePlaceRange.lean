import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.GeometricStatements
import Gln.AnabelianGeometry.Foundations.Curves.Curves.SectionClasses.AffinePlaceStatement


open Polynomial

namespace PadicSections
namespace K

universe u

private theorem isUnit_of_squarefree_mul_sq_eq_sq {Om : Type u} [Field Om] {f c d : Om[X]} (hf : Squarefree f)
    (hc : c ≠ 0) (h : f * c ^ 2 = d ^ 2) : IsUnit f := by
  have h1 : c ^ 2 ∣ d ^ 2 := ⟨f, by rw [← h]; ring⟩
  obtain ⟨w, rfl⟩ := (UniqueFactorizationMonoid.pow_dvd_pow_iff_dvd two_ne_zero).1 h1
  have h2 : f = w * w := by
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
    apply mul_right_cancel₀ hc2
    rw [h]; ring
  have hw : IsUnit w := hf w ⟨1, by rw [h2, mul_one]⟩
  rw [h2]; exact hw.mul hw

private theorem eval_point_eq_zero_of_eval_coord_eq_zero {Om F : Type u} [Field Om] [Field F] [Algebra Om F] {f : Om[X]}
    {g : ℕ} (C : KCurve Om F f) (hs : KSmooth f g) (a b : Om) (hab : b ^ 2 = aeval a f)
    (P : Om[X][X]) (hP : eval₂ (aeval C.x).toRingHom C.y P = 0) :
    eval₂ (evalRingHom a) b P = 0 := by
  set q : Om[X][X] := X ^ 2 - Polynomial.C f with hq
  have hqm : q.Monic := monic_X_pow_sub_C f two_ne_zero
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
  have hqy : eval₂ (aeval C.x).toRingHom C.y q = 0 := by
    simp [hq, C.eq]
  have hqab : eval₂ (evalRingHom a) b q = 0 := by
    simp [hq, hab, aeval_def, eval₂_eq_eval_map]
  have h0 : aeval C.x c1 * C.y + aeval C.x c0 = 0 := by
    have := congrArg (eval₂ (aeval C.x).toRingHom C.y) hdec
    rw [hP, eval₂_add, eval₂_mul, hqy, zero_mul, add_zero] at this
    simpa using this
  have hc1 : c1 = 0 := by
    by_contra hc
    have he : aeval C.x (f * c1 ^ 2 - c0 ^ 2) = 0 := by
      have hy : C.y * aeval C.x c1 = -aeval C.x c0 := by linear_combination h0
      have : aeval C.x f * aeval C.x c1 ^ 2 = aeval C.x c0 ^ 2 := by
        rw [← C.eq]; linear_combination (C.y * aeval C.x c1 - aeval C.x c0) * hy
      simp only [map_sub, map_mul, map_pow]; rw [this, sub_self]
    have hfc : f * c1 ^ 2 = c0 ^ 2 := by
      by_contra hne
      exact C.tr ⟨_, sub_ne_zero.2 hne, he⟩
    have hu := isUnit_of_squarefree_mul_sq_eq_sq hs.2.2.1 hc hfc
    have := natDegree_eq_zero_of_isUnit hu
    rcases hs.2.2.2 with h | h <;> omega
  have hc0 : c0 = 0 := by
    rw [hc1, map_zero, zero_mul, zero_add] at h0
    by_contra hc
    exact C.tr ⟨_, hc, h0⟩
  rw [← hdec, hc1, hc0]
  simp [hqab]

theorem s4PlaceS_proof : SmoothAffinePointHasPlace.{u} := by
  intro Om F _ _ _ f g C hs a b hab
  let ev : Om[X][X] →+* F := eval₂RingHom (aeval C.x).toRingHom C.y
  let φ : Om[X][X] →+* Om := eval₂RingHom (evalRingHom a) b
  let p1 : Om[X][X] := Polynomial.C (X - Polynomial.C a)
  let p2 : Om[X][X] := X - Polynomial.C (Polynomial.C b)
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
    have h2 : eval₂ (aeval C.x).toRingHom C.y (P - 1) = 0 := by
      change ev (P - 1) = 0
      rw [map_sub, hP', map_one, sub_self]
    have h3 := eval_point_eq_zero_of_eval_coord_eq_zero C hs a b hab (P - 1) h2
    have h4 : φ P = 0 := hJ hPJ
    have h5 : φ (P - 1) = 0 := h3
    rw [map_sub, h4, map_one, zero_sub, neg_eq_zero] at h5
    exact one_ne_zero h5
  obtain ⟨B, hAB, hBn⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  have hmem : ∀ p ∈ J, ev p ∈ B.nonunits := fun p hp =>
    hBn ⟨ev.rangeRestrict p, Ideal.mem_map_of_mem _ hp, rfl⟩
  have hx : C.x - algebraMap Om F a ∈ B.nonunits := by
    have := hmem p1 (Ideal.subset_span (Set.mem_insert _ _))
    simpa [ev, p1] using this
  have hy : C.y - algebraMap Om F b ∈ B.nonunits := by
    have := hmem p2 (Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    simpa [ev, p2] using this
  have hconst : ∀ c : Om, algebraMap Om F c ∈ B := fun c =>
    hAB (RingHom.mem_range.2 ⟨Polynomial.C (Polynomial.C c), by simp [ev]⟩)
  have hx0 : C.x - algebraMap Om F a ≠ 0 := by
    intro h0
    refine C.tr ⟨X - Polynomial.C a, X_sub_C_ne_zero a, ?_⟩
    rw [map_sub, aeval_X, aeval_C]; exact h0
  have hne : B ≠ ⊤ := by
    intro hB
    rcases B.mem_nonunits_iff_or.1 hx with h | h
    · exact hx0 h
    · exact h (hB ▸ ValuationSubring.mem_top _)
  exact ⟨⟨B, hconst, hne⟩, B.mem_nonunits_iff.1 hx, B.mem_nonunits_iff.1 hy⟩

theorem s4Range_proof : AlgebraicMemRangeAlgebraicClosure.{u} := by
  intro Om _ _ j z hz
  set A := AlgebraicClosure ℚ
  set p : A[X] := (minpoly ℚ z).map (algebraMap ℚ A)
  have hp0 : minpoly ℚ z ≠ 0 := minpoly.ne_zero hz.isIntegral
  have hcomp : j.comp (algebraMap ℚ A) = algebraMap ℚ Om := Subsingleton.elim _ _
  have hroots : p.roots.map j = (p.map j).roots :=
    roots_map_of_injective_of_card_eq_natDegree j.injective IsAlgClosed.card_roots_eq_natDegree
  have hmap : p.map j = (minpoly ℚ z).map (algebraMap ℚ Om) := by
    simp only [p, Polynomial.map_map, hcomp]
  have hz' : z ∈ (p.map j).roots := by
    rw [hmap, mem_roots_map hp0]
    exact minpoly.aeval ℚ z
  rw [← hroots, Multiset.mem_map] at hz'
  obtain ⟨r, -, hr⟩ := hz'
  exact ⟨r, hr⟩

end K
end PadicSections
