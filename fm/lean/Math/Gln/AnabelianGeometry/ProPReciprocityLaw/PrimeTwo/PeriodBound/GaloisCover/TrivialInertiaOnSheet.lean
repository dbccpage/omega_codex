import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.HorizontalProjector
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.GaloisCover.LiftingInertia

set_option autoImplicit false

noncomputable section

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover.GaloisCover

open Polynomial
open scoped NNReal

variable {O A G J F : Type} [CommRing O] [CommRing A] [Group G] [MulSemiringAction G A] [Field F]
  (X : GaloisCover O A G J)

structure IsOrigin (v : Valuation ℂ ℝ≥0) (χ : A →+* ℂ) : Prop where
  two : v 2 < 1
  y_eq : ∀ i, χ (X.y i) = 0
  injective : ∀ c, χ (X.const c) = 0 → c = 0
  a_eq : ∃ c, χ X.a = χ (X.const c)
  a_lt : v (χ X.a) < 1
  const_le : ∀ c, v (χ (X.const c)) ≤ 1
  inv_le : v (χ X.inv) ≤ 1
  place : ∀ c, v (χ (X.const c)) < 1 → ∃ k : ℕ, ∃ s ∈ X.base, X.const c ^ k = 2 * s
  exists_inverse : ∀ f, (∀ τ : G, τ • f = f) → v (χ f) = 1 →
    ∃ s t, v (χ (X.const t)) < 1 ∧ χ (X.const s * f + X.const t) = 1
  unramified : ∀ ρ, IsInertial v ρ → (∀ c, ρ (χ (X.const c)) = χ (X.const c)) → ∀ f, ρ (χ f) = χ f

theorem exists_equation : ∃ P u w : O[X], ∃ d, u * P + w * P.derivative = C d ∧
    X.const d * X.inv - 1 ∈ X.fibre ∧ P.eval₂ X.const X.a ∈ X.fibre := by
  obtain ⟨P, u, w, -, e, root⟩ := X.etale
  let π := Ideal.Quotient.mk X.fibre
  have h : π.comp (X.const.comp MvPolynomial.constantCoeff) = π.comp X.poly := by
    ext i
    · simp
    · simp [show π (X.y i) = 0 from Ideal.Quotient.eq_zero_iff_mem.2 Ideal.mem_span_range_self]
  refine ⟨P.map MvPolynomial.constantCoeff, u.map MvPolynomial.constantCoeff,
    w.map MvPolynomial.constantCoeff, X.d.constantCoeff,
    by simpa using congrArg (map MvPolynomial.constantCoeff) e, Ideal.Quotient.eq.1 ?_,
    Ideal.Quotient.eq_zero_iff_mem.1 ?_⟩
  · rw [← X.mul_inv, map_mul, map_mul]
    exact congrArg (· X.d * _) h
  · rw [eval₂_map, hom_eval₂, h, ← hom_eval₂, root, map_zero]

namespace IsOrigin

variable {X} {v : Valuation ℂ ℝ≥0} {χ : A →+* ℂ} (h : X.IsOrigin v χ)
include h

theorem fibre_le : X.fibre ≤ RingHom.ker χ := Ideal.span_le.2 (Set.range_subset_iff.2 h.y_eq)

theorem mem_sup {c : O} (hc : χ X.a = χ (X.const c)) {f : A} (fixed : ∀ τ : G, τ • f = f) (zero : χ f = 0) :
    f ∈ Ideal.span {X.a - X.const c} ⊔ X.fibre := by
  set I := Ideal.span {X.a - X.const c} ⊔ X.fibre
  let π := Ideal.Quotient.mk I
  let j := π.comp X.const
  let S : Subring (A ⧸ I) :=
    { carrier := {x | ∃ s t, IsUnit (j s) ∧ j t = j s * x}
      zero_mem' := ⟨1, 0, by simp⟩
      one_mem' := ⟨1, 1, by simp⟩
      neg_mem' := fun ⟨s, t, u, e⟩ => ⟨s, -t, u, by simp [e]⟩
      add_mem' := fun ⟨s, t, u, e⟩ ⟨s', t', u', e'⟩ => ⟨s * s', t * s' + s * t', j.map_mul _ _ ▸ u.mul u',
        by simp only [map_add, map_mul, e, e']; ring⟩
      mul_mem' := fun ⟨s, t, u, e⟩ ⟨s', t', u', e'⟩ => ⟨s * s', t * t', j.map_mul _ _ ▸ u.mul u',
        by simp only [map_mul, e, e']; ring⟩ }
  have mem (f c) (m : f - X.const c ∈ I) : π f ∈ S :=
    ⟨1, c, by simp, by rw [map_one, one_mul]; exact (Ideal.Quotient.eq.2 m).symm⟩
  obtain ⟨s, t, u, e⟩ := X.fixed_mem (S.comap π) (fun c => mem _ c (by simp))
    (fun i => mem _ 0 (by rw [map_zero, sub_zero]; exact Ideal.mem_sup_right Ideal.mem_span_range_self))
    (fun _ => mem _ c (Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)))
    (fun f f' one ⟨s, t, u, e⟩ => ⟨t, s, e ▸ u.mul ((IsUnit.of_mul_eq_one _ one).map π),
      by rw [e, mul_assoc, ← map_mul, one, map_one, mul_one]⟩) fixed
  have le : I ≤ RingHom.ker χ := sup_le (by simp [hc]) h.fibre_le
  obtain rfl := h.injective t (by simpa [zero] using le ((Ideal.Quotient.eq (y := X.const s * f)).1 e))
  exact Ideal.Quotient.eq_zero_iff_mem.1 (u.mul_right_eq_zero.1 (e.symm.trans j.map_zero))

theorem map_ne_zero {S : Subring A} (base : X.base ≤ S) (fibre : ∀ f ∈ X.fibre, f ∈ S) (ψ : S →+* F)
    (two : (2 : F) = 0) (ha : ψ ⟨_, base X.primitive_mem_base⟩ = 0) {f : S} (fixed : ∀ τ : G, τ • f.1 = f)
    (one : v (χ f) = 1) : ψ f ≠ 0 := by
  set a : S := ⟨_, base X.primitive_mem_base⟩
  let j : O →+* S := X.const.codRestrict S fun c => base (X.const_mem c)
  have even (f s : S) (e : f.1 = 2 * s) : ψ f = 0 := by
    rw [show f = 2 * s from Subtype.ext e, map_mul, map_ofNat, two, zero_mul]
  have kill (f : S) (m : f.1 ∈ X.fibre) : ψ f = 0 := by
    obtain ⟨s, e⟩ : 2 ∣ f.1 := X.isUnit_two.dvd
    exact even f ⟨s, fibre s ((X.fibre.unit_mul_mem_iff_mem X.isUnit_two).1 (e ▸ m))⟩ e
  have small c (lt : v (χ (X.const c)) < 1) : ψ (j c) = 0 := by
    obtain ⟨k, s, m, e⟩ := h.place c lt
    exact eq_zero_of_pow_eq_zero ((map_pow ψ _ k).symm.trans (even _ ⟨s, base m⟩ e))
  obtain ⟨c, hc⟩ := h.a_eq
  obtain ⟨q, ne, hq⟩ : ∃ q : S, ψ q ≠ 0 ∧ (q * (a - j c)).1 ∈ X.fibre := by
    obtain ⟨P, u, w, d, e, hd, hP⟩ := X.exists_equation
    have root : P.eval c = 0 := h.injective _ (by
      rw [← eval₂_at_apply, hom_eval₂, ← hc, ← hom_eval₂]
      exact h.fibre_le hP)
    obtain rfl : w.eval c * P.derivative.eval c = d := by simpa [root] using congrArg (eval c) e
    obtain ⟨k, hk⟩ := (P.map j).binomExpansion (j c) (a - j c)
    simp only [add_sub_cancel, derivative_map, eval_map, eval₂_at_apply, root, map_zero] at hk
    refine ⟨j (P.derivative.eval c) + k * (a - j c), fun zero => ?_, ?_⟩
    · simp only [map_add, map_mul, map_sub, ha, small c (hc ▸ h.a_lt), sub_self, mul_zero, add_zero] at zero
      simpa [zero] using kill (j (w.eval c * P.derivative.eval c) * (⟨_, base X.inv_mem⟩ : S) - 1) hd
    · rwa [show _ * (a - j c) = P.eval₂ j a by rw [hk]; ring, ← S.subtype_apply, hom_eval₂]
  obtain ⟨s, t, lt, e⟩ := h.exists_inverse f fixed one
  obtain ⟨x, r, hr, e⟩ := Ideal.mem_span_singleton_sup.1 (h.mem_sup hc (f := X.const s * f + X.const t - 1)
    (fun τ => by simp [smul_sub, fixed, X.smul_base τ (X.const_mem _)]) (by rw [map_sub, e]; simp))
  have zero := kill (q * (j s * f + j t - 1)) (by
    change q * (X.const s * f + X.const t - 1) ∈ _
    rw [← e, mul_add, mul_left_comm]
    exact add_mem (X.fibre.mul_mem_left x hq) (X.fibre.mul_mem_left _ hr))
  intro hf
  simp [hf, small t lt, ne] at zero

theorem eq_one [Fintype G] [Finite J] [Countable A] [Algebra.IsAlgebraic ℤ O] (T : X.Taylor)
    (φ : X.normalisation →+* F) (two : (2 : F) = 0) (ha : φ ⟨_, X.base_le_normalisation X.primitive_mem_base⟩ = 0) (σ : G)
    (inert : ∀ f : X.normalisation, φ ⟨_, X.smul_mem σ f.2⟩ = φ f) : σ = 1 := by
  obtain ⟨F', _, ψ, two, ha, inert⟩ := T.exists_point φ two ha σ inert
  let S := T.horizontal.integers
  let point (τ : G) := χ.comp (MulSemiringAction.toRingHom G A τ)
  have le (τ : G) (f) (hf : f ∈ S) : v (χ (τ • f)) ≤ 1 := by
    obtain ⟨s, m, e⟩ := T.exists_map_eq χ h.y_eq (T.smul_mem_integers τ hf)
    exact e ▸ X.normalisation_le (isIntegrallyClosedIn_integer (v.comap χ)) (X.base_le_iff.2
      ⟨h.const_le, fun i => by simp [Valuation.mem_integer_iff, h.y_eq], h.a_lt.le, h.inv_le⟩) m
  obtain ⟨τ, -, hτ⟩ := (Ideal.subset_union_prime (s := .univ) (I := RingHom.ker ψ)
    (f := fun τ => centre (v.comap ((point τ).comp S.subtype)) fun f => le τ f f.2) 1 1
    fun _ _ _ _ => isPrime_valuation_centre _ _).1 fun f (zero : ψ f = 0) => by
      by_contra none
      refine h.map_ne_zero (X.base_le_normalisation.trans T.le_integers) (fun _ => T.mem_integers_of_mem_fibre) ψ two ha
        (f := ∏ τ : G, ⟨_, T.smul_mem_integers τ f.2⟩) (fun τ => ?_) ?_ ?_
      · simpa using Finset.smul_prod_perm f.1 τ
      · rw [SubmonoidClass.coe_finsetProd, map_prod, map_prod]
        exact Finset.prod_eq_one fun τ m => (le τ f f.2).eq_of_not_lt fun lt => none (Set.mem_biUnion m lt)
      · exact (map_prod _ _ _).trans (Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa using zero))
  obtain ⟨ρ, hρ, e⟩ := exists_isInertial v h.two X.isUnit_two (point τ)
    ((point τ).comp (MulSemiringAction.toRingHom G A σ)) (fun _ => X.isAlgebraic χ h.y_eq _) fun f hf => by
      rw [RingHom.comp_apply, ← map_sub]
      exact map_sub_self_lt_one (v.comap (point τ)) (T.horizontal.isIntegrallyClosedIn X.isIntegrallyClosedIn)
        (le τ) (by rw [Valuation.comap_apply, map_ofNat (point τ)]; exact h.two) X.isUnit_two
        (fun _ => T.mem_integers_of_mem_fibre) (X.exists_aeval_mem f) hf _ fun s m => hτ (inert ⟨s, m⟩)
  refine X.free (point τ) σ fun f => (e f).symm.trans (h.unramified ρ hρ (fun c => ?_) _)
  simpa [point, X.smul_base _ (X.const_mem c)] using e (X.const c)

end IsOrigin

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc.Cover.GaloisCover
