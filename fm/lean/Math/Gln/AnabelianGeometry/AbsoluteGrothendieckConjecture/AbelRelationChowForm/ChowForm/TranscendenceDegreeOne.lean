import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Polynomial.UniqueFactorization

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
open Polynomial
noncomputable section
variable {K A : Type} [Field K] [CommRing A] [IsDomain A] [Algebra K A]

theorem isAlgebraic_adjoin_of_trdeg_le_one (hA : Algebra.trdeg K A ≤ 1) (r : A) (hr : Transcendental K r) (s : A) :
    IsAlgebraic (Algebra.adjoin K (Set.range fun _ : Unit => r)) s := by
  have h1 : AlgebraicIndependent K (fun _ : Unit => r) :=
    (algebraicIndependent_unique_type_iff).mpr hr
  have h2 := h1.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hA)
  exact h2.isAlgebraic.isAlgebraic s

theorem exists_relation_of_trdeg_le_one (hA : Algebra.trdeg K A ≤ 1) (r : A) (hr : Transcendental K r) (s : A) :
    ∃ Q : K[X][X], Q ≠ 0 ∧ eval₂ (aeval r : K[X] →ₐ[K] A).toRingHom s Q = 0 := by
  obtain ⟨Q0, h0, h1⟩ := isAlgebraic_adjoin_of_trdeg_le_one hA r hr s
  let π : K[X] →ₐ[K] Algebra.adjoin K (Set.range fun _ : Unit => r) :=
    (aeval r : K[X] →ₐ[K] A).codRestrict _ (fun f => by
      rw [Set.range_const, Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨f, rfl⟩)
  have hπ : Function.Surjective π.toRingHom := by
    rintro ⟨x, hx⟩
    have hx' := hx
    rw [Set.range_const, Algebra.adjoin_singleton_eq_range_aeval] at hx'
    obtain ⟨f, hf⟩ := hx'
    exact ⟨f, Subtype.ext hf⟩
  obtain ⟨Q, rfl⟩ := Polynomial.map_surjective _ hπ Q0
  refine ⟨Q, fun h => h0 (by rw [h, Polynomial.map_zero]), ?_⟩
  rw [aeval_def, eval₂_map] at h1
  exact h1

theorem injective_of_trdeg_le_one (hA : Algebra.trdeg K A ≤ 1) {Ω : Type} [Field Ω] [Algebra K Ω] (φ : A →ₐ[K] Ω) (r : A)
    (hr : Transcendental K (φ r)) : Function.Injective φ := by
  have hr' : Transcendental K r := fun h => hr (h.algHom φ)
  rw [injective_iff_map_eq_zero]
  intro s hs
  by_contra hs0
  have h := Ideal.comap_ne_bot_of_algebraic_mem (I := RingHom.ker φ) hs0 hs (isAlgebraic_adjoin_of_trdeg_le_one hA r hr' s)
  obtain ⟨⟨x, hx⟩, hxI, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have hx' := hx
  rw [Set.range_const, Algebra.adjoin_singleton_eq_range_aeval] at hx'
  obtain ⟨f, rfl⟩ := hx'
  have h2 : φ (aeval r f) = 0 := hxI
  rw [← aeval_algHom_apply] at h2
  have : f = 0 := by by_contra hf; exact hr ⟨f, hf, h2⟩
  subst this
  exact hx0 (Subtype.ext (map_zero _))

theorem exists_poly_vanishing_of_trdeg_le_one (hA : Algebra.trdeg K A ≤ 1) (l : A) (hl : l ≠ 0) (s : A) :
    ∃ P : K[X], P ≠ 0 ∧ ∀ φ : A →ₐ[K] K, φ l = 0 → P.eval (φ s) = 0 := by
  by_cases hr : IsAlgebraic K l
  · obtain ⟨q, hq0, hq⟩ := hr.exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hl)
    refine ⟨1, one_ne_zero, fun φ h => absurd ?_ hq0⟩
    have := congrArg φ hq
    rw [← aeval_algHom_apply, h, map_zero] at this
    simpa [coeff_zero_eq_eval_zero] using this
  · obtain ⟨Q, hQ0, hQ⟩ := exists_relation_of_trdeg_le_one hA l hr s
    have hu : ¬ IsUnit (C X : K[X][X]) := by rw [isUnit_C]; exact not_isUnit_X
    obtain ⟨k, a, ha, rfl⟩ := WfDvdMonoid.max_power_factor' hQ0 hu
    rw [eval₂_mul, eval₂_pow, eval₂_C] at hQ
    have hl' : (aeval l : K[X] →ₐ[K] A).toRingHom X = l := by simp
    rw [hl'] at hQ
    have hQ' := (mul_eq_zero.mp hQ).resolve_left (pow_ne_zero _ hl)
    refine ⟨a.map (evalRingHom 0), fun h => ha ?_, fun φ h => ?_⟩
    · rw [C_dvd_iff_dvd_coeff]
      intro i
      have := congrArg (coeff · i) h
      simp only [coeff_map, coe_evalRingHom, coeff_zero] at this
      rw [X_dvd_iff, coeff_zero_eq_eval_zero, this]
    · have := congrArg φ.toRingHom hQ'
      rw [hom_eval₂, map_zero] at this
      rw [eval_map]
      convert this using 2
      · ext <;> simp [h]

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.ChowForm
