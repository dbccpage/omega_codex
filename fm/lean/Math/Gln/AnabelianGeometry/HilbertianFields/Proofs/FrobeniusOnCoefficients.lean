import Mathlib
set_option autoImplicit false

namespace HilbertianFields.HilbertianProofs.PinkSmallerDefectVanishing
open Polynomial Filter

theorem eval_map_iterateFrobenius_pow {A B : Type} [CommRing A] [CommRing B] (p e : ℕ) [ExpChar A p] [ExpChar B p] (φ : A →+* B) (h : A[X]) (y : B) :
    (h.map (iterateFrobenius A p e)).eval₂ φ (y ^ p ^ e) = (h.eval₂ φ y) ^ p ^ e := by
  have h1 : φ.comp (iterateFrobenius A p e) = (iterateFrobenius B p e).comp φ :=
    RingHom.ext fun x => map_pow φ x _
  rw [eval₂_map, h1]
  exact (hom_eval₂ h φ (iterateFrobenius B p e) y).symm

theorem exists_isRoot_of_isRoot_map_iterateFrobenius {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] (p e : ℕ) [ExpChar R p] {h : R[X]} (hm : h.Monic)
    (hs : (h.map (algebraMap R (FractionRing R))).Separable) {z : R} (hz : (h.map (iterateFrobenius R p e)).IsRoot z) :
    ∃ y, h.IsRoot y := by
  let F := FractionRing R
  let Ω := AlgebraicClosure F
  have i1 : ExpChar F p := expChar_of_injective_algebraMap (IsFractionRing.injective R F) p
  have i2 : ExpChar Ω p := expChar_of_injective_algebraMap (algebraMap F Ω).injective p
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap R Ω z) (expChar_pow_pos R p e)
  have h1 : aeval y h = 0 := by
    have := eval_map_iterateFrobenius_pow p e (algebraMap R Ω) h y
    rw [hy, eval₂_at_apply, hz.eq_zero, map_zero] at this
    exact eq_zero_of_pow_eq_zero this.symm
  have h2 : y ∈ separableClosure F Ω ⊓ perfectClosure F Ω :=
    ⟨mem_separableClosure_iff.2 (hs.of_dvd (minpoly.dvd F y (by rw [aeval_map_algebraMap]; exact h1))),
      (mem_perfectClosure_iff_pow_mem p).2 ⟨e, algebraMap R F z, by rw [hy, ← IsScalarTower.algebraMap_apply]⟩⟩
  rw [separableClosure_inf_perfectClosure] at h2
  obtain ⟨w, rfl⟩ := IntermediateField.mem_bot.1 h2
  rw [aeval_algebraMap_apply, map_eq_zero] at h1
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 (show IsIntegral R w from ⟨h, hm, h1⟩)
  rw [aeval_algebraMap_apply, map_eq_zero_iff _ (IsFractionRing.injective R F), coe_aeval_eq_eval] at h1
  exact ⟨y, h1⟩

variable {K M : Type} [Field K] [Field M] [Algebra K M] [IsPurelyInseparable K M] (p : ℕ) [ExpChar M p]

theorem eventually_pow_mem_range_mapRingHom [ExpChar K p] (u : M[X]) : ∀ᶠ e in atTop, u ^ p ^ e ∈ (mapRingHom (algebraMap K M)).range := by
  induction u using Polynomial.induction_on' with
  | add u v hu hv =>
    refine (hu.and hv).mono fun e h => ?_
    rw [add_pow_expChar_pow]
    exact add_mem h.1 h.2
  | monomial n c =>
    obtain ⟨e, b, hb⟩ := IsPurelyInseparable.pow_mem K p c
    refine (eventually_ge_atTop e).mono fun e' he => ?_
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    rw [pow_add, pow_mul]
    refine pow_mem (RingHom.mem_range.2 ⟨monomial (n * p ^ e) b, ?_⟩) _
    rw [coe_mapRingHom, Polynomial.map_monomial, monomial_pow, hb]

theorem exists_map_eq_map_iterateFrobenius [ExpChar K p] (h : M[X][X]) : ∃ (e : ℕ) (h' : K[X][X]),
    h'.map (mapRingHom (algebraMap K M)) = h.map (iterateFrobenius M[X] p e) := by
  obtain ⟨e, he⟩ := ((eventually_all_finset h.support).2 fun i _ => eventually_pow_mem_range_mapRingHom (K := K) p (h.coeff i)).exists
  refine ⟨e, (mem_lifts _).1 ((lifts_iff_coeff_lifts _).2 fun i => ?_)⟩
  rw [coeff_map]
  by_cases c : i ∈ h.support
  · exact he i c
  · rw [notMem_support_iff.1 c, map_zero]
    exact ⟨0, map_zero _⟩

theorem exists_root_of_root_purelyInseparable {e : ℕ} {h : M[X][X]} {h' : K[X][X]}
    (hh : h'.map (mapRingHom (algebraMap K M)) = h.map (iterateFrobenius M[X] p e)) {a : K}
    (hs : (h'.map (evalRingHom a)).Separable) {x : M} (hx : h.evalEval (algebraMap K M a) x = 0) :
    ∃ x', h'.evalEval a x' = 0 := by
  have h0 : (algebraMap K M).comp (evalRingHom a) =
      (evalRingHom (algebraMap K M a)).comp (mapRingHom (algebraMap K M)) := by
    ext <;> simp
  have h1 : aeval (x ^ p ^ e) (h'.map (evalRingHom a)) = 0 := by
    rw [aeval_def, eval₂_map, h0, ← eval₂_map, hh, eval_map_iterateFrobenius_pow, eval₂_evalRingHom, hx, zero_pow (expChar_pow_pos M p e).ne']
  obtain ⟨x', hx'⟩ := IsPurelyInseparable.inseparable K (x ^ p ^ e) (hs.of_dvd (minpoly.dvd K _ h1))
  rw [← hx', aeval_algebraMap_apply, map_eq_zero, coe_aeval_eq_eval, map_evalRingHom_eval] at h1
  exact ⟨x', h1⟩
end HilbertianFields.HilbertianProofs.PinkSmallerDefectVanishing
