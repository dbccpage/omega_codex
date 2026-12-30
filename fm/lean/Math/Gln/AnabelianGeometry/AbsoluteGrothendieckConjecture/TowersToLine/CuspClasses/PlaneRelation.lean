import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.FunctionFields.PlaneRelationStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.ResidueSum
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspClasses.LimitPlace

namespace AbsoluteGrothendieck.TowerFormsPoints.KY
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable (E : Type) [Field E] [CharZero E] [IsAlgClosed E] (M' : Type) [Field M'] [Algebra (RatFunc E) M']
  [FiniteDimensional (RatFunc E) M'] [Algebra E M'] [IsScalarTower E (RatFunc E) M']
open Polynomial
open scoped IntermediateField

theorem placeOverPointOfRelation_holds : FunctionFieldLemmas.PlaceOverPointOfRelation E M' := by
  classical
  intro h ψ G hh hG h0 η r hr
  have hinj : Function.Injective (aeval h : E[X] →ₐ[E] M') := transcendental_iff_injective.mp hh
  letI : Algebra E[X] M' := (aeval h : E[X] →ₐ[E] M').toRingHom.toAlgebra
  haveI : FaithfulSMul E[X] M' := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  letI : Algebra (FractionRing E[X]) M' := FractionRing.liftAlgebra _ _
  have hd : G.natDegree ≠ 0 := fun h1 => by
    rw [eq_C_of_natDegree_eq_zero h1, eval₂_C] at h0
    rw [eq_C_of_natDegree_eq_zero h1, hinj (h0.trans (map_zero _).symm), C_0] at hG
    exact not_irreducible_zero hG
  have hp := hG.isPrimitive hd
  have hG' := (hp.irreducible_iff_irreducible_map_fraction_map (K := FractionRing E[X])).mp hG
  let ev : E[X][X] →+* M' := eval₂RingHom (aeval h : E[X] →ₐ[E] M').toRingHom ψ
  let ev' : E[X][X] →+* E := eval₂RingHom (evalRingHom η) r
  have hev : ∀ Q : E[X][X], aeval ψ (Q.map (algebraMap E[X] (FractionRing E[X]))) = ev Q := fun Q =>
    aeval_map_algebraMap _ ψ Q
  have hker : RingHom.ker ev ≤ RingHom.ker ev' := fun Q hQ => by
    by_cases hQ0 : Q = 0
    · rw [hQ0]; exact zero_mem _
    have h1 : ev Q.primPart = 0 := by
      have h2 : ev Q = 0 := hQ
      rw [Q.eq_C_content_mul_primPart, map_mul] at h2
      refine (mul_eq_zero.mp h2).resolve_left fun h3 => hQ0 (content_eq_zero_iff.mp (hinj ?_))
      rw [map_zero, ← h3]
      exact (eval₂_C _ _).symm
    have h4 : G ∣ Q.primPart := by
      refine hp.dvd_of_fraction_map_dvd_fraction_map (K := FractionRing E[X]) ?_
      have h5 := minpoly.dvd (FractionRing E[X]) ψ ((hev G).trans h0)
      have h6 : IsIntegral (FractionRing E[X]) ψ := (IsAlgebraic.isIntegral ⟨_, hG'.ne_zero, (hev G).trans h0⟩)
      exact ((minpoly.irreducible h6).associated_of_dvd hG' h5).symm.dvd.trans (minpoly.dvd _ ψ ((hev _).trans h1))
    obtain ⟨u, hu⟩ := h4.trans Q.primPart_dvd
    change ev' Q = 0
    rw [hu, map_mul, show ev' G = 0 from hr, zero_mul]
  have hI : (RingHom.ker ev').map ev.rangeRestrict ≠ ⊤ := fun h1 => by
    have h2 := Ideal.comap_map_of_surjective ev.rangeRestrict ev.rangeRestrict_surjective (RingHom.ker ev')
    rw [h1, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, RingHom.ker_rangeRestrict, sup_eq_left.mpr hker] at h2
    exact RingHom.ker_ne_top ev' h2.symm
  obtain ⟨B, hB1, hB2⟩ := Ideal.image_subset_nonunits_valuationSubring _ hI
  have hv : ∀ Q, ev' Q = 0 → B.valuation (ev Q) < 1 := fun Q hQ =>
    B.mem_nonunits_iff.mp (hB2 ⟨ev.rangeRestrict Q, Ideal.mem_map_of_mem _ hQ, rfl⟩)
  have h1 := hv (C (X - C η)) (by simp [ev'])
  have h2 := hv (X - C (C r)) (by simp [ev'])
  have e1 : ev (C (X - C η)) = h - algebraMap E M' η := by simp [ev]
  have e2 : ev (X - C (C r)) = ψ - algebraMap E M' r := by simp [ev]
  rw [e1] at h1
  rw [e2] at h2
  refine ⟨⟨B, fun c => hB1 ⟨C (C c), by simp [ev]⟩, fun h3 => ?_⟩, h1, h2⟩
  rcases (valuation_lt_one_iff_eq_zero_or_inv_notMem₅ B _).mp h1 with h4 | h4
  · exact hh (sub_eq_zero.mp h4 ▸ isAlgebraic_algebraMap η)
  · exact h4 (h3 ▸ trivial)

theorem irreducibleRelationAtPole_holds : FunctionFieldLemmas.IrreducibleRelationAtPole E M' := by
  classical
  intro P h ψ h1 h0 hψ
  have hc : ∀ c : E, P.1.valuation (algebraMap E M' c) ≤ 1 := fun c => (P.1.valuation_le_one_iff _).mpr (P.2.1 c)
  have hq : ∀ q : E[X], P.1.valuation (aeval h q - algebraMap E M' (q.eval 0)) < 1 := fun q => by
    induction q using Polynomial.induction_on with
    | C a => simp
    | add a b ha hb =>
      rw [map_add, eval_add, map_add, add_sub_add_comm]
      exact Valuation.map_add_lt _ ha hb
    | monomial n a _ =>
      simp only [map_mul, aeval_C, map_pow, aeval_X, eval_mul, eval_pow, eval_X, zero_pow (Nat.succ_ne_zero n),
        mul_zero, map_zero, sub_zero]
      exact mul_lt_one_of_nonneg_of_lt_one_right (hc a) zero_le' (pow_lt_one₀ zero_le' h1 (Nat.succ_ne_zero n))
  have hh : Transcendental E h := fun ha => by
    obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one E h
      (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible ha.isIntegral))
    exact h1.ne (valuation_eq_one_of_sub_const_lt_one P (c := c) (fun h2 => h0 (by rw [h2, map_zero])) (by simp))
  let ev : E[X][X] →+* M' := eval₂RingHom (aeval h : E[X] →ₐ[E] M').toRingHom ψ
  have hker : RingHom.ker ev ≠ ⊥ := by
    haveI := (FunctionFieldAdelesRiemannRoch.poleDivisorDegree_holds E M' h hh).1
    have h2 : IsAlgebraic (Algebra.adjoin E {h}) ψ :=
      IntermediateField.isAlgebraic_adjoin_iff.mp (Algebra.IsAlgebraic.isAlgebraic (R := E⟮h⟯) ψ)
    obtain ⟨q, q0, q1⟩ := h2
    let e := Polynomial.algEquivOfTranscendental E h hh
    refine (Submodule.ne_bot_iff _).mpr ⟨q.map e.symm.toRingEquiv.toRingHom, ?_,
      (Polynomial.map_ne_zero_iff e.symm.injective).mpr q0⟩
    change eval₂ _ ψ _ = 0
    rw [eval₂_map, ← q1, aeval_def]
    congr 1
    refine RingHom.ext fun a => ?_
    obtain ⟨b, rfl⟩ := e.surjective a
    change aeval h (e.symm (e b)) = _
    rw [e.symm_apply_apply]
    simp [e]
  obtain ⟨G, hG1, hG2⟩ := (RingHom.ker_isPrime ev).exists_mem_prime_of_ne_bot hker
  refine ⟨G, hG2.irreducible, hG1, ?_, ?_⟩
  · by_contra hne
    have h2 : 1 < P.1.valuation ψ := lt_of_not_ge fun h3 => hψ ((P.1.valuation_le_one_iff _).mp h3)
    have h3 : G.eval₂ (aeval h : E[X] →ₐ[E] M').toRingHom ψ = 0 := hG1
    rw [eval₂_eq_sum_range, Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at h3
    have h4 := Valuation.map_sum_lt P.1.valuation (s := Finset.range G.natDegree)
      (f := fun i => (aeval h : E[X] →ₐ[E] M').toRingHom (G.coeff i) * ψ ^ i)
      (g := P.1.valuation ψ ^ G.natDegree) (pow_ne_zero _ (zero_lt_one.trans h2).ne') fun i hi => by
        rw [map_mul, map_pow]
        exact (mul_le_of_le_one_left' (valuation_le_one_of_sub_const_lt_one P (hq _))).trans_lt (pow_lt_pow_right₀ h2 (Finset.mem_range.mp hi))
    rw [h3, Valuation.map_neg, map_mul, map_pow] at h4
    have h5 : P.1.valuation ((aeval h : E[X] →ₐ[E] M').toRingHom (G.coeff G.natDegree)) = 1 := valuation_eq_one_of_sub_const_lt_one P hne (hq _)
    rw [h5, one_mul] at h4
    exact lt_irrefl _ h4
  · by_contra hcon
    push Not at hcon
    obtain ⟨u, hu⟩ : C X ∣ G := (C_dvd_iff_dvd_coeff _ _).mpr fun i => X_dvd_iff.mpr (by
      rw [coeff_zero_eq_eval_zero]; exact hcon i)
    have h2 : IsUnit u := (hG2.irreducible.isUnit_or_isUnit hu).resolve_left fun h3 => not_isUnit_X (isUnit_C.mp h3)
    have h3 : ev G = 0 := hG1
    rw [hu, map_mul] at h3
    exact mul_ne_zero (by simpa [ev] using h0) (h2.map ev).ne_zero h3
end

end
end AbsoluteGrothendieck.TowerFormsPoints.KY
