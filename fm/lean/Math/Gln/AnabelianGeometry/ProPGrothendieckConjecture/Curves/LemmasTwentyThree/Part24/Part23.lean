import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyThree.Part24.Part22

noncomputable section
namespace ProPGrothendieck.CurveTowers.W
open Polynomial ProPGrothendieck.CurveTowers.S
open scoped Pointwise
theorem one_eq_trace_or_fixes_point_or_ideal_vanishes {F E : Type} [Group F] [Field E] [MulSemiringAction F E] {U : Subgroup F} [U.Normal] [Fintype (F ⧸ U)] (S : Subring E) (J : AddSubgroup E) (JS : ∀ t ∈ J, t ∈ S) (Jm : ∀ c ∈ S, ∀ t ∈ J, c * t ∈ J)
    (st : ∀ g : F, ∀ b ∈ S, g • b ∈ S) (fx : ∀ b ∈ S, ∀ u ∈ U, u • b = b) :
    (∃ b ∈ J, ∑ q : F ⧸ U, q.out • b = 1) ∨ ∃ W : ValuationSubring E, (∀ b ∈ S, b ∈ W) ∧ ((∃ g ∉ U, ∀ b ∈ S, W.valuation (g • b - b) < 1) ∨ ∀ t ∈ J, W.valuation t < 1) := by
  let A : Subring E := S ⊓ FixedPoints.subring E F
  let I : Ideal A :=
    { carrier := {a | ∃ b ∈ J, ∑ q : F ⧸ U, q.out • b = a}
      zero_mem' := ⟨0, zero_mem _, by simp⟩
      add_mem' := fun ⟨b, m, e⟩ ⟨b', m', e'⟩ => ⟨b + b', add_mem m m', by simp [Finset.sum_add_distrib, e, e']⟩
      smul_mem' := fun c _ ⟨b, m, e⟩ => ⟨c * b, Jm _ c.2.1 _ m, by
        have : ∀ g : F, g • c.1 = c := c.2.2
        simp [this, ← Finset.mul_sum, e]⟩ }
  refine or_iff_not_imp_left.2 fun n => ?_
  obtain ⟨W, a, i⟩ := I.image_subset_nonunits_valuationSubring (fun e => n ((Ideal.eq_top_iff_one I).1 e))
  have l : ∀ b ∈ S, b ∈ W := fun b m => by
    let P : E[X] := ∏ q : F ⧸ U, (X - C (q.out • b))
    have : P ∈ lifts (algebraMap W.toSubring E) := (lifts_iff_coeff_lifts _).2 fun k => ⟨⟨_, a (x := P.coeff k) ⟨by
      rw [show P = map S.subtype (∏ q : F ⧸ U, (X - C ⟨_, st q.out b m⟩)) by simp [P, Polynomial.map_prod], coeff_map]; exact Subtype.prop _, fun g => by
      have : P.map (MulSemiringAction.toRingHom F E g) = P := by
        simp only [P, Polynomial.map_prod, Polynomial.map_sub, map_X, map_C, MulSemiringAction.toRingHom_apply, ← out_smul_smul_of_fixed (fx b m)]
        exact Equiv.prod_comp (MulAction.toPerm g) fun q : F ⧸ U => X - C (q.out • b)
      conv_rhs => rw [← this, coeff_map]
      rfl⟩⟩, rfl⟩
    obtain ⟨Q, e, -, mo⟩ := lifts_and_natDegree_eq_and_monic this (monic_prod_X_sub_C _ _)
    refine LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring ⟨Q, mo, ?_⟩
    erw [eval₂_eq_eval_map, e]
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ ((1 : F) : F ⧸ U)) (by simp only [out_mk_smul_of_fixed (fx b m)]; simp)
  let f : F ⧸ U → S →+* W := fun q => ((MulSemiringAction.toRingHom F E q.out).comp S.subtype).codRestrict W fun b => l _ (st _ _ b.2)
  let χ : F ⧸ U → S →* IsLocalRing.ResidueField W := fun q => ((IsLocalRing.residue W).comp (f q)).toMonoidHom
  have rz : ∀ b : S, b.1 ∈ J → IsLocalRing.residue W (∑ q, f q b) = 0 := fun b m => by
    have t : ∑ q : F ⧸ U, q.out • b.1 ∈ A := ⟨sum_mem fun q _ => st _ _ b.2, fun g => by
      simp only [Finset.smul_sum, ← out_smul_smul_of_fixed (fx b b.2)]
      exact Equiv.sum_comp (MulAction.toPerm g) fun q : F ⧸ U => q.out • b.1⟩
    exact (IsLocalRing.residue_eq_zero_iff _).2 (ValuationSubring.coe_mem_nonunits_iff.1 (i ⟨⟨_, t⟩, ⟨b, m, rfl⟩, by
      rw [AddSubmonoidClass.coe_finsetSum]; rfl⟩))
  refine ⟨W, l, ?_⟩
  by_cases j : χ.Injective
  · refine .inr fun t m => ?_
    have e' := Fintype.linearIndependent_iff.1 ((linearIndependent_monoidHom S _).comp χ j) (fun q => χ q ⟨t, JS t m⟩) (funext fun b => by
      have := rz (⟨t, JS t m⟩ * b) (by rw [Subring.coe_mul, mul_comm]; exact Jm _ b.2 _ m)
      simpa [χ] using this) ((1 : F) : F ⧸ U)
    have : W.valuation (((1 : F) : F ⧸ U).out • t) < 1 := (W.valuation_lt_one_iff _).1 ((IsLocalRing.residue_eq_zero_iff _).1 e')
    rwa [out_mk_smul_of_fixed (fx t (JS t m)), one_smul] at this
  · obtain ⟨q, r, e, d⟩ := Function.not_injective_iff.1 j
    refine .inl ⟨q.out * r.out⁻¹, fun m => d ?_, fun b m => ?_⟩
    · rw [← q.out_eq', ← r.out_eq', QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]; exact m
    · have e' : IsLocalRing.residue W (f q ⟨_, st r.out⁻¹ b m⟩ - f r ⟨_, st r.out⁻¹ b m⟩) = 0 := by rw [map_sub, sub_eq_zero]; exact DFunLike.congr_fun e _
      have : W.valuation (q.out • r.out⁻¹ • b - r.out • r.out⁻¹ • b) < 1 := (W.valuation_lt_one_iff _).1 ((IsLocalRing.residue_eq_zero_iff _).1 e')
      rwa [smul_inv_smul, ← mul_smul] at this
theorem nonempty_algHom_of_finiteType_isAlgClosed₂ (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [Nontrivial A] [Algebra k A] [Algebra.FiniteType k A] : Nonempty (A →ₐ[k] k) := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  exact ⟨(IsAlgClosed.lift (R := k) (S := A ⧸ m) (M := k)).comp (Ideal.Quotient.mkₐ k m)⟩
theorem isPlace_of_ne_top_of_algebraic_over_prime_field {p : ℕ} (hp : p.Prime) {k E : Type} [Field k] [IsAlgClosed k] [Field E] [Algebra k E] (hk : ∀ c : k, ∃ n ≠ 0, c ^ p ^ n = c) {W : ValuationSubring E} (o : W ≠ ⊤) : IsPlaceTrivialOnConstants k W := by
  refine ⟨o, fun x a => ?_⟩
  obtain ⟨c, rfl⟩ := minpoly.mem_range_of_degree_eq_one _ x (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible a.isIntegral))
  obtain ⟨i, i0, q⟩ := hk c
  refine (W.valuation_le_one_iff _).1 (not_lt.1 fun r => ?_)
  have := pow_lt_pow_right₀ r (Nat.one_lt_pow i0 hp.one_lt)
  rw [pow_one, ← map_pow, ← map_pow, q] at this
  exact this.false
theorem forall_ne_smul_or_of_transcendental_div {k E : Type} [Field k] [Field E] [Algebra k E] {y z : E} (t : Transcendental k (y / z)) (w : E) : (∀ c : k, y ≠ c • w) ∨ ∀ c : k, z ≠ c • w := by
  by_contra! o
  obtain ⟨⟨c, rfl⟩, c', rfl⟩ := o
  refine t ?_
  obtain rfl | w0 := eq_or_ne w 0
  · simpa using isAlgebraic_zero
  · rw [Algebra.smul_def, Algebra.smul_def, mul_div_mul_right _ _ w0, ← map_div₀]
    exact isAlgebraic_algebraMap _
end ProPGrothendieck.CurveTowers.W
