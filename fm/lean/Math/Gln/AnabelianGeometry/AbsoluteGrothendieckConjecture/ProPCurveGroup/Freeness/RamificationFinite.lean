import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.Divisors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.PlaceStabilizer.FiniteLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClassGroupTorsion.RiemannInequality.PlacesAboveFinite

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
noncomputable section

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {M : Type} [Field M] [Algebra (RatFunc k) M]
  [FiniteDimensional (RatFunc k) M] [Algebra k M] [IsScalarTower k (RatFunc k) M]
  {Ω : Type} [Field Ω] [Algebra M Ω] [IsAlgClosure M Ω]

theorem finite_setOf_poles (f : M) : {V : Place k M | f ∉ V.1}.Finite := by
  refine ((primitivePartOrderPPoint_holds (k := k) (F := M)).2.1 f).1.subset fun V hV => ?_
  rw [Function.mem_support]
  intro h0
  exact hV ((mem_iff_ord V f).2 (by rw [h0]))

omit [IsAlgClosure M Ω] in
theorem fr_pole [Algebra.IsIntegral M Ω] (θ : Ω) :
    {V : Place k M | ∃ O : ValuationSubring Ω, O.comap (algebraMap M Ω) = V.1 ∧ θ ∉ O}.Finite := by
  classical
  have hI : IsIntegral M θ := Algebra.IsIntegral.isIntegral θ
  obtain ⟨q, hq1, hq2⟩ := hI
  refine (Set.Finite.biUnion q.support.finite_toSet fun i _ => finite_setOf_poles (k := k) (q.coeff i)).subset ?_
  rintro V ⟨O, hO, h⟩
  by_contra hn
  apply h
  have hc : ∀ i, algebraMap M Ω (q.coeff i) ∈ O := fun i => by
    by_contra hi
    refine hn (Set.mem_biUnion (x := i) ?_ ?_)
    · rw [Finset.mem_coe, Polynomial.mem_support_iff]
      intro h0
      exact hi (by rw [h0, map_zero]; exact O.zero_mem)
    · show q.coeff i ∉ V.1
      rw [← hO]
      exact hi
  have hl : q.map (algebraMap M Ω) ∈ Polynomial.lifts (algebraMap O Ω) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨Q, hQ1, -, hQ2⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hq1.map _)
  have hi : IsIntegral O θ := ⟨Q, hQ2, by
    rw [← Polynomial.eval_map, hQ1, Polynomial.eval_map, hq2]⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := Ω)).1 hi
  rw [← hy]
  exact y.2

theorem fr_res [IsGalois M Ω] {O : ValuationSubring Ω} {V : Place k M} (hO : O.comap (algebraMap M Ω) = V.1)
    {z : Ω} (hz : z ∈ O) : ∃ c : k, O.valuation (z - algebraMap M Ω (algebraMap k M c)) < 1 := by
  letI : Algebra k Ω := ((algebraMap M Ω).comp (algebraMap k M)).toAlgebra
  haveI : IsScalarTower k M Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨t, ht⟩ := AbsoluteGrothendieck.ClassGroupPTorsion.C.cutex_exists_isUnif V
  obtain ⟨s, e, -, -, -, -, -, -, hres, -⟩ := stabiliser_action_finite_level (k := k) hO ht
    (FiniteGaloisIntermediateField.adjoin M {z}).toIntermediateField
  rcases ((O.valuation_le_one_iff z).2 hz).lt_or_eq with h | h
  · exact ⟨0, by rw [map_zero, map_zero, sub_zero]; exact h⟩
  · obtain ⟨c, -, hc⟩ := hres z (FiniteGaloisIntermediateField.subset_adjoin _ {z} rfl) h
    exact ⟨c, hc⟩

theorem fr_fin (N : Subgroup (Ω ≃ₐ[M] Ω)) [N.Normal] (hN : IsOpen (N : Set (Ω ≃ₐ[M] Ω))) :
    {V : Place k M | ∃ (O : ValuationSubring Ω) (δ : Ω ≃ₐ[M] Ω), O.comap (algebraMap M Ω) = V.1 ∧
      (∀ z : Ω, z ∈ O ↔ δ z ∈ O) ∧ δ ∉ N}.Finite := by
  haveI : CharZero M := charZero_of_injective_algebraMap (algebraMap k M).injective
  haveI : IsSepClosure M Ω := IsSepClosure.of_isAlgClosure_of_perfectField M Ω
  haveI : IsGalois M Ω := inferInstance
  haveI : Finite ((Ω ≃ₐ[M] Ω) ⧸ N) := N.quotient_finite_of_isOpen hN
  have hE : (IntermediateField.fixedField N).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, N.isClosed_of_isOpen hN⟩
  have hex : ∀ q : (Ω ≃ₐ[M] Ω) ⧸ N, ∃ θ : Ω, (∀ g ∈ N, g θ = θ) ∧ (q.out ∉ N → q.out θ ≠ θ) := by
    intro q
    by_cases h : q.out ∈ N
    · exact ⟨0, fun g _ => map_zero g, fun h' => absurd h h'⟩
    · replace h : ¬ ∀ x ∈ IntermediateField.fixedField N, q.out x = x := fun h' =>
        h (hE.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 h'))
      push Not at h
      obtain ⟨θ, h1, h2⟩ := h
      exact ⟨θ, (IntermediateField.mem_fixedField_iff _ _).1 h1, fun _ => h2⟩
  choose θ h1 h2 using hex
  refine (Set.finite_iUnion fun q : (Ω ≃ₐ[M] Ω) ⧸ N =>
    (fr_pole (k := k) (θ q)).union (fr_pole (k := k) (q.out (θ q) - θ q)⁻¹)).subset ?_
  rintro V ⟨O, δ, hO, hδ, hδN⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N δ
  refine Set.mem_iUnion.2 ⟨(δ : (Ω ≃ₐ[M] Ω) ⧸ N), ?_⟩
  set q : (Ω ≃ₐ[M] Ω) ⧸ N := QuotientGroup.mk δ
  have h3 : q.out ∉ N := fun h => hδN (by
    rw [hn] at h
    exact (N.mul_mem_cancel_right n.2).1 h)
  have h4 : q.out (θ q) = δ (θ q) := by rw [hn, AlgEquiv.mul_apply, h1 q n n.2]
  by_cases h5 : θ q ∈ O
  · refine Or.inr ⟨O, hO, ?_⟩
    obtain ⟨c, hc⟩ := fr_res hO h5
    have hlt : ∀ z : Ω, O.valuation (δ z) < 1 ↔ O.valuation z < 1 := fun z => by
      rw [valuation_lt_one_iff_eq_zero_or_inv_not_mem₂, valuation_lt_one_iff_eq_zero_or_inv_not_mem₂, ← map_inv₀ δ z, ← hδ z⁻¹, map_eq_zero_iff δ δ.injective]
    have h6 : O.valuation (δ (θ q) - algebraMap M Ω (algebraMap k M c)) < 1 := by
      have : δ (θ q - algebraMap M Ω (algebraMap k M c)) = δ (θ q) - algebraMap M Ω (algebraMap k M c) := by
        rw [map_sub, AlgEquiv.commutes]
      rw [← this, hlt]
      exact hc
    have h7 : O.valuation (q.out (θ q) - θ q) < 1 := by
      rw [h4, ← sub_sub_sub_cancel_right _ _ (algebraMap M Ω (algebraMap k M c))]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h6 hc)
    exact ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₂ _).1 h7).resolve_left (sub_ne_zero.2 (h2 q h3))
  · exact Or.inl ⟨O, hO, h5⟩

end
end AbsoluteGrothendieck.CurveSurfaceGroup
