import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.Inertia.FiniteLevel
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.PowerCriterion

namespace AbsoluteGrothendieck.PuncturedLineInertia.In
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.L0 AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CrossedProductTowers.LN
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem finite_poles_ratFunc (f : RatFunc (Qb p)) : {d : Option (Qb p) | ∃ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O d ∧
    algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) f ∉ O}.Finite := by
  by_cases hf : f = 0
  · refine Set.finite_empty.subset ?_
    rintro d ⟨O, -, h⟩
    exact h (by rw [hf, map_zero]; exact O.zero_mem)
  refine (finsum_lineOrd_eq_zero p hf).1.subset ?_
  rintro d ⟨O, hO, h⟩ h0
  apply h
  rw [← O.valuation_le_one_iff, valuation_algebraMap_eq_uniformizer_pow p hO hf, show lineOrd p d f = 0 from h0, zpow_zero]

theorem in_pole (θ : RatFuncAlgClosure p) :
    {d : Option (Qb p) | ∃ O : ValuationSubring (RatFuncAlgClosure p), IsPlaceOverPoint₃ p O d ∧ θ ∉ O}.Finite := by
  classical
  have hI : IsIntegral (RatFunc (Qb p)) θ := Algebra.IsIntegral.isIntegral θ
  obtain ⟨q, hq1, hq2⟩ := hI
  refine (Set.Finite.biUnion q.support.finite_toSet fun i _ => finite_poles_ratFunc p (q.coeff i)).subset ?_
  rintro d ⟨O, hO, h⟩
  by_contra hn
  apply h
  have hc : ∀ i, algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p) (q.coeff i) ∈ O := fun i => by
    by_contra hi
    refine hn (Set.mem_biUnion (x := i) ?_ ⟨O, hO, hi⟩)
    rw [Finset.mem_coe, Polynomial.mem_support_iff]
    intro h0
    exact hi (by rw [h0, map_zero]; exact O.zero_mem)
  have hl : q.map (algebraMap (RatFunc (Qb p)) (RatFuncAlgClosure p)) ∈ Polynomial.lifts (algebraMap O (RatFuncAlgClosure p)) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_map]
    exact ⟨⟨_, hc i⟩, rfl⟩
  obtain ⟨Q, hQ1, -, hQ2⟩ := Polynomial.lifts_and_degree_eq_and_monic hl (hq1.map _)
  have hi : IsIntegral O θ := ⟨Q, hQ2, by
    rw [← Polynomial.eval_map, hQ1, Polynomial.eval_map, hq2]⟩
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := O) (K := RatFuncAlgClosure p)).1 hi
  rw [← hy]
  exact y.2

theorem in_fin : Fin_Cut p := by
  intro N _ hN
  haveI : Finite (RatFuncAbsGaloisGroup p ⧸ N) := N.quotient_finite_of_isOpen hN
  have hE : (IntermediateField.fixedField N).fixingSubgroup = N :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨N, N.isClosed_of_isOpen hN⟩
  have hex : ∀ q : RatFuncAbsGaloisGroup p ⧸ N, ∃ θ : RatFuncAlgClosure p, (∀ g ∈ N, g θ = θ) ∧ (q.out ∉ N → q.out θ ≠ θ) := by
    intro q
    by_cases h : q.out ∈ N
    · exact ⟨0, fun g _ => map_zero g, fun h' => absurd h h'⟩
    · replace h : ¬ ∀ x ∈ IntermediateField.fixedField N, q.out x = x := fun h' =>
        h (hE.le ((IntermediateField.mem_fixingSubgroup_iff _ _).2 h'))
      push Not at h
      obtain ⟨θ, h1, h2⟩ := h
      exact ⟨θ, (IntermediateField.mem_fixedField_iff _ _).1 h1, fun _ => h2⟩
  choose θ h1 h2 using hex
  refine (Set.finite_iUnion fun q : RatFuncAbsGaloisGroup p ⧸ N =>
    (in_pole p (θ q)).union (in_pole p (q.out (θ q) - θ q)⁻¹)).subset ?_
  rintro d ⟨O, δ, hO, hδ, hδN⟩
  obtain ⟨n, hn⟩ := QuotientGroup.mk_out_eq_mul N δ
  refine Set.mem_iUnion.2 ⟨(δ : RatFuncAbsGaloisGroup p ⧸ N), ?_⟩
  set q : RatFuncAbsGaloisGroup p ⧸ N := QuotientGroup.mk δ
  have h3 : q.out ∉ N := fun h => hδN (by
    rw [hn] at h
    exact (N.mul_mem_cancel_right n.2).1 h)
  have h4 : q.out (θ q) = δ (θ q) := by rw [hn, AlgEquiv.mul_apply, h1 q n n.2]
  by_cases h5 : θ q ∈ O
  · refine Or.inr ⟨O, hO, ?_⟩
    obtain ⟨c, hc⟩ := in_res p hO h5
    have h6 := congruentToConstant_map (algebraMap_const_mem_of_over p hO) (show stabilisesValuationRing O δ from hδ) hc
    have h7 : O.valuation (q.out (θ q) - θ q) < 1 := by
      rw [h4, ← sub_sub_sub_cancel_right _ _ (algebraMap (Qb p) (RatFuncAlgClosure p) c)]
      exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h6 hc)
    exact ((valuation_lt_one_iff_eq_zero_or_inv_not_mem₂ _).1 h7).resolve_left (sub_ne_zero.2 (h2 q h3))
  · exact Or.inl ⟨O, hO, h5⟩

end
end AbsoluteGrothendieck.PuncturedLineInertia.In
