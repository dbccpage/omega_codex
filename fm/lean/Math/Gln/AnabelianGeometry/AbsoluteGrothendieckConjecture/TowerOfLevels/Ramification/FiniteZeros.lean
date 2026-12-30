import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.CentreExistence

namespace AbsoluteGrothendieck.W77.TowerRamification
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

open Polynomial

theorem ramification_zero_fin {L : Type} [Field L] [Algebra (RatFunc (Qb p)) L] [FiniteDimensional (RatFunc (Qb p)) L]
    [Algebra (Qb p) L] [IsScalarTower (Qb p) (RatFunc (Qb p)) L] {r : RatFunc (Qb p)} (hr : r ≠ 0) :
    {b : Place (Qb p) L | b.1.valuation (algebraMap (RatFunc (Qb p)) L r) < 1}.Finite := by
  classical
  refine ((finite_liesOverInfty_thm (k := Qb p) (F := L)).union
    (Set.Finite.biUnion (s := (r.num.roots.toFinset : Set (Qb p))) (Finset.finite_toSet _)
      (fun α _ => finite_liesOver_thm (k := Qb p) (F := L) (monic_X_sub_C α) (irreducible_X_sub_C α)))).subset ?_
  intro b hb
  simp only [Set.mem_ofPred_eq] at hb
  by_cases hinf : LiesOverInfty b
  · exact Or.inl hinf
  right
  have hnum0 : r.num ≠ 0 := RatFunc.num_ne_zero hr
  have hden0 : r.denom ≠ 0 := RatFunc.denom_ne_zero r
  let gH : Polynomial (Qb p) →+* L := (algebraMap (RatFunc (Qb p)) L).comp (algebraMap (Polynomial (Qb p)) (RatFunc (Qb p)))
  have hmem : ∀ q, b.1.valuation (gH q) ≤ 1 := fun q =>
    (ValuationSubring.valuation_le_one_iff _ _).2 (mem_of_not_liesOverInfty b hinf q)
  have hgne : ∀ q, q ≠ 0 → gH q ≠ 0 := by
    intro q hq
    simp only [gH, RingHom.comp_apply, ne_eq, map_eq_zero]
    exact fun h => hq (RatFunc.algebraMap_injective (Qb p) (by rw [h, map_zero]))
  have hr' : algebraMap (RatFunc (Qb p)) L r = gH r.num / gH r.denom := by
    show _ = (algebraMap (RatFunc (Qb p)) L) (algebraMap _ _ r.num) / (algebraMap (RatFunc (Qb p)) L) (algebraMap _ _ r.denom)
    rw [← map_div₀, RatFunc.num_div_denom]
  have hvd : b.1.valuation (gH r.denom) ≠ 0 := (Valuation.ne_zero_iff _).2 (hgne _ hden0)
  have hnum : b.1.valuation (gH r.num) < 1 := by
    have h1 : b.1.valuation (gH r.num) =
        b.1.valuation (algebraMap (RatFunc (Qb p)) L r) * b.1.valuation (gH r.denom) := by
      rw [hr', map_div₀, div_mul_cancel₀ _ hvd]
    rw [h1]
    exact lt_of_le_of_lt (mul_le_of_le_one_right zero_le (hmem _)) hb
  by_contra hall
  simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop,
    not_exists, not_and] at hall
  have hC : ∀ c : Qb p, c ≠ 0 → b.1.valuation (gH (C c)) = 1 := by
    intro c hc
    have := places_val_const b hc
    rw [IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) L, RatFunc.algebraMap_eq_C] at this
    simpa [gH, RatFunc.algebraMap_C] using this
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C (IsAlgClosed.card_roots_eq_natDegree (p := r.num))
  have hone : b.1.valuation (gH r.num) = 1 := by
    rw [← hfac, map_mul, map_mul, hC _ (leadingCoeff_ne_zero.2 hnum0), one_mul, map_multiset_prod gH,
      map_multiset_prod, Multiset.map_map, Multiset.map_map]
    refine Multiset.prod_eq_one (fun w hw => ?_)
    obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.1 hw
    refine le_antisymm (hmem _) (not_lt.1 (fun h => hall α (Finset.mem_coe.2 (Multiset.mem_toFinset.2 hα)) ?_))
    exact h
  rw [hone] at hnum
  exact lt_irrefl _ hnum

end
end AbsoluteGrothendieck.W77.TowerRamification
