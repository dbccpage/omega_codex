import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.BranchPlaces02
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.TowerOfLevels.Ramification.Main02


namespace AbsoluteGrothendieck.LevelTower.Rm
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0
  AbsoluteGrothendieck.CrossedProductTowers Filter Topology Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]
open Polynomial
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem finite_places_below_valuation_lt_one_atEveryPrime (hI : InAtEveryPrime p) (T : Pre0AtEveryPrime A) {r : RatFunc (Qb p)} (hr : r ≠ 0) :
    {s | ∃ O : Place (Qb p) T.KK, O.1.valuation (algebraMap (RatFunc (Qb p)) T.KK r) < 1 ∧
      s = O.1.comap (algebraMap (RatFunc (Qb p)) T.KK)}.Finite := by
  have := (hI.gal X A T ⊤ isOpen_univ).1
  refine ((ramification_zero_fin (L := T.M ⊤) hr).image
    (fun b => b.1.comap (algebraMap (RatFunc (Qb p)) (T.M ⊤)))).subset ?_
  rintro s ⟨O, hO, rfl⟩
  exact ⟨placeRestrictTopFixedFieldAtEveryPrime hI T O, (ramification_lt_one_comap O.1 (algebraMap (T.M ⊤) T.KK) _).2 hO, placeRestrictTopFixedField_comap_atEveryPrime hI T O⟩

theorem tower_x_ne_algebraMap_atEveryPrime (T : Pre0AtEveryPrime A) (c : Qb p) : T.x ≠ algebraMap (Qb p) T.KK c := by
  intro h
  rw [Pre0AtEveryPrime.x, IsScalarTower.algebraMap_apply (Qb p) (RatFunc (Qb p)) T.KK] at h
  have h1 := (algebraMap (RatFunc (Qb p)) T.KK).injective h
  rw [← RatFunc.algebraMap_X, RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C] at h1
  exact X_ne_C c (RatFunc.algebraMap_injective (Qb p) h1)

theorem finitePlacesBelowCentre_of_in₂_atEveryPrime (hI : InAtEveryPrime p) : finitePlacesBelowCentre₂AtEveryPrime p := by
  classical
  intro X A Φ a T f τ hTC hPnt y
  have ha1 : τ (f 0 a) = 1 := (hPnt.2.2 0).1.1
  have hfa : f 0 a = 1 := τ.injective (by rw [ha1, map_one])
  obtain ⟨jx, hjx⟩ := hTC.2.2.2.1
  have key : ∀ j0 : Φ.J 0, {s | ∃ O : Place (Qb p) T.KK, (y j0 = 1 ∧
      ∀ j, O.1.valuation (f 0 j / f 0 j0 - algebraMap (Qb p) T.KK (y j)) < 1) ∧
      s = O.1.comap (algebraMap (RatFunc (Qb p)) T.KK)}.Finite := by
    intro j0
    by_cases hex : ∃ O : Place (Qb p) T.KK, y j0 = 1 ∧
        ∀ j, O.1.valuation (f 0 j / f 0 j0 - algebraMap (Qb p) T.KK (y j)) < 1
    swap
    · refine Set.finite_empty.subset ?_
      rintro s ⟨O, hO, -⟩
      exact hex ⟨O, hO⟩
    obtain ⟨O1, hy0, hO1⟩ := hex
    have hf0 : f 0 j0 ≠ 0 := by
      intro h
      have := hO1 j0
      rw [h, div_zero, zero_sub, hy0, map_one, Valuation.map_neg, Valuation.map_one] at this
      exact lt_irrefl _ this
    obtain ⟨t, ht0, htO⟩ : ∃ t : T.KK, t ≠ 0 ∧ ∀ O : Place (Qb p) T.KK,
        (∀ j, O.1.valuation (f 0 j / f 0 j0 - algebraMap (Qb p) T.KK (y j)) < 1) → O.1.valuation t < 1 := by
      by_cases h1 : f 0 a / f 0 j0 - algebraMap (Qb p) T.KK (y a) = 0
      · by_cases h2 : f 0 jx / f 0 j0 - algebraMap (Qb p) T.KK (y jx) = 0
        · exfalso
          have e1 := sub_eq_zero.1 h1
          have e2 := sub_eq_zero.1 h2
          rw [hfa] at e1
          have hx : T.x = (f 0 jx / f 0 j0) / (1 / f 0 j0) := by
            rw [hjx]
            field_simp
          rw [e1, e2, ← map_div₀] at hx
          exact tower_x_ne_algebraMap_atEveryPrime T _ hx
        · exact ⟨_, h2, fun O hO => by simpa using hO jx⟩
      · exact ⟨_, h1, fun O hO => by simpa using hO a⟩
    obtain ⟨V', hV', ht⟩ := (hI.gal X A T ⊤ isOpen_univ).2.2.2.2.1 t
    have := (hI.gal X A T V' hV').1
    have hint0 : IsIntegral (RatFunc (Qb p)) (⟨t, ht⟩ : T.M V') := IsIntegral.of_finite _ _
    have hint : IsIntegral (RatFunc (Qb p)) t := by
      have := hint0.map (IsScalarTower.toAlgHom (RatFunc (Qb p)) (T.M V') T.KK)
      simpa using this
    have hP0 : (minpoly (RatFunc (Qb p)) t).coeff 0 ≠ 0 := minpoly.coeff_zero_ne_zero hint ht0
    have hPt : aeval t (minpoly (RatFunc (Qb p)) t) = 0 := minpoly.aeval _ _
    set P := minpoly (RatFunc (Qb p)) t with hPdef
    refine ((finite_places_below_valuation_lt_one_atEveryPrime hI T hP0).union (Set.Finite.biUnion
      (s := (((Finset.range (P.natDegree + 1)).filter (fun i => P.coeff i ≠ 0)) : Set ℕ)) (Finset.finite_toSet _)
      (fun i hi => finite_places_below_valuation_lt_one_atEveryPrime hI T (inv_ne_zero (Finset.mem_filter.1 hi).2)))).subset ?_
    rintro s ⟨O, ⟨-, hO⟩, rfl⟩
    have hvt := htO O hO
    by_cases hall : ∀ i ∈ Finset.range (P.natDegree + 1), algebraMap (RatFunc (Qb p)) T.KK (P.coeff i) ∈ O.1
    · left
      refine ⟨O, ?_, rfl⟩
      rw [aeval_eq_sum_range, Finset.sum_range_succ'] at hPt
      simp only [Algebra.smul_def, pow_zero, mul_one] at hPt
      have he : algebraMap (RatFunc (Qb p)) T.KK (P.coeff 0) =
          -∑ i ∈ Finset.range P.natDegree, algebraMap (RatFunc (Qb p)) T.KK (P.coeff (i + 1)) * t ^ (i + 1) := by
        linear_combination hPt
      rw [he, Valuation.map_neg]
      refine Valuation.map_sum_lt _ one_ne_zero (fun i hi => ?_)
      rw [map_mul, map_pow]
      have hc := (ValuationSubring.valuation_le_one_iff _ _).2
        (hall (i + 1) (by simp only [Finset.mem_range] at hi ⊢; omega))
      exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le hc) (pow_lt_one₀ zero_le hvt (Nat.succ_ne_zero i))
    · right
      push Not at hall
      obtain ⟨i, hi, hni⟩ := hall
      have hci : P.coeff i ≠ 0 := by
        intro h
        rw [h, map_zero] at hni
        exact hni O.1.zero_mem
      refine Set.mem_iUnion₂.2 ⟨i, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hi, hci⟩), O, ?_, rfl⟩
      rw [ramification_lt_one_iff, map_inv₀, inv_inv]
      exact Or.inr hni
  refine (Set.finite_iUnion key).subset ?_
  rintro s ⟨O, ⟨j0, hy0, hO⟩, rfl⟩
  exact Set.mem_iUnion.2 ⟨j0, O, ⟨hy0, hO⟩, rfl⟩

end

end AbsoluteGrothendieck.LevelTower.Rm
