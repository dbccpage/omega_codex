import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevDegree.FixedPlace

noncomputable section
namespace PadicSections
namespace G
namespace FunctionFieldChebotarev
open PadicSections.B PadicSections.G.TwistedFrobeniusFixedPlaces

theorem chebotarev_degree_holds : ConstantTwistFixedPlaces := by
  intro ka E E₁ _ _ _ _ _ _ hE _ _ σ T
  have := T.ac
  refine ⟨finite_fixed_places T hE, ?_⟩
  obtain ⟨t, ht, -⟩ := hE.2.1
  have hb := transcendental_not_mem_constants T ht
  have hb0 : fE T t ≠ 0 := fun h => hb ⟨0, by rw [h, map_zero]⟩
  obtain ⟨M, hM⟩ := ChebotarevPoleDivisor.zero_le T.fun_field hb
  have hP : {V : HPlace T.k T.L | V.1.valuation (fE T t)⁻¹ < 1}.Finite :=
    finite_places_valuation_lt_one₅ T.fun_field (inv_ne_zero hb0)
  have hZ : ∀ c : T.k, {V : HPlace T.k T.L | V.1.valuation (fE T t - algebraMap T.k T.L c) < 1}.Finite :=
    fun c => finite_places_valuation_lt_one₅ T.fun_field (sub_ne_zero.2 fun h => hb ⟨c, h.symm⟩)
  refine ⟨{V : HPlace T.k T.L | V.1.valuation (fE T t)⁻¹ < 1}.ncard + M, fun s hs1 hs => ?_⟩
  by_cases hex : ∃ v ∈ ChebSet (ka := ka) σ,
      Nat.card (IsLocalRing.ResidueField v) = Nat.card ka ^ (T.a * s)
  · simp only [hex, not_true_eq_false, and_false, Set.ofPred_false, Set.ncard_empty]
    exact Nat.zero_le _
  classical
  have hq2 := hq (ka := ka)
  have hn : 1 ≤ T.a * s := Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by have := T.a_pos; omega) (by omega))
  set n := T.a * s with hndef
  set S : Finset T.k := (Finset.Icc 1 (n / 2)).biUnion fun d => ChebotarevSmallDegreeRoots.rt T.k (Nat.card ka ^ d)
  set P0 := {V : HPlace T.k T.L | V.1.valuation (fE T t)⁻¹ < 1}.ncard
  have hsub : {x : HPlace T.k T.L | (K.PlacePermOfAut T.ps ^ s) x = x ∧ ¬ ∃ v ∈ ChebSet (ka := ka) σ,
      Nat.card (IsLocalRing.ResidueField v) = Nat.card ka ^ n} ⊆
      {V : HPlace T.k T.L | V.1.valuation (fE T t)⁻¹ < 1} ∪
        ⋃ c ∈ S, {V : HPlace T.k T.L | V.1.valuation (fE T t - algebraMap T.k T.L c) < 1} := by
    rintro V ⟨hV, -⟩
    by_cases hbV : fE T t ∈ V.1
    · right
      obtain ⟨d, hd1, hd2, he⟩ := ChebotarevFixedPlaceCase.fixed_case T ht hs1 hs hV hbV hex
      simp only [Set.mem_iUnion]
      refine ⟨PlaceValue V (fE T t), ?_, fontaineMazurCompatibleSystem₂_value T.fun_field hbV⟩
      rw [Finset.mem_biUnion]
      exact ⟨d, Finset.mem_Icc.2 ⟨hd1, hd2⟩,
        (ChebotarevSmallDegreeRoots.mem_powFixedRoots_iff (Nat.one_lt_pow (by omega) (by omega)) _).2 he⟩
    · left; exact inv_lt V hbV
  have hfin := hP.union (S.finite_toSet.biUnion fun c _ => hZ c)
  have hcs := ChebotarevSmallDegreeRoots.card_small T.k hq2 n
  calc _ ≤ _ := Set.ncard_le_ncard hsub hfin
    _ ≤ P0 + (⋃ c ∈ S, {V : HPlace T.k T.L |
          V.1.valuation (fE T t - algebraMap T.k T.L c) < 1}).ncard := Set.ncard_union_le _ _
    _ ≤ P0 + ∑ c ∈ S, {V : HPlace T.k T.L |
          V.1.valuation (fE T t - algebraMap T.k T.L c) < 1}.ncard := by
        gcongr; exact Finset.set_ncard_biUnion_le S _
    _ ≤ P0 + S.card * M := by
        gcongr
        rw [Finset.card_eq_sum_ones, Finset.sum_mul, one_mul]
        exact Finset.sum_le_sum fun c _ => hM c
    _ ≤ P0 + n * Nat.card ka ^ (n / 2) * M := by gcongr
    _ ≤ (P0 + M) * n * (Nat.card ka ^ (n / 2) + 1) := by
        have h1 : P0 ≤ P0 * n := Nat.le_mul_of_pos_right _ hn
        nlinarith [Nat.zero_le (P0 * n * Nat.card ka ^ (n / 2)), Nat.zero_le (M * n)]

end FunctionFieldChebotarev
end G
end PadicSections
