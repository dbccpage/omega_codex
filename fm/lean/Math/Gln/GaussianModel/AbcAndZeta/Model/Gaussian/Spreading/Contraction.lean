import Gln.GaussianModel.AbcAndZeta.Model.Gaussian.Spreading.GuessingTightSetCutting
import Gln.ForMathlib.Topology.CompactMinimal
later_mathlib

open Tensor Real Classical Metric Filter Topology TopologicalSpace NonemptyCompacts
open Function (update)

noncomputable section

namespace Gaussian

variable {O : Type} [NormedDomain O] {F : GeodesicFunctional O} [F.IsHomogeneous]

namespace PointedSpread

open Layout

variable {𝒩 : PointedSpread F}

theorem exists_notMem_hasExponent_zero (narrow : F.ghzRateOn 𝒩.copies < 𝒩.𝒱.massCoeff) :
    ∃ v ∉ 𝒩.copies, 𝒩.HasExponent {v} 0 := by
  have compact : IsCompact {S ∈ Set.Icc 𝒩.copies 𝒩.region |
      Convex ℝ (S : Set Plane) ∧ 𝒩.IsTight S} :=
    isCompact_Icc.inter_right (isClosed_setOf_convex.inter isClosed_isTight)
  obtain ⟨S, inside, ⟨⟨holds, -⟩, convex, tight⟩, minimal⟩ := compact.exists_le_minimal
    ⟨⟨𝒩.inside _ 𝒩.point_mem, le_rfl⟩, 𝒩.convex, isTight_region⟩
  have larger : F.ghzRateOn 𝒩.copies < F.ghzRateOn S := narrow.trans_le tight.le_ghzRateOn
  obtain ⟨v, new, caps⟩ := exists_small_cap
    (mt F.ghzRateOn_le_of_subset_closedConvexHull larger.not_ge) convex holds
  refine ⟨v, new, fun σ => ?_⟩
  let b (r : ℝ) := exp (σ.P + F.ghzRateOn unitBall * r * σ.logCard)
  have limit : Tendsto b (𝓝[>] 0) (𝓝 (exp (σ.P + 0 * σ.logCard))) :=
    (Continuous.tendsto' (by fun_prop) 0 _ (by simp [b])).mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto limit ?_
  filter_upwards [self_mem_nhdsWithin] with r pos
  obtain ⟨R, ⟨rest, proper⟩, convex', B, rfl, near, short⟩ := caps r pos
  have loose : ¬𝒩.IsTight R := fun tight' =>
    proper.not_ge (minimal ⟨⟨rest, proper.le.trans inside⟩, convex', tight'⟩ proper.le)
  have exponent : 𝒩.HasExponent B (F.ghzRateOn B) :=
    (tight.or_hasExponent convex rest inside).resolve_left loose
  have small : F.ghzRateOn B ≤ F.ghzRateOn unitBall * r := by
    simpa using F.ghzRateOn_le_add_of_dist_le (T := {v}) (le_of_lt pos) fun p hp =>
      ⟨v, rfl, short p hp⟩
  calc (σ.told {v}).size F σ.weight ≤ (σ.told B).size F σ.weight :=
        size_le_of_partitionAt F fun _ _ _ => And.imp_right fun same eq => same (by rwa [eq])
    _ ≤ exp (σ.P + F.ghzRateOn B * σ.logCard) := exponent σ
    _ ≤ b r := by grw [small]

end PointedSpread

namespace Layout

variable {𝒱 : WeightedValuedPoints O} {Q : Set Plane} {k : Plane → NonemptyCompacts Plane}
    {q : Plane}
  [F.IsCurved]

theorem SpreadSizeLE.exists_update (keeps : SpreadSizeLE F 𝒱 Q k) (hQ : Q.Finite) (hq : q ∈ Q)
    (narrow : F.ghzRateOn (k q) < 𝒱.massCoeff) :
    ∃ a ∉ k q, SpreadSizeLE F 𝒱 Q (update k q (k q ⊔ {a})) := by
  set l := 𝒱.massCoeff
  let D (q) := {q} + k q
  let segment : NonemptyCompacts Plane := {0, (0, l + 1)}
  obtain ⟨ρ, disc⟩ := (segment.isCompact.union
    (hQ.isCompact_biUnion fun q _ => (D q).isCompact)).isBounded.subset_closedBall 0
  obtain ⟨pair, inside⟩ := Set.union_subset_iff.1 disc
  have centre : (0 : Plane) ∈ closedBall 0 ρ := pair (.inl rfl)
  let E : NonemptyCompacts Plane := ⟨⟨_, isCompact_closedBall 0 ρ⟩, _, centre⟩
  have wide : l < F.ghzRateOn E :=
    calc l < F.ghzRateOn segment := by simp [segment, F.ghzRateOn_pair, lt_abs]
      _ ≤ _ := F.ghzRateOn_mono pair
  let 𝒩 : PointedSpread F :=
    ⟨keeps, hq, convex_closedBall .., centre, Set.iUnion₂_subset_iff.1 inside, wide⟩
  obtain ⟨v, new : v ∉ D q, free⟩ := 𝒩.exists_notMem_hasExponent_zero (by simpa [𝒩, add_comm {q}])
  refine ⟨v - q, (new ⟨q, rfl, _, ·, add_sub_cancel ..⟩), fun T on P price => ?_⟩
  let σ : 𝒩.Message :=
    { T with
      on, hasLogBound := price
      value := classAt T.partitions q
      knows _ _ same := congrArg some (Quotient.sound same) }
  calc _ ≤ (σ.told {v}).size F σ.weight := size_spread_update_le (by simp [𝒩])
    _ ≤ exp P := by simpa using free σ

end Layout

end Gaussian
