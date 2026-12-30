import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Charts.UniformContinuity
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.SenTheory.Basic.GaloisAdjoin


noncomputable section

namespace ProPGrothendieck.SenTheoryCharts
open NormedSpace IntermediateField Polynomial AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter
open scoped Pointwise

theorem uniformContinuity_of_kummerTowerGroup_atEveryPrime (ev : PlaceValuesAndConjugacyAtEveryPrime) (ku : KummerTowerGroupAtEveryPrime) : UnramifiedContinuityAtEveryPrime := by
  intro p _ X hp c d S ρ ⟨hS, h1, hm, hc⟩ hu ε hε
  let I : Ideal ℤ_[p] := ⟨⟨⟨{x | ‖x‖ ≤ ε}, fun ha hb => (PadicInt.nonarchimedean _ _).trans (max_le ha hb)⟩, by simpa using hε.le⟩, fun a x hx => by
    show ‖a * x‖ ≤ ε
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) (PadicInt.norm_le_one a)).trans hx⟩
  let r := (Ideal.Quotient.mk I).mapMatrix (m := Fin d)
  have hr : ∀ m, r m = 1 ↔ ∀ i j, ‖(m - 1) i j‖ ≤ ε := fun m => by
    rw [← map_one r, ← sub_eq_zero, ← map_sub, ← Matrix.ext_iff]
    exact forall₂_congr fun i j => Ideal.Quotient.eq_zero_iff_mem
  have hl : X.PointwiseFixingSubgroup (insert (c.τ 0) S) ≤ X.PointwiseFixingSubgroup S := pointwiseFixer_antitone (Set.subset_insert _ _)
  let U : Subgroup X.Au := ⟨⟨⟨{s | s ∈ X.PointwiseFixingSubgroup (insert (c.τ 0) S) ∧ r (ρ s) = 1}, fun ha hb => ⟨mul_mem ha.1 hb.1, by
    rw [hm _ (hl ha.1) _ (hl hb.1), map_mul, ha.2, hb.2, one_mul]⟩⟩, one_mem _, by rw [h1, map_one]⟩, fun {s} hs => ⟨inv_mem hs.1, by
    have := congrArg r (hm _ (hl hs.1) _ (hl (inv_mem hs.1)))
    rw [mul_inv_cancel, h1, map_one, map_mul, hs.2, one_mul] at this
    exact this.symm⟩⟩
  obtain ⟨T0, hT0, h0⟩ := hc ε hε
  obtain ⟨T1, hT1, e, hf⟩ := exists_finite_eq_Fx_union_atEveryPrime ev hp c.tr (Set.mem_insert _ S) hT0 (U := U)
    (fun s hs => ⟨pointwiseFixer_antitone Set.subset_union_left hs, (hr _).2 (h0 s (pointwiseFixer_antitone Set.subset_union_right hs))⟩) fun s hs => hs.1
  obtain ⟨⟨T, hT, hst, hom⟩, -⟩ := (ku p X hp c).2.1 (S ∪ T1) (hS.union hT1)
  refine ⟨T, Set.subset_union_left.trans hT, hom fun x hx V hV s hs hsV => ?_, hst, fun s hs => (hr _).1 ?_⟩
  · obtain ⟨a, b⟩ := hu V hV s hs hsV
    rcases hx with hx | hx
    · exact mem_pointwiseFixer_iff.1 a x hx
    · exact hf s ⟨mem_Fx_insert_iff.2 ⟨(mem_Fx_insert_iff.1 hs).1, a⟩, by rw [b, map_one]⟩ x hx
  · have : s ∈ U := by
      rw [e, Set.insert_union, Fx_insert_eq_inf]
      exact ⟨hs.1, pointwiseFixer_antitone hT hs.2⟩
    exact this.2

theorem uniformContinuity_of_maximumPrinciple_atEveryPrime : PlaceValuesAndConjugacyAtEveryPrime → KummerTowerGroupAtEveryPrime → LaurentPolynomialChartBoundAtEveryPrime → MaximumPrinciple₂AtEveryPrime → UnramifiedContinuityAtEveryPrime := fun ev ku _ _ => uniformContinuity_of_kummerTowerGroup_atEveryPrime ev ku

end ProPGrothendieck.SenTheoryCharts
