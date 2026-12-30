import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.Statement

namespace AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
open NumberField IsDedekindDomain AbsoluteGrothendieck.DegreeOnePrimeRigidity Filter Topology
noncomputable section

theorem im_main : CompletionIsImmediate := by
  intro k _ _ v
  refine ⟨fun c => HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v c, fun z hz => ?_⟩
  have hd := HeightOneSpectrum.denseRange_algebraMap (K := k) v
  have hn : {t : v.adicCompletion k | Valued.v (t - z) < 1} ∈ 𝓝 z :=
    Valued.mem_nhds.2 ⟨1, fun t ht => by
      simp only [Set.mem_ofPred_eq] at ht ⊢
      rwa [Valuation.restrict_lt_iff_lt_embedding, Units.val_one, map_one] at ht⟩
  obtain ⟨_, hb, b, rfl⟩ := mem_closure_iff_nhds.1 (hd z) _ hn
  simp only [Set.mem_ofPred_eq] at hb
  have hb1 : v.valuation k b ≤ 1 := by
    rw [← HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    have : (algebraMap k (v.adicCompletion k) b) = (algebraMap k (v.adicCompletion k) b - z) + z := by ring
    rw [show ((b : v.adicCompletion k)) = algebraMap k (v.adicCompletion k) b from rfl, this]
    exact le_trans (Valuation.map_add _ _ _) (max_le hb.le hz)
  obtain ⟨a, ha⟩ := HeightOneSpectrum.exists_valuation_sub_lt_of_integer (K := k) v hb1 1
  refine ⟨a, ?_⟩
  have e : z - algebraMap k (v.adicCompletion k) (a : k) =
      -(algebraMap k (v.adicCompletion k) b - z) + algebraMap k (v.adicCompletion k) (b - (a : k)) := by
    rw [map_sub]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt (by rwa [Valuation.map_neg]) ?_)
  rw [show algebraMap k (v.adicCompletion k) (b - (a : k)) = ((b - (a : k) : k) : v.adicCompletion k) from rfl,
    HeightOneSpectrum.valuedAdicCompletion_eq_valuation', Valuation.map_sub_swap]
  simpa using ha

end
end AbsoluteGrothendieck.LocalLinesDensityOne.DensityOnePoint
