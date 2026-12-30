import Gln.AnabelianGeometry.ReciprocityLaw.GoodReduction.Statements

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
open NumberField IsDedekindDomain.HeightOneSpectrum IsLocalRing

namespace Completion
variable {L : Type} [Field L] [NumberField L] (w : Place L)

theorem mem_maximalIdeal_iff (x : w.adicCompletionIntegers L) :
    x ∈ maximalIdeal (w.adicCompletionIntegers L) ↔ Valued.v x.1 < 1 := by
  rw [mem_maximalIdeal, mem_nonunits_iff, adicCompletionIntegers.isUnit_iff_valued_eq_one]
  exact ⟨lt_of_le_of_ne x.2, ne_of_lt⟩

theorem algebraMap_mem_maximalIdeal_iff (a : 𝓞 L) :
    algebraMap _ _ a ∈ maximalIdeal (w.adicCompletionIntegers L) ↔ a ∈ w.asIdeal := by
  rw [mem_maximalIdeal_iff, algebraMap_adicCompletionIntegers_apply,
    valuedAdicCompletion_eq_valuation']
  exact w.valuation_lt_one_iff_mem a

theorem isAdic : IsAdic (maximalIdeal (w.adicCompletionIntegers L)) := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (w.adicCompletionIntegers L)
  have h0 : 0 < ‖ϖ.1‖ := by simpa using hϖ.ne_zero
  have h1 : ‖ϖ.1‖ < 1 :=
    Valued.toNormedField.norm_lt_one_iff.2 ((mem_maximalIdeal_iff w ϖ).1 hϖ.not_isUnit)
  have hball (n : ℕ) : ((maximalIdeal (w.adicCompletionIntegers L) ^ n : Ideal _) :
      Set (w.adicCompletionIntegers L)) = Subtype.val ⁻¹' Metric.closedBall 0 (‖ϖ.1‖ ^ n) := by
    ext x
    rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, SetLike.mem_coe, Ideal.mem_span_singleton,
      (adicCompletionIntegers.integers L w).dvd_iff_le, Set.mem_preimage, mem_closedBall_zero_iff,
      ← norm_pow]
    exact Valued.toNormedField.norm_le_iff.symm
  have : IsTopologicalRing (w.adicCompletionIntegers L) :=
    inferInstanceAs (IsTopologicalRing (w.adicCompletionIntegers L).toSubring)
  refine isAdic_iff.2 ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [hball]
    exact (IsUltrametricDist.isOpen_closedBall _ (pow_pos h0 n).ne').preimage continuous_subtype_val
  · obtain ⟨t, ht, hts⟩ := (mem_nhds_subtype _ _ _).1 hs
    obtain ⟨n, -, hn⟩ := (Metric.nhds_basis_closedBall_pow h0 h1).mem_iff.1 ht
    exact ⟨n, (hball n).trans_subset fun x hx => hts (hn hx)⟩

theorem henselianLocalRing : HenselianLocalRing (w.adicCompletionIntegers L) := by
  have : IsUniformAddGroup (w.adicCompletionIntegers L) :=
    inferInstanceAs (IsUniformAddGroup (w.adicCompletionIntegers L).toAddSubgroup)
  have := (isAdic w).isAdicComplete_iff.2
    ⟨(Valued.isClosed_valuationSubring (w.adicCompletion L)).completeSpace_coe, inferInstance⟩
  exact ⟨fun f hf a h h' => HenselianRing.is_henselian f hf a h (h'.map _)⟩

theorem residue_surjective :
    Function.Surjective ((residue (w.adicCompletionIntegers L)).comp (algebraMap (𝓞 L) _)) := by
  intro x
  obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective x
  obtain ⟨y, hy⟩ := (w.denseRange_algebraMap L).exists_dist_lt x.1 one_pos
  rw [dist_comm, dist_eq_norm, Valued.toNormedField.norm_lt_one_iff] at hy
  have hv (z : L) : Valued.v (algebraMap L (w.adicCompletion L) z) = w.valuation L z :=
    valuedAdicCompletion_eq_valuation' w z
  have hy1 := Valued.v.map_add_le hy.le x.2
  rw [sub_add_cancel, hv] at hy1
  obtain ⟨a, ha⟩ := w.exists_valuation_sub_lt_of_integer hy1 1
  rw [← hv, map_sub] at ha
  have h := Valued.v.map_add_lt ha hy
  rw [sub_add_sub_cancel] at h
  exact ⟨a, Ideal.Quotient.eq.2 ((mem_maximalIdeal_iff w _).2 h)⟩

theorem card_residueField :
    Nat.card (ResidueField (w.adicCompletionIntegers L)) = w.asIdeal.absNorm := by
  have h : RingHom.ker ((residue (w.adicCompletionIntegers L)).comp (algebraMap (𝓞 L) _)) =
      w.asIdeal :=
    Ideal.ext fun a => (residue_eq_zero_iff _).trans (algebraMap_mem_maximalIdeal_iff w a)
  rw [← Nat.card_congr (RingHom.quotientKerEquivOfSurjective (residue_surjective w)).toEquiv, h,
    Ideal.absNorm_apply, Submodule.cardQuot_apply]

end Completion

theorem completionResidue : CompletionResidue := by
  refine fun L _ _ w => ⟨inferInstance, Completion.henselianLocalRing w,
    Completion.card_residueField w, fun n hn => ?_⟩
  rwa [← Completion.algebraMap_mem_maximalIdeal_iff, map_natCast, notMem_maximalIdeal] at hn

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.Reduction
