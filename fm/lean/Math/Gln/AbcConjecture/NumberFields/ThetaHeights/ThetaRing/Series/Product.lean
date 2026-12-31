module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Series.Basic

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private theorem exponentTrace_add (m m' : SiegelIndex g → ℤ) :
    exponentTrace (m + m') = exponentTrace m + exponentTrace m' := by
  simp [exponentTrace, Finset.sum_add_distrib]

private theorem seriesTerm_add (M d d' : ℕ) (m m' : SiegelIndex g → ℤ) (x : BaseIndex g → ℂ) :
    seriesTerm M (d + d') (m + m') x = seriesTerm M d m x * seriesTerm M d' m' x := by
  simp only [seriesTerm, pow_add, Pi.add_apply, Int.cast_add, add_mul, add_div, Finset.sum_add_distrib, mul_add,
    Complex.exp_add]
  ring

theorem IsThetaSeries.mul {L : Subfield ℂ} {M : ℕ} {F G : BaseRing g} (hF : IsThetaSeries L M F)
    (hG : IsThetaSeries L M G) : IsThetaSeries L M (F * G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hF⟩ := hF
  obtain ⟨J, d', m', b, hb, hm', hfin', hG⟩ := hG
  refine ⟨I × J, fun p => d p.1 + d' p.2, fun p => m p.1 + m' p.2, fun p => a p.1 * b p.2,
    fun p => L.mul_mem (ha p.1) (hb p.2), fun p => (hm p.1).add (hm' p.2), fun D B => ?_, fun x => ?_⟩
  · refine ((hfin D B).prod (hfin' D B)).subset ?_
    rintro ⟨i, j⟩ ⟨hd, ht⟩
    dsimp only at hd ht
    rw [exponentTrace_add] at ht
    have h1 := exponentTrace_nonneg (hm i)
    have h2 := exponentTrace_nonneg (hm' j)
    simp only [Set.mem_prod, Set.mem_ofPred_eq]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  · obtain ⟨hF1, hF2⟩ := hF x
    obtain ⟨hG1, hG2⟩ := hG x
    have key : ∀ p : I × J, a p.1 * b p.2 * seriesTerm M (d p.1 + d' p.2) (m p.1 + m' p.2) x.1 =
        a p.1 * seriesTerm M (d p.1) (m p.1) x.1 * (b p.2 * seriesTerm M (d' p.2) (m' p.2) x.1) := by
      intro p
      rw [seriesTerm_add]
      ring
    simp only [key]
    refine ⟨?_, hF2.mul_norm hG2⟩
    have hv : (F * G).1 x = F.1 x * G.1 x := rfl
    rw [hv, ← hF1.tsum_eq, ← hG1.tsum_eq, tsum_mul_tsum_of_summable_norm hF2 hG2]
    exact (summable_mul_of_summable_norm hF2 hG2).hasSum

end AbcNumberFields.ThetaHeights
