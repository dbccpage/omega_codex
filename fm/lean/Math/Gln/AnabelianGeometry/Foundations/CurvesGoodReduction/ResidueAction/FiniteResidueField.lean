import Mathlib
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.Contact
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.ResidueAction.GoodReductionAlmostEverywhere

noncomputable section

namespace PadicSections
namespace V

open B

theorem linearIndependent_int_of_residue {L : Type} [Field L] [CharZero L] (O : ValuationSubring L) (q : ℕ)
    [Fact q.Prime] [CharP (IsLocalRing.ResidueField O) q] {ι : Type} (a : ι → O)
    (h : letI := ZMod.algebra (IsLocalRing.ResidueField O) q
      LinearIndependent (ZMod q) (fun i => IsLocalRing.residue O (a i))) :
    LinearIndependent ℤ (fun i => ((a i : O) : L)) := by
  letI := ZMod.algebra (IsLocalRing.ResidueField O) q
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast (Fact.out : q.Prime).ne_zero
  have hq2 : (2 : ℤ) ≤ q := by exact_mod_cast (Fact.out : q.Prime).two_le
  rw [linearIndependent_iff']
  intro s
  suffices H : ∀ N : ℕ, ∀ g : ι → ℤ, ∑ i ∈ s, (g i).natAbs ≤ N →
      ∑ i ∈ s, g i • ((a i : O) : L) = 0 → ∀ i ∈ s, g i = 0 from
    fun g hg => H _ g le_rfl hg
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g hN hrel
  have hO : ∑ i ∈ s, g i • a i = 0 := by
    apply Subtype.ext
    simpa using hrel
  have hres : ∑ i ∈ s, (g i : ZMod q) • IsLocalRing.residue O (a i) = 0 := by
    have := congrArg (IsLocalRing.residue O) hO
    simpa [map_sum, map_zsmul, Int.cast_smul_eq_zsmul] using this
  have h0 := linearIndependent_iff'.mp h s (fun i => (g i : ZMod q)) hres
  have hdvd : ∀ i ∈ s, (q : ℤ) ∣ g i := fun i hi =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h0 i hi)
  have hg : ∀ i ∈ s, g i = q * (g i / q) := fun i hi => (Int.mul_ediv_cancel' (hdvd i hi)).symm
  by_cases hall : ∀ i ∈ s, g i = 0
  · exact hall
  push Not at hall
  obtain ⟨i₀, hi₀, hne⟩ := hall
  have hrel' : ∑ i ∈ s, (g i / q) • ((a i : O) : L) = 0 := by
    have e : (q : ℤ) • ∑ i ∈ s, (g i / q) • ((a i : O) : L) = 0 := by
      rw [Finset.smul_sum, ← hrel]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [smul_smul, ← hg i hi]
    exact (smul_eq_zero.mp e).resolve_left hq0
  have hlt : ∑ i ∈ s, (g i / q).natAbs < N := by
    refine lt_of_lt_of_le (Finset.sum_lt_sum (fun i hi => ?_) ⟨i₀, hi₀, ?_⟩) hN
    · conv_rhs => rw [hg i hi]
      rw [Int.natAbs_mul]
      exact Nat.le_mul_of_pos_left _ (by simpa using (Fact.out : q.Prime).pos)
    · conv_rhs => rw [hg i₀ hi₀]
      rw [Int.natAbs_mul]
      have h1 : 0 < (g i₀ / q).natAbs := by
        rw [Int.natAbs_pos]
        intro h'
        apply hne
        rw [hg i₀ hi₀, h', mul_zero]
      have h2 : 1 < (q : ℤ).natAbs := by simpa using (Fact.out : q.Prime).one_lt
      exact lt_mul_of_one_lt_left h1 h2
  have := ih _ hlt (fun i => g i / q) le_rfl hrel'
  intro i hi
  rw [hg i hi, this i hi, mul_zero]


theorem embeddingResidueFieldFinite_holds : EmbeddingResidueFieldFinite := by
  intro L _ _ q _ j O hO
  have e : O = NumberFieldEmbeddingValuationRing j := by ext a; exact hO a
  subst e
  have : CharP (IsLocalRing.ResidueField (NumberFieldEmbeddingValuationRing j)) q := ringChar.of_eq (ringChar_residueField_embeddingValuationRing j)
  letI := ZMod.algebra (IsLocalRing.ResidueField (NumberFieldEmbeddingValuationRing j)) q
  have hfin : Module.Finite (ZMod q) (IsLocalRing.ResidueField (NumberFieldEmbeddingValuationRing j)) := by
    rw [← Module.rank_lt_aleph0_iff]
    refine lt_of_le_of_lt (rank_le (n := Module.finrank ℚ L) fun s hs => ?_)
      Cardinal.natCast_lt_aleph0
    choose lift hlift using fun x : s => IsLocalRing.residue_surjective (x : IsLocalRing.ResidueField (NumberFieldEmbeddingValuationRing j))
    have hli := linearIndependent_int_of_residue (NumberFieldEmbeddingValuationRing j) q lift (by
      convert hs using 1
      funext x
      exact hlift x)
    have := ((LinearIndependent.iff_fractionRing ℤ ℚ).mp hli).fintype_card_le_finrank
    simpa using this
  exact Module.finite_of_finite (ZMod q)

end V
end PadicSections
