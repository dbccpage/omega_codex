import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.RankInduction
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.SingleSummand
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.IdempotentTrace
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.DescentDecompositionStatement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Splitting.ClassRepresentatives

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.Split

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split MvPowerSeries

noncomputable section

def descentTwoPiecesCase : Prop :=
  ∀ (m : ℕ), splittingBelowRank m →
  ∀ (p : ℕ) (C' : Type) [NontriviallyNormedField C'] [IsUltrametricDist C'] (g : ℕ)
    (G : Type) [Group G] [TopologicalSpace G]
    (actC : G →* RingAut C') (act : G →* RingAut (MvPowerSeries (Fin g) C'))
    (d : Derivation C' (MvPowerSeries (Fin g) C') (MvPowerSeries (Fin g) C')),
    baseFieldGroupSetting p C' G → isPolydiscActionSetting p actC act d → invariantsBoundAllOpenSubgroups act →
      ∀ (B : polydiscConnectionBundle p C' g (fun σ f => act σ f) d) (la0 : ℝ), B.m = m →
        isAdmissibleBundleFactor B → connectionSplittingBound B la0 →
      ∀ (t : ℝ) (R : Finset C') (y : C' → C')
        (E : C' → ℝ → Matrix (Fin B.n) (Fin B.n) (MvPowerSeries (Fin g) C')), 0 < t →
        (∀ r ∈ admissibleNormRadii C' p, ∀ b ∈ R,
          (∀ i j, E b r i j ∈ tateAlgebraEqualRadius C' g r) ∧ E b r * E b r = E b r ∧
          B.e r * E b r = E b r ∧ E b r * B.e r = E b r ∧
          (∀ b' ∈ R, b' ≠ b → E b r * E b' r = 0) ∧
          (∀ w, (w ∈ idempotentBundleSections (B.e r) r ∧ (E b r).mulVec w = w) ↔
            w ∈ sectionsOfGrowthLe B (y b) t r)) →
        (∀ r ∈ admissibleNormRadii C' p, ∀ r' ∈ admissibleNormRadii C' p, r' ≤ r → ∀ b ∈ R,
          E b r * E b r' = E b r' ∧ E b r' * E b r = E b r) →
        (∀ r ∈ admissibleNormRadii C' p, ∑ b ∈ R, E b r = B.e r) →
        (∃ b₁ ∈ R, ∃ b₂ ∈ R, b₁ ≠ b₂ ∧ (∃ r ∈ admissibleNormRadii C' p, E b₁ r ≠ 0) ∧
          ∃ r ∈ admissibleNormRadii C' p, E b₂ r ≠ 0) →
        hasPieceDecomposition B

theorem eq_zero_of_natCast_mvPowerSeries_eq_zero {K : Type*} [Field K] [CharZero K] {g k : ℕ}
    (h : ((k : ℕ) : MvPowerSeries (Fin g) K) = 0) : k = 0 := by
  have := congrArg (MvPowerSeries.constantCoeff (σ := Fin g) (R := K)) h
  rw [map_natCast, map_zero] at this
  exact_mod_cast this

theorem splittingDescentStep_of (hSD : descentStepDecomposition) (hSP : descentTwoPiecesCase) : splittingDescentStep := by
  intro hCP m IH p C' _ _ g G _ _ actC act d hb hS hI B la0 hm hSB hbd
  haveI : CharZero C' := hb.2.2.2.1
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  ·
    have he : ∀ r ∈ admissibleNormRadii C' p, B.e r = 0 := by
      intro r hr
      obtain ⟨k, hk, hk0⟩ := idem_trace_nat (B.e r) (B.e_idem r hr)
      refine hk0 (eq_zero_of_natCast_mvPowerSeries_eq_zero (K := C') (g := g) ?_)
      rw [← hk, B.e_rank r hr, hm, hm0, Nat.cast_zero]
    refine ⟨0, zero_lt_one, fun x L _ _ => Or.inl (hasPieceDecomposition_of_growth B 0 fun r hr w hw => ?_)⟩
    have hw0 : w = 0 := by rw [← hw.2, he r hr, Matrix.zero_mulVec]
    rw [hw0]
    exact zero_mem_sectionsOfGrowthLe B 0 p r
  · obtain ⟨q, hq0, hq1, hq⟩ := hSD hCP p C' g G actC act d hb hS hI m hm0
    refine ⟨q, hq1, fun x L hL hall => ?_⟩
    obtain ⟨t, R, y, E, ht0, htq, hE, hc, hs⟩ := hq B hm hSB x L hL hall
    rcases pieces_dichotomy R E (admissibleNormRadii C' p) with ⟨b₀, hb₀, hzero⟩ | htwo | hall0
    · refine Or.inr ⟨y b₀, fun r hr w hw => sectionsOfGrowthLe_mono B (y b₀) htq r ?_⟩
      have hEe : E b₀ r = B.e r := by
        rw [← hs r hr, Finset.sum_eq_single b₀ (fun b hb hbb => hzero r hr b hb hbb)
          (fun h => absurd hb₀ h)]
      exact ((hE r hr b₀ hb₀).2.2.2.2.2 w).1 ⟨hw, by rw [hEe]; exact hw.2⟩
    · exact Or.inl (hSP m IH p C' g G actC act d hb hS hI B la0 hm hSB hbd t R y E ht0 hE hc hs htwo)
    · refine Or.inl (hasPieceDecomposition_of_growth B 0 fun r hr w hw => ?_)
      have he : B.e r = 0 := by
        rw [← hs r hr]
        exact Finset.sum_eq_zero fun b hb => hall0 r hr b hb
      have hw0 : w = 0 := by rw [← hw.2, he, Matrix.zero_mulVec]
      rw [hw0]
      exact zero_mem_sectionsOfGrowthLe B 0 p r

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.Split
