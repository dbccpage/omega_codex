import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.FaithfulnessFromChain
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.FieldOfNorms.Statement

namespace AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.T1

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section Tilt
variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem faithful_of_cyclic_chain_atEveryPrime (TP : PreTiltData p Cb) : faithfulOfCyclicChainAtEveryPrime TP := by
  classical
  intro hp2 hCh hA hB hP0 H1 hH1 σ hσ0 hσ1
  obtain ⟨k, H, s, m, h0, hk, hst⟩ := hCh H1 hH1
  have hc : ∀ i < k, isCyclicQuotientBy p (H i) (H (i + 1)) (s i) (m i) := fun i hi => (hst i hi).2.1
  have hanti := le_of_isCyclicQuotientBy_chain hc
  have hle0 : ∀ i ≤ k, H i ≤ cyclotomicCharKer p := by
    intro i hi
    rw [← h0]
    exact hanti 0 i (Nat.zero_le _) hi
  have hstep : ∀ i ≤ k, hasSharpApproxModP TP (H i) ∧ ∀ j < i, ∃ W : Cb, isFixedBySubgroup p (H (j + 1)) W ∧
      ∀ τ ∈ H j, τ ∉ H (j + 1) → τ • W ≠ W := by
    intro i hi
    induction i with
    | zero => exact ⟨by rw [h0]; exact hP0, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ i ih =>
      obtain ⟨hPi, hW⟩ := ih (by omega)
      obtain ⟨hmp, hcyc, hy⟩ := hst i (by omega)
      have hle : H i ≤ cyclotomicCharKer p := hle0 i (by omega)
      have hcon : faithfulAndSharpApprox TP (H i) (H (i + 1)) := by
        by_cases hmp' : m i = p
        · rw [hmp'] at hcyc
          exact hB hp2 _ _ _ hle hcyc hy hPi
        · exact hA _ _ _ _ hmp hmp' hle hcyc hy hPi
      refine ⟨hcon.2, fun j hj => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · exact hW j hj
      · exact hcon.1
  have hfaith : ∀ g ∈ cyclotomicCharKer p, g ∉ H k → ∃ W : Cb, isFixedBySubgroup p (H k) W ∧ g • W ≠ W := by
    intro g hg hgk
    have hex : ∃ j, g ∉ H j := ⟨k, hgk⟩
    have hj : g ∉ H (Nat.find hex) := Nat.find_spec hex
    have hjk : Nat.find hex ≤ k := Nat.find_min' hex hgk
    have hj0 : Nat.find hex ≠ 0 := by
      intro h
      rw [h, h0] at hj
      exact hj hg
    obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hgj' : g ∈ H j' := by
      by_contra hn
      exact Nat.find_min hex (show j' < Nat.find hex by omega) hn
    rw [hj'] at hj hjk
    obtain ⟨W, hW, hmv⟩ := (hstep k le_rfl).2 j' (by omega)
    have hkj : H k ≤ H (j' + 1) := hanti (j' + 1) k hjk le_rfl
    exact ⟨W, fun τ hτ => hW τ (hkj hτ), hmv g hgj' hj⟩
  obtain ⟨S, hS0, hS⟩ := chain_reps hc k le_rfl
  rw [h0] at hS0 hS
  exact faith_core (le_inf hk (hle0 k le_rfl)) inf_le_right hS0 hS hfaith hσ0
    (fun h => hσ1 (inf_le_left (a := H1) h))

end Tilt

end

end AbsoluteGrothendieck.SenDataFromTilt.FieldOfNormsFaithful
