import Mathlib
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.SubringSeries
import Gln.AnabelianGeometry.Foundations.EllipticCurves.ChordModules.NormBounds
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem norm_le_of_hasSum_ultrametric₂ {S : Type} [NormedCommRing S] [IsUltrametricDist S] {ι : Type} {f : ι → S} {s : S}
    (h : HasSum f s) {c : ℝ} (hc : 0 ≤ c) (hf : ∀ i, ‖f i‖ ≤ c) : ‖s‖ ≤ c := by
  have hcl : IsClosed (Metric.closedBall (0 : S) c) := Metric.isClosed_closedBall
  have := hcl.mem_of_tendsto h (Eventually.of_forall fun F => by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact ultrametric_norm_finset_sum_le₂ inferInstance F f c hc fun i _ => hf i)
  rwa [Metric.mem_closedBall, dist_zero_right] at this

section D
variable {r : ℕ} {S K : Type} [NormedCommRing S] [NormedCommRing K] (L : Lr r S K)

theorem norm_coeff_mul_le_and_leading_sub_le (z w : K) (hz1 : ∀ j i, ‖L.co z j i‖ ≤ 1) (hw1 : ∀ j i, ‖L.co w j i‖ ≤ 1)
    (j : Fin (r + 1)) (N1 N2 : ℤ) (ρ' : ℝ) (hρ0 : 0 ≤ ρ') (hzl : ∀ i < N1, ‖L.co z j i‖ ≤ ρ')
    (hwl : ∀ i < N2, ‖L.co w j i‖ ≤ ρ') :
    (∀ n < N1 + N2, ‖L.co (z * w) j n‖ ≤ ρ') ∧ ‖L.co (z * w) j (N1 + N2) - L.co z j N1 * L.co w j N2‖ ≤ ρ' := by
  haveI := L.ul.1
  have hterm : ∀ n i, (i < N1 ∨ n - i < N2) → ‖L.co z j i * L.co w j (n - i)‖ ≤ ρ' := by
    intro n i hi
    rcases hi with hi | hi
    · rw [mul_comm]; exact norm_mul_le_of_le_one_of_le₄ (hw1 j _) (hzl i hi)
    · exact norm_mul_le_of_le_one_of_le₄ (hz1 j i) (hwl _ hi)
  refine ⟨fun n hn => norm_le_of_hasSum_ultrametric₂ (L.mu z w j n) hρ0 fun i => hterm n i (by omega), ?_⟩
  have h := (L.mu z w j (N1 + N2)).sub (hasSum_ite_eq N1 (L.co z j N1 * L.co w j (N1 + N2 - N1)))
  rw [show N1 + N2 - N1 = N2 by ring] at h
  refine norm_le_of_hasSum_ultrametric₂ h hρ0 fun i => ?_
  by_cases hi : i = N1
  · subst hi; simpa using hρ0
  · rw [if_neg hi, sub_zero]
    exact hterm _ i (by omega)
end D

section E
variable {l : ℕ} [Fact l.Prime] {k : FinitePadicSubfield l} {ρ : ℝ} {f r : ℕ} {R : Type} [NormedCommRing R] {P : HeightTwoPeriodRing k ρ f R}

def BaseFieldSubring (k : FinitePadicSubfield l) : Subring ℂ_[l] := k.1.toSubfield.toSubring

theorem isClosed_baseFieldSubring (k : FinitePadicSubfield l) : IsClosed (BaseFieldSubring k : Set ℂ_[l]) := by
  haveI : FiniteDimensional ℚ_[l] k.1.toSubalgebra.toSubmodule := k.2
  exact Submodule.closed_of_finiteDimensional k.1.toSubalgebra.toSubmodule

def RationalSeriesSubring (S : Sv P r) : Subring S.K := CoeffSubringSeries S.C (BaseFieldSubring k) (isClosed_baseFieldSubring k)

theorem isClosed_rationalSeriesSubring (S : Sv P r) : IsClosed (RationalSeriesSubring S : Set S.K) := isClosed_coeffSubringSeries _ _ _

theorem mem_rationalSeriesSubring_iff (S : Sv P r) {s : S.K} : s ∈ RationalSeriesSubring S ↔ ∀ j n, S.C.co s j n ∈ k.1 := Iff.rfl

theorem const_mem_rationalSeriesSubring (S : Sv P r) {c : ℂ_[l]} (hc : c ∈ k.1) : S.C.c c ∈ RationalSeriesSubring S := fun j n => by
  show S.C.co (S.C.c c) j n ∈ k.1
  rw [S.C.cs]; split_ifs
  · exact hc
  · exact k.1.zero_mem

theorem inverse_mem_Ph (S : Sv P r) {s y : S.K} (hs : s ∈ RationalSeriesSubring S) (hsn : ‖s‖ ≤ 1) (hy : s * y = 1)
    (hyn : ‖y‖ ≤ 1) : y ∈ RationalSeriesSubring S := by
  haveI := S.C.ul.1
  have hρ0 := heightTwoPeriodRing_radius_nonneg P
  have hρ1 : ρ < 1 := P.ul.2.2.2.1
  have hs1 : ∀ j i, ‖S.C.co s j i‖ ≤ 1 := fun j i => ((S.C.nr s 1 zero_le_one).1 hsn) j i
  have hy1 : ∀ j i, ‖S.C.co y j i‖ ≤ 1 := fun j i => ((S.C.nr y 1 zero_le_one).1 hyn) j i
  have hlead : ∀ j, ∃ N, ‖S.C.co s j N‖ = 1 ∧ ∀ i < N, ‖S.C.co s j i‖ ≤ ρ := by
    intro j
    have hex : ∃ i, ‖S.C.co s j i‖ = 1 := by
      by_contra hne
      push_neg at hne
      have hsm : ∀ i, ‖S.C.co s j i‖ ≤ ρ := fun i =>
        norm_le_radius_of_lt_one P (hs j i) (lt_of_le_of_ne (hs1 j i) (hne i))
      have h1 := norm_le_of_hasSum_ultrametric₂ (S.C.mu s y j 0) hρ0 fun i =>
        (by rw [mul_comm]; exact norm_mul_le_of_le_one_of_le₄ (hy1 j _) (hsm i))
      rw [hy, laurent_coeff_one S.C.toLr] at h1
      simp at h1
      linarith
    have hbd : ∃ b, ∀ i, ‖S.C.co s j i‖ = 1 → b ≤ i := by
      have ht := ((S.C.rg (S.C.co s)).1 ⟨s, rfl⟩).2 j
      have hev := (ht.eventually (Metric.ball_mem_nhds (0 : ℂ_[l]) one_pos))
      obtain ⟨M, hM⟩ := Filter.eventually_atBot.1 hev
      refine ⟨M, fun i hi => ?_⟩
      by_contra hlt
      push_neg at hlt
      have := hM i hlt.le
      simp only [Metric.mem_ball, dist_zero_right] at this
      linarith
    obtain ⟨N, hN, hmin⟩ := Int.exists_least_of_bdd hbd hex
    refine ⟨N, hN, fun i hi => norm_le_radius_of_lt_one P (hs j i) (lt_of_le_of_ne (hs1 j i) fun h => ?_)⟩
    have := hmin i h
    omega
  choose N hN hNl using hlead
  obtain ⟨y', hy'T, hy', -⟩ := exists_inv_mem_subring_series_of_leading S.C (BaseFieldSubring k) (isClosed_baseFieldSubring k) s hs N ρ hρ0 hρ1
    (fun j => by
      have hne : S.C.co s j (N j) ≠ 0 := by
        intro h0; have h' := hN j; rw [h0, norm_zero] at h'; exact zero_ne_one h'
      refine ⟨(S.C.co s j (N j))⁻¹, k.1.inv_mem (hs j (N j)), mul_inv_cancel₀ hne, ?_⟩
      rw [norm_inv, hN j, inv_one])
    hs1 (fun j i hi => hNl j i hi)
  have : y = y' := by
    calc y = y * (s * y') := by rw [hy', mul_one]
      _ = (s * y) * y' := by ring
      _ = y' := by rw [hy, one_mul]
  rw [this]; exact hy'T
end E

end PadicSections.G.LocalCurveModels
