import Gln.Functoriality.Statements.Statements.Cuspidality.BasedRings
open scoped Classical
namespace TransferCuspidality.SelfTwistReducibleSym
variable {R : Type} [CommRing R] (B : TransferCuspidality.Based R)

theorem eqOfPos {x c : R} (hx : x ∈ B.C) (hc : c ∈ B.C) (h : 0 < B.ip c x) : c = x := by
  rw [B.orth c hc x hx] at h
  by_contra hne
  rw [if_neg hne] at h
  exact lt_irrefl _ h

theorem noHasC {x : R} (hx : x ∈ B.C) (hr : B.rk x ≠ 1) : ¬ B.ContainsCharacter x := by
  rintro ⟨χ, ⟨hχ, hχr⟩, hp⟩
  exact hr (eqOfPos B hx hχ hp ▸ hχr)

theorem key (hL : B.Lem) {π ω : R} {S : ℕ → R} (hT : B.Tow π ω S) (hTL : B.SymmetricTowerIdentities ω S) (k : ℕ)
    (hk : S k ∈ B.C) {η : R} (hη : B.Char η) (hne : η ≠ 1) (hfix : η * S k = S k) :
    ∃ i, 0 < i ∧ i ≤ k ∧ B.ContainsCharacter (S (2 * i)) := by
  obtain ⟨_, hωC, _, hωr, _, hS0, _, _, _⟩ := hT
  by_contra hno
  push Not at hno
  have hω : B.Char ω := ⟨hωC, hωr⟩
  have hωk : B.Char (ω ^ k) := (hL.chr ω hω).2.2.2.2.1 k
  have h1 : B.ip (S k) (S k) = 1 := by rw [B.orth _ hk _ hk, if_pos rfl]
  have h4 : ω ^ k * (S k * B.θ (S k)) = S k * S k := by
    calc ω ^ k * (S k * B.θ (S k)) = S k * (B.θ (S k) * ω ^ k) := by ring
    _ = S k * S k := by rw [hTL.du k]
  have h5 : B.ip (ω ^ k * η) (S k * S k) = 1 := by
    rw [← h4, (hL.chr _ hωk).2.2.2.2.2, ← B.adj, hfix, h1]
  rw [hTL.cg k k le_rfl, map_sum] at h5
  have hle : ∑ j ∈ Finset.range (k + 1), B.ip (ω ^ k * η) (ω ^ j * S (k + k - 2 * j)) ≤ 0 := by
    apply Finset.sum_nonpos
    intro j hj
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hωj : B.Char (ω ^ j) := (hL.chr ω hω).2.2.2.2.1 j
    have hsplit : ω ^ k * η = ω ^ j * (ω ^ (k - j) * η) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hjk]
    rw [hsplit, (hL.chr _ hωj).2.2.2.2.2]
    have hidx : k + k - 2 * j = 2 * (k - j) := by omega
    rw [hidx]
    rcases Nat.eq_zero_or_pos (k - j) with h0 | hpos
    · rw [h0, mul_zero, hS0, pow_zero, one_mul, B.orth η hη.1 1 B.one, if_neg hne]
    · have hχ : B.Char (ω ^ (k - j) * η) := by
        have := (hL.chr η hη).2.2.2.1 _ ((hL.chr ω hω).2.2.2.2.1 (k - j))
        rwa [mul_comm] at this
      have := hno (k - j) hpos (by omega)
      simp only [TransferCuspidality.Based.ContainsCharacter, not_exists, not_and, not_lt] at this
      exact this _ hχ
  omega

theorem hasCRank3 (hL : B.Lem) {x : R} (hxP : x ∈ B.Pos) (hxC : x ∉ B.C) (hr : B.rk x = 3) : B.ContainsCharacter x := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [map_zero] at hr
    omega
  obtain ⟨c, hc, hpos⟩ := hL.ex x hxP hx0
  have hrest := (hL.occ c hc x hxP).mp hpos
  have hrc := (B.dual c hc).2.2.2
  have hle := hL.rkLe c hc x hxP hpos
  have hrr := hL.rk0 (x - c) hrest
  have hsub : B.rk (x - c) = B.rk x - B.rk c := map_sub _ _ _
  by_cases h3 : B.rk c = 3
  · exact absurd (hle.2 (by omega) ▸ hc) hxC
  by_cases h1 : B.rk c = 1
  · exact ⟨c, ⟨hc, h1⟩, hpos⟩
  have hdC : x - c ∈ B.C := hrr.2.2 (by omega)
  refine ⟨x - c, ⟨hdC, by omega⟩, ?_⟩
  have hsplit : x = c + (x - c) := by ring
  have hn := hL.nonneg (x - c) (hL.ofC _ hdC) c (hL.ofC _ hc)
  have ho : B.ip (x - c) (x - c) = 1 := by rw [B.orth _ hdC _ hdC, if_pos rfl]
  have hs : B.ip (x - c) x = B.ip (x - c) c + B.ip (x - c) (x - c) := by
    rw [← map_add]; congr 1
  rw [hs, ho]
  omega

theorem shareC {ω : R} {S : ℕ → R} (hTL : B.SymmetricTowerIdentities ω S) (a b : ℕ) (ha : S a ∈ B.C) (hb : S b ∈ B.C)
    (hab : a ≠ b) : ¬ B.ContainsCharacter (S (a + b)) := by
  intro h
  obtain ⟨c, hc, d, hd, hc1, hd1, hcd⟩ := hTL.share a b h
  rw [eqOfPos B ha hc hc1, eqOfPos B hb hd hd1, hTL.rank, hTL.rank] at hcd
  omega

end TransferCuspidality.SelfTwistReducibleSym

namespace TransferCuspidality
open TransferCuspidality.SelfTwistReducibleSym in
theorem selfTwistReducibilityCriteria_holds : TransferCuspidality.SelfTwistReducibilityCriteria := by
  intro R _ B hL π ω S hT hTL
  obtain ⟨hπC, hωC, hπr, hωr, hθπ, hS0, hS1, hrec, hpos⟩ := id hT
  have hω : B.Char ω := ⟨hωC, hωr⟩
  have hS1C : S 1 ∈ B.C := hS1 ▸ hπC
  have hπ2 : π * π = S 2 + ω := by
    have h : π * S 1 = S 2 + ω * S 0 := hrec 0
    rwa [hS1, hS0, mul_one] at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro ⟨η, hη, hne, hfix⟩ hS2
    obtain ⟨i, hi0, hik, hc⟩ := key B hL hT hTL 1 hS1C hη hne
      (by rw [hS1]; exact hfix)
    obtain rfl : i = 1 := by omega
    exact noHasC B hS2 (by rw [hTL.rank]; omega) hc
  · intro hS2
    have hr2 : B.rk (S 2) = 3 := by rw [hTL.rank]; norm_num
    obtain ⟨χ, hχ, hχp⟩ := hasCRank3 B hL (hpos 2) hS2 hr2
    have hchrω := hL.chr ω hω
    have hθω : B.Char (B.θ ω) := hchrω.2.1
    have hηc : B.Char (χ * B.θ ω) := (hL.chr χ hχ).2.2.2.1 _ hθω
    have hc1 : B.ip (S (2 * 1)) (ω ^ 1) = 0 := (hTL.crit 1).mp hS1C 1 one_pos le_rfl
    rw [pow_one] at hc1
    refine ⟨χ * B.θ ω, hηc, ?_, ?_⟩
    · intro h1
      have : χ = ω := by
        calc χ = χ * (ω * B.θ ω) := by rw [hchrω.1, mul_one]
        _ = (χ * B.θ ω) * ω := by ring
        _ = ω := by rw [h1, one_mul]
      rw [this, hL.symm] at hχp
      have hc1' : B.ip (S 2) ω = 0 := hc1
      omega
    · have hmem : χ * B.θ ω * π ∈ B.C := (hL.chr _ hηc).2.2.1 π hπC
      apply eqOfPos B hπC hmem
      have e1 : ω * (χ * B.θ ω * π) = χ * π := by
        calc ω * (χ * B.θ ω * π) = χ * π * (ω * B.θ ω) := by ring
        _ = χ * π := by rw [hchrω.1, mul_one]
      have e2 : ω * π * B.θ π = S 2 + ω := by
        calc ω * π * B.θ π = π * (B.θ π * ω) := by ring
        _ = S 2 + ω := by rw [hθπ, hπ2]
      have hn := hL.nonneg χ (hL.ofC _ hχ.1) ω (hL.ofC _ hωC)
      have : B.ip (χ * B.θ ω * π) π = B.ip χ (S 2) + B.ip χ ω := by
        rw [← hchrω.2.2.2.2.2 (χ * B.θ ω * π) π, e1, B.adj, e2, map_add]
      omega
  · rintro hS2 ⟨η, hη, hne, hfix⟩ hS3
    obtain ⟨i, hi0, hik, hc⟩ := key B hL hT hTL 2 hS2 hη hne hfix
    interval_cases i
    · exact noHasC B hS2 (by rw [hTL.rank]; norm_num) hc
    · exact shareC B hTL 3 1 hS3 hS1C (by norm_num) hc
  · rintro hS3 ⟨η, hη, hne, hfix⟩ hS4
    have hS2 : S 2 ∈ B.C := (hTL.crit 2).mpr fun j hj hj2 => (hTL.crit 3).mp hS3 j hj (by omega)
    obtain ⟨i, hi0, hik, hc⟩ := key B hL hT hTL 3 hS3 hη hne hfix
    interval_cases i
    · exact noHasC B hS2 (by rw [hTL.rank]; norm_num) hc
    · exact shareC B hTL 3 1 hS3 hS1C (by norm_num) hc
    · exact shareC B hTL 4 2 hS4 hS2 (by norm_num) hc
  · rintro hS4 hS5 ⟨D, hDP, hD⟩ hS6
    have hchrω := hL.chr ω hω
    have hrD : B.rk D = 3 := by
      have h := hTL.rank 5
      rw [hD, map_mul, hπr] at h
      push_cast at h
      omega
    have hP : S 5 * B.θ π ∈ B.Pos := hL.posMul _ (hL.ofC _ hS5) _ (hL.posθ _ (hL.ofC _ hπC))
    have h1 : 0 < B.ip D (S 5 * B.θ π) := by
      rw [← B.adj, mul_comm D π, ← hD, B.orth _ hS5 _ hS5, if_pos rfl]
      norm_num
    obtain ⟨c, hc, hcD, hcS⟩ := hL.common D hDP _ hP h1
    have hrc := (hL.rkLe c hc D hDP hcD).1
    have hωc : ω * c ∈ B.C := hchrω.2.2.1 c hc
    have hωS4 : ω * S 4 ∈ B.C := hchrω.2.2.1 _ hS4
    have e : ω * (S 5 * B.θ π) = S 6 + ω * S 4 := by
      have h : π * S 5 = S 6 + ω * S 4 := hrec 4
      calc ω * (S 5 * B.θ π) = S 5 * (B.θ π * ω) := by ring
      _ = S 6 + ω * S 4 := by rw [hθπ, mul_comm, h]
    rw [← hchrω.2.2.2.2.2 c, e, map_add] at hcS
    have hrωc : B.rk (ω * c) = B.rk c := by rw [map_mul, hωr, one_mul]
    rcases lt_or_ge 0 (B.ip (ω * c) (S 6)) with h6 | h6
    · have := eqOfPos B hS6 hωc h6
      rw [this, hTL.rank] at hrωc
      push_cast at hrωc
      omega
    · have h4 : 0 < B.ip (ω * c) (ω * S 4) := by omega
      have := eqOfPos B hωS4 hωc h4
      rw [this, map_mul, hωr, one_mul, hTL.rank] at hrωc
      push_cast at hrωc
      omega
end TransferCuspidality
