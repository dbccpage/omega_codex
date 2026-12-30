import Mathlib

namespace AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂

theorem cosets_eq_pow_of_normal_prime_index {G : Type*} [Group G] {p : ℕ} [Fact p.Prime] {H' H'' : Subgroup G}
    (hN : ∀ g ∈ H', ∀ h ∈ H'', g * h * g⁻¹ ∈ H'') (hidx : H''.relIndex H' = p)
    {σ : G} (hσ : σ ∈ H') (hσn : σ ∉ H'') :
    (∀ g ∈ H', ∃ k : ℕ, (σ ^ k)⁻¹ * g ∈ H'') ∧
    (∀ a b : ℕ, (σ ^ a)⁻¹ * σ ^ b ∈ H'' ↔ a ≡ b [MOD p]) := by
  classical
  let K : Subgroup H' := H''.subgroupOf H'
  have hKn : K.Normal := ⟨fun n hn g => by
    rw [Subgroup.mem_subgroupOf] at hn ⊢
    simpa using hN g g.2 n hn⟩
  have hcard : Nat.card (H' ⧸ K) = p := hidx
  have : Finite (H' ⧸ K) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact (Fact.out : p.Prime).ne_zero)
  let s : H' ⧸ K := QuotientGroup.mk (⟨σ, hσ⟩ : H')
  have hs1 : s ≠ 1 := by
    intro h
    apply hσn
    have := (QuotientGroup.eq_one_iff _).1 h
    rwa [Subgroup.mem_subgroupOf] at this
  have hsp : s ^ p = 1 := by
    have h0 : s ^ Nat.card (H' ⧸ K) = 1 := pow_card_eq_one'
    rwa [hcard] at h0
  have hord : orderOf s = p := orderOf_eq_prime hsp hs1
  have hmk : ∀ k : ℕ, s ^ k = QuotientGroup.mk ((⟨σ, hσ⟩ : H') ^ k) := fun k => by
    rw [QuotientGroup.mk_pow]
  have hiff : ∀ a b : H', (QuotientGroup.mk a : H' ⧸ K) = QuotientGroup.mk b ↔
      ((a : G))⁻¹ * b ∈ H'' := by
    intro a b
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]; simp
  constructor
  · intro g hg
    have htop : Subgroup.zpowers s = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcard])
    have hm : (QuotientGroup.mk ⟨g, hg⟩ : H' ⧸ K) ∈ Submonoid.powers s := by
      rw [mem_powers_iff_mem_zpowers, htop]; trivial
    obtain ⟨k, hk0⟩ := hm
    have hk : s ^ k = QuotientGroup.mk (⟨g, hg⟩ : H') := hk0
    refine ⟨k, ?_⟩
    rw [hmk, hiff] at hk
    simpa using hk
  · intro a b
    rw [show (a ≡ b [MOD p]) ↔ s ^ a = s ^ b by rw [pow_eq_pow_iff_modEq, hord], hmk, hmk, hiff]
    simp

theorem exists_normal_relIndex_eq_of_isPGroup {Γ : Type*} [Group Γ] [Finite Γ] {p : ℕ} [hp : Fact p.Prime]
    (hP : IsPGroup p Γ) (Q : Subgroup Γ) (hQ : Q ≠ ⊥) :
    ∃ N : Subgroup Γ, N ≤ Q ∧ (∀ g ∈ Q, ∀ h ∈ N, g * h * g⁻¹ ∈ N) ∧ N.relIndex Q = p ∧
      Nat.card N < Nat.card Q := by
  obtain ⟨m, hm⟩ := (hP.to_subgroup Q).exists_card_eq
  cases m with
  | zero => exact absurd (Subgroup.eq_bot_of_card_eq Q (by simpa using hm)) hQ
  | succ m =>
    obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime (G := Q) p (n := m)
      (by rw [hm]; exact pow_dvd_pow p (Nat.le_succ m))
    have hidx : K.index = p := by
      have h1 := K.card_mul_index
      rw [hK, hm, pow_succ] at h1
      exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.out.pos m) h1
    have hmin : (Nat.card Q).minFac = p := by
      have h1 : Nat.card Q ≠ 1 := by
        rw [hm]; exact (Nat.one_lt_pow (Nat.succ_ne_zero m) hp.out.one_lt).ne'
      have h2 := Nat.minFac_prime h1
      have h3 : (Nat.card Q).minFac ∣ p ^ (m + 1) := hm ▸ Nat.minFac_dvd _
      exact (Nat.prime_dvd_prime_iff_eq h2 hp.out).1 (h2.dvd_of_dvd_pow h3)
    have hKn : K.Normal := Subgroup.normal_of_index_eq_minFac_card (by rw [hidx, hmin])
    refine ⟨K.map Q.subtype, Subgroup.map_subtype_le K, ?_, ?_, ?_⟩
    · intro g hg h hh
      obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.1 hh
      refine Subgroup.mem_map.2 ⟨⟨g, hg⟩ * k * ⟨g, hg⟩⁻¹, hKn.conj_mem k hk ⟨g, hg⟩, ?_⟩
      simp
    · show ((K.map Q.subtype).subgroupOf Q).index = p
      have e : (K.map Q.subtype).subgroupOf Q = K := by
        ext x
        rw [Subgroup.mem_subgroupOf]
        constructor
        · rintro ⟨y, hy, hyx⟩
          rwa [Subtype.ext hyx] at hy
        · intro hx
          exact ⟨x, hx, rfl⟩
      rw [e, hidx]
    · rw [Subgroup.card_map_of_injective Q.subtype_injective, hK, hm]
      exact Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self m)

end AbsoluteGrothendieck.InertiaProjectiveLifting.Hilbert90₂
