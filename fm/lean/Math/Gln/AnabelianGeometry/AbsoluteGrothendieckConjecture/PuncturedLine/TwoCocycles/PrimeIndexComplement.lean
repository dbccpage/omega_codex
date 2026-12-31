import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PuncturedLine.TwoCocycles.Complements

namespace AbsoluteGrothendieck.PuncturedLineInertia.TwoCocycles

variable {G A Γ : Type} [Group G] [CommGroup A] [MulDistribMulAction G A] [Group Γ]

theorem hc_mem_sup {N : Subgroup G} {σ : G} (hσ : σ ∈ Subgroup.normalizer (N : Set G)) (x : G) :
    x ∈ Subgroup.zpowers σ ⊔ N ↔ ∃ (i : ℤ) (n : G), n ∈ N ∧ σ ^ i * n = x := by
  rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _ (Subgroup.zpowers_le_of_mem hσ)]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, n, hn, rfl⟩
    exact ⟨i, n, hn, rfl⟩
  · rintro ⟨i, n, hn, rfl⟩
    exact ⟨_, ⟨i, rfl⟩, n, hn, rfl⟩

theorem hc_dvd {N : Subgroup G} {σ : G} {p : ℕ} (hp : p.Prime) (h1 : σ ∉ N) (h2 : σ ^ p ∈ N) (i : ℤ)
    (hi : σ ^ i ∈ N) : (p : ℤ) ∣ i := by
  by_contra h
  obtain ⟨a, b, hab⟩ := ((Nat.prime_iff_prime_int.mp hp).irreducible.coprime_iff_not_dvd).mpr h
  apply h1
  have : σ = (σ ^ p) ^ a * (σ ^ i) ^ b := by
    rw [← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, mul_comm _ a, mul_comm _ b, hab, zpow_one]
  rw [this]
  exact N.mul_mem (N.zpow_mem h2 a) (N.zpow_mem hi b)

theorem hc_step {π : Γ →* G} {ι : A →* Γ} (E : hc_Ext π ι) {N : Subgroup G} {S : Subgroup Γ} (hS : hc_Spl π N S)
    {σ : G} (hσ : σ ∈ Subgroup.normalizer (N : Set G)) {p : ℕ} (hp : p.Prime) (h1 : σ ∉ N) (h2 : σ ^ p ∈ N)
    (h90 : ∀ f : N → A, (∀ n m : N, f (n * m) = (n : G) • f m * f n) → ∃ e : A, ∀ n : N, (n : G) • e / e = f n)
    (hno : ∀ a : A, (∀ n ∈ N, n • a = a) → σ • a = a →
      ∃ β : A, (∀ n ∈ N, n • β = β) ∧ ∏ i ∈ Finset.range p, σ ^ i • β = a) :
    ∃ T : Subgroup Γ, hc_Spl π (Subgroup.zpowers σ ⊔ N) T := by
  obtain ⟨g, hg, hgn⟩ := hc_norm E hS hσ h90
  obtain ⟨s1, s2, s3⟩ := hS
  have hι : ∀ a : A, ι a ∈ S → a = 1 := fun a ha => E.inj (by rw [s3 _ ha (E.comp a), map_one])
  obtain ⟨s0, hs0, hps0⟩ := s2 _ h2
  obtain ⟨a, ha⟩ := E.ker (g ^ p * s0⁻¹) (by rw [map_mul, map_inv, map_pow, hg, hps0, mul_inv_cancel])
  have han : ι a ∈ Subgroup.normalizer (S : Set Γ) := by
    rw [ha]
    exact Subgroup.mul_mem _ (Subgroup.pow_mem _ hgn p) (Subgroup.le_normalizer (S.inv_mem hs0))
  have haN : ∀ n ∈ N, n • a = a := by
    intro n hn
    obtain ⟨s, hs, rfl⟩ := s2 n hn
    have h3 := (Subgroup.mem_normalizer_iff''.mp han s⁻¹).mp (S.inv_mem hs)
    have h4 : ι ((π s • a)⁻¹ * a) = s * ((ι a)⁻¹ * s⁻¹ * ι a) := by
      have h5 : ι (π s • a) = s * ι a * s⁻¹ := by rw [E.conj]; group
      rw [map_mul, map_inv, h5]; group
    exact inv_mul_eq_one.mp (hι _ (h4 ▸ S.mul_mem hs h3))
  have haσ : σ • a = a := by
    have h3 := (Subgroup.mem_normalizer_iff.mp hgn s0).mp hs0
    have h4 : ι (a⁻¹ * σ • a) = s0 * (g * s0 * g⁻¹)⁻¹ := by
      have h5 : ι (σ • a) = g * ι a * g⁻¹ := by rw [E.conj, hg]; group
      rw [map_mul, map_inv, h5, ha]; group
    exact (inv_mul_eq_one.mp (hι _ (h4 ▸ S.mul_mem hs0 (S.inv_mem h3)))).symm
  obtain ⟨β, hβN, hβ⟩ := hno a⁻¹ (fun n hn => by rw [smul_inv', haN n hn]) (by rw [smul_inv', haσ])
  have hβn : ι β ∈ Subgroup.normalizer (S : Set Γ) := by
    refine Subgroup.centralizer_le_normalizer _ (Subgroup.mem_centralizer_iff.mpr fun s hs => ?_)
    rw [E.conj, hβN _ (s1 s hs)]
  have hg'n : ι β * g ∈ Subgroup.normalizer (S : Set Γ) := Subgroup.mul_mem _ hβn hgn
  have hg' : π (ι β * g) = σ := by rw [map_mul, E.comp, hg, one_mul]
  have hg'p : (ι β * g) ^ p = s0 := by
    rw [hc_pow E, hg, hβ, map_inv, ha]; group
  refine ⟨Subgroup.zpowers (ι β * g) ⊔ S, fun x hx => ?_, fun x hx => ?_, fun x hx hx1 => ?_⟩
  · obtain ⟨i, s, hs, rfl⟩ := (hc_mem_sup hg'n x).mp hx
    exact (hc_mem_sup hσ _).mpr ⟨i, π s, s1 s hs, by rw [map_mul, map_zpow, hg']⟩
  · obtain ⟨i, n, hn, rfl⟩ := (hc_mem_sup hσ x).mp hx
    obtain ⟨s, hs, rfl⟩ := s2 n hn
    exact ⟨_, (hc_mem_sup hg'n _).mpr ⟨i, s, hs, rfl⟩, by rw [map_mul, map_zpow, hg']⟩
  · obtain ⟨i, s, hs, rfl⟩ := (hc_mem_sup hg'n x).mp hx
    refine s3 _ (S.mul_mem ?_ hs) hx1
    rw [map_mul, map_zpow, hg', mul_eq_one_iff_eq_inv] at hx1
    obtain ⟨j, rfl⟩ := hc_dvd hp h1 h2 i (hx1 ▸ N.inv_mem (s1 s hs))
    rw [zpow_mul, zpow_natCast, hg'p]
    exact S.zpow_mem hs0 j

theorem hc_next [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {N : Subgroup G} (hN : N < ⊤) :
    ∃ σ : G, σ ∈ Subgroup.normalizer (N : Set G) ∧ σ ∉ N ∧ σ ^ p ∈ N := by
  classical
  have := hG.isNilpotent
  obtain ⟨τ, hτ, hτN⟩ := SetLike.exists_of_lt (Group.normalizerCondition_of_isNilpotent N hN)
  have hex : ∃ k : ℕ, τ ^ p ^ k ∈ N := by
    obtain ⟨k, hk⟩ := hG τ
    exact ⟨k, hk ▸ N.one_mem⟩
  have h0 : Nat.find hex ≠ 0 := fun h => hτN (by simpa [h] using Nat.find_spec hex)
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨τ ^ p ^ j, Subgroup.pow_mem _ hτ _, Nat.find_min hex (by omega), ?_⟩
  rw [← pow_mul, ← pow_succ, ← Nat.succ_eq_add_one, ← hj]
  exact Nat.find_spec hex

theorem hc_split [Finite G] {p : ℕ} [Fact p.Prime] (hG : IsPGroup p G) {π : Γ →* G} {ι : A →* Γ} (E : hc_Ext π ι)
    (h90 : ∀ (N : Subgroup G) (f : N → A), (∀ n m : N, f (n * m) = (n : G) • f m * f n) →
      ∃ e : A, ∀ n : N, (n : G) • e / e = f n)
    (hno : ∀ (N : Subgroup G) (σ : G), σ ∈ Subgroup.normalizer (N : Set G) → σ ∉ N → σ ^ p ∈ N →
      ∀ a : A, (∀ n ∈ N, n • a = a) → σ • a = a →
      ∃ β : A, (∀ n ∈ N, n • β = β) ∧ ∏ i ∈ Finset.range p, σ ^ i • β = a) :
    ∃ s : G → Γ, (∀ x : G, π (s x) = x) ∧ ∀ x y : G, s (x * y) = s x * s y := by
  have key : ∀ N : Subgroup G, (∃ S : Subgroup Γ, hc_Spl π N S) → ∃ S : Subgroup Γ, hc_Spl π ⊤ S := by
    intro N
    induction N using WellFoundedGT.induction with
    | ind N ih =>
      rintro ⟨S, hS⟩
      rcases eq_top_or_lt_top N with rfl | hN
      · exact ⟨S, hS⟩
      · obtain ⟨σ, a1, a2, a3⟩ := hc_next hG hN
        refine ih _ (lt_of_le_of_ne le_sup_right fun h => a2 ?_)
          (hc_step E hS a1 Fact.out a2 a3 (h90 N) (hno N σ a1 a2 a3))
        rw [h]
        exact Subgroup.mem_sup_left (Subgroup.mem_zpowers σ)
  obtain ⟨S, -, h2, h3⟩ := key ⊥ ⟨⊥, fun s hs => by rw [Subgroup.mem_bot.mp hs, map_one]; exact Subgroup.one_mem _,
    fun n hn => ⟨1, Subgroup.one_mem _, by rw [Subgroup.mem_bot.mp hn, map_one]⟩, fun s hs _ => Subgroup.mem_bot.mp hs⟩
  choose s hsS hs using fun x : G => h2 x (Subgroup.mem_top x)
  refine ⟨s, hs, fun x y => inv_mul_eq_one.mp (h3 _ (S.mul_mem (S.inv_mem (hsS _)) (S.mul_mem (hsS _) (hsS _))) ?_)⟩
  rw [map_mul, map_inv, map_mul, hs, hs, hs, inv_mul_cancel]

end AbsoluteGrothendieck.PuncturedLineInertia.TwoCocycles
