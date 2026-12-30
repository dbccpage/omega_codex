import Gln.AnabelianGeometry.CoveringTowers.Exact.Deep.Annihilator

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.Tower.Exact.Deep

open Module IsLocalRing Filter

variable {k R H : Type*} [Field k] [CommRing R] [IsLocalRing R] [Algebra k R] [AddCommGroup H]
  [Module k H] [Module R H] [IsScalarTower k R H] {e : End k H} {σ : R ≃+* R}

theorem sub_one_pow_char_pow (p : ℕ) [Fact p.Prime] [CharP k p] (e : End k H) (j : ℕ) :
    (e - 1) ^ p ^ j = e ^ p ^ j - 1 := by
  simpa using congrArg (Polynomial.aeval e) (sub_pow_char_pow (.X : Polynomial k) 1 j (p := p))

theorem exists_order [IsNoetherianRing R] [Finite (R ⧸ maximalIdeal R)] (σ : R ≃+* R) :
    ∃ N ≠ 0, ∀ j, N ∣ j ↔ ∀ a, (σ ^ j) a - a ∈ maximalIdeal R ^ 2 := by
  have := Ideal.finite_quotient_pow (I := maximalIdeal R) (IsNoetherian.noetherian _) 2
  let τ : Equiv.Perm (R ⧸ maximalIdeal R ^ 2) := (Ideal.quotientEquiv _ _ σ <| by
    rw [Ideal.map_pow, Ideal.map_coe, map_ringEquiv_maximalIdeal]).toEquiv
  have (j : ℕ) (a : R) : (τ ^ j) (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ ((σ ^ j) a) := by
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ' τ, pow_succ' σ, Equiv.Perm.mul_apply, ih]; rfl
  refine ⟨orderOf τ, (orderOf_pos τ).ne', fun j => ?_⟩
  rw [orderOf_dvd_iff_pow_eq_one, Equiv.ext_iff, Ideal.Quotient.mk_surjective.forall]
  simp only [this, Equiv.Perm.one_apply, Ideal.Quotient.eq]

variable (he : ∀ (a : R) η, e (a • η) = σ a • e η)
include he

theorem sub_one_pow_apply_eq_zero (hσ : ∀ a, σ a - a ∈ maximalIdeal R ^ 2)
    (h : ∀ η ∈ socle k R H 1, e η = η) (n : ℕ) : ∀ η ∈ socle k R H n, ((e - 1) ^ n) η = 0 := by
  have key (n : ℕ) : ∀ η ∈ socle k R H (n + 1), e η - η ∈ socle k R H n := by
    induction n with
    | zero => exact fun η hη => by simp [h η hη]
    | succ n ih =>
      refine fun η hη => mem_socle_add.2 fun a ha => ?_
      convert sub_mem (ih _ (mem_socle_add.1 hη a ha))
        ((mem_socle_add (j := 2)).1 (apply_mem_socle he hη) _ (hσ a)) using 1
      rw [he]
      module
  induction n with
  | zero => simp
  | succ n ih => exact fun η hη => by rw [pow_succ]; exact ih _ (key n η hη)

variable [∀ n, FiniteDimensional k (socle k R H n)]

theorem finrank_socle_le {N n b : ℕ} (hN : ∀ η ∈ socle k R H n, (e ^ (N + 1)) η = η)
    (hb : ∀ j < N, ∃ a : R,
      finrank k ↥(socle k R H n ⊓ LinearMap.ker (Algebra.lsmul k k H (a - (σ ^ (j + 1)) a))) ≤ b) :
    finrank k (socle k R H n) ≤ N * b + 2 ^ N * finrank k (fixedSocle R e n) := by
  let A (c : ℕ → R) : End k H := ∑ j ∈ .range (N + 1), Algebra.lsmul k k H (c j) * e ^ j
  have hA (c η) : A c η = ∑ j ∈ .range (N + 1), c j • (e ^ j) η := LinearMap.sum_apply _ _ _
  have key (t : ℕ) (ht : t ≤ N) : ∃ c : ℕ → R, (∀ j < t, c (j + 1) = 0) ∧
      finrank k ↥(socle k R H n ⊓ LinearMap.ker (Algebra.lsmul k k H (c 0))) ≤ t * b ∧
      finrank k ((socle k R H n).map (A c)) ≤ 2 ^ t * finrank k (fixedSocle R e n) := by
    induction t with
    | zero =>
      refine ⟨1, by simp, by simp [End.one_eq_id], ?_⟩
      rw [pow_zero, one_mul]
      refine Submodule.finrank_mono ?_
      rintro _ ⟨η, hη, rfl⟩
      refine ⟨hA 1 η ▸ sum_mem fun j _ => smul_mem_socle _ (apply_mem_socle (pow_apply_smul he j) hη), ?_⟩
      change ((e - 1) * A 1) η = 0
      simp only [A, Pi.one_apply, map_one, one_mul, mul_geom_sum]
      exact sub_eq_zero.2 (hN η hη)
    | succ t ih =>
      obtain ⟨c, hc, hker, hmap⟩ := ih (by omega)
      obtain ⟨a, ha⟩ := hb t ht
      refine ⟨fun j => c j * ((σ ^ j) a - (σ ^ (t + 1)) a), fun j hj => ?_, ?_, ?_⟩
      · obtain hj | rfl := Nat.lt_succ_iff_lt_or_eq.1 hj
        exacts [mul_eq_zero_of_left (hc j hj) _, mul_eq_zero_of_right _ (sub_self _)]
      · rw [map_mul, Nat.succ_mul]
        exact (finrank_inf_ker_mul_le _ _ fun _ => smul_mem_socle _).trans (add_le_add hker ha)
      · rw [pow_succ' 2, mul_assoc, two_mul]
        refine (Submodule.finrank_mono ?_).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans
          (add_le_add hmap ((Submodule.finrank_map_le (Algebra.lsmul k k H ((σ ^ (t + 1)) a)) _).trans hmap)))
        rintro _ ⟨η, hη, rfl⟩
        have : A (fun j => c j * ((σ ^ j) a - (σ ^ (t + 1)) a)) η =
            A c (a • η) - (σ ^ (t + 1)) a • A c η := by
          simp only [hA, pow_apply_smul he, Finset.smul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by module
        rw [this]
        exact Submodule.sub_mem_sup ⟨_, smul_mem_socle a hη, rfl⟩ ⟨_, ⟨η, hη, rfl⟩, rfl⟩
  obtain ⟨c, hc, hker, hmap⟩ := key N le_rfl
  have : A c = Algebra.lsmul k k H (c 0) := LinearMap.ext fun η => by
    rw [hA, Finset.sum_range_succ',
      Finset.sum_eq_zero fun j hj => by rw [hc j (Finset.mem_range.1 hj), zero_smul], zero_add]
    rfl
  rw [this] at hmap
  exact (finrank_inf_ker_add_finrank_map _ _).ge.trans (add_le_add hker hmap)

theorem exists_growth (p : ℕ) [hp : Fact p.Prime] [CharP k p] [IsNoetherianRing R]
    [Finite (R ⧸ maximalIdeal R)] {d : ℕ} {X : Fin (d + 2) → R}
    (hX : Ideal.span (Set.range X) = maximalIdeal R)
    (hsocle : ∀ j : ℕ, (∀ a, (σ ^ j) a - a ∈ maximalIdeal R ^ 2) → ∀ η ∈ socle k R H 1, (e ^ j) η = η)
    (hdim : ∀ j ≠ 0, (p ^ j) ^ (d + 2) ≤ finrank k (socle k R H (p ^ (j + 1)))) :
    ∃ c, ∃ᶠ n in atTop, n ^ (d + 1) ≤ c * finrank k (fixedSocle R e n) := by
  obtain ⟨b, hb⟩ := exists_finrank_inf_socle_le k H hX 2
  obtain ⟨N, h0, hN⟩ := exists_order σ
  obtain ⟨v, _ | N, hpN, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd h0 p hp.1.ne_one
  · simp at hpN
  refine ⟨2 * p ^ (d + 2) * 2 ^ N * p ^ v, frequently_atTop.2 fun n₀ => ?_⟩
  obtain ⟨j, hj⟩ := exists_gt (n₀ + 2 * p ^ (d + 2) * N * b)
  obtain ⟨n, hn⟩ : ∃ n, n = p ^ (j + 1) := ⟨_, rfl⟩
  have hjn : j + 1 < n := hn ▸ Nat.lt_pow_self hp.1.one_lt
  refine ⟨n, by omega, ?_⟩
  have h₁ : n ^ (d + 2) ≤ p ^ (d + 2) * finrank k (socle k R H n) := by
    subst hn
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ (hdim j (by omega)))
  have h₂ := finrank_socle_le (pow_apply_smul he (p ^ v * n)) (N := N) (n := n) (b := n * b * n ^ d)
    (fun η hη => by
      have h := (hN _).1 dvd_rfl
      have := sub_one_pow_apply_eq_zero (pow_apply_smul he _) h (hsocle _ h) n η hη
      rw [hn, sub_one_pow_char_pow, ← hn, ← pow_mul, mul_right_comm, pow_mul] at this
      exact sub_eq_zero.1 this)
    fun i hi => by
      obtain ⟨a, ha⟩ := not_forall.1 <| mt (hN (p ^ v * n * (i + 1))).2 fun h => by
        rw [mul_assoc, Nat.mul_dvd_mul_iff_left (pow_pos hp.1.pos v), hn,
          (hp.1.coprime_pow_of_not_dvd hpN).dvd_mul_left] at h
        exact absurd (Nat.le_of_dvd i.succ_pos h) (by omega)
      rw [pow_mul, sub_mem_comm_iff] at ha
      have := hb _ ha 0 (LinearMap.ker (Algebra.lsmul k k H (a - ((σ ^ (p ^ v * n)) ^ (i + 1)) a)))
        (fun η hη => (bot_le : ⊥ ≤ socle k R H _) hη) n
      rw [socle_zero, inf_bot_eq, finrank_bot, zero_add, zero_add, inf_comm] at this
      exact ⟨a, this⟩
  have h₃ : finrank k (fixedSocle R (e ^ (p ^ v * n)) n) ≤ p ^ v * n * finrank k (fixedSocle R e n) := by
    have := finrank_inf_ker_pow_le (socle k R H n) (f := e - 1)
      (fun η hη => sub_mem (apply_mem_socle he hη) hη) (p ^ (v + (j + 1)))
    rwa [sub_one_pow_char_pow, pow_add p v, ← hn] at this
  have h₄ := Nat.mul_le_mul_right (n * n ^ d) (show 2 * p ^ (d + 2) * N * b ≤ n by omega)
  grw [h₂, h₃] at h₁
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < n by omega)
  simp only [pow_succ n] at h₁ ⊢
  linarith

end MainClauses.AnabelianReciprocity.Tower.Exact.Deep
