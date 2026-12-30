import Gln.AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.DivisibleElements.GaloisIsometry

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open scoped Classical
open IntermediateField
variable {p : ℕ} [Fact p.Prime]

theorem norm_le_of_mem_adjoin_rootOfUnity (L : IntermediateField ℚ_[p] (PadicAlgCl p)) {ρ : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ρ) {N : ℕ} (hN : ¬ p ∣ N) {ω : PadicAlgCl p}
    (hω : ω ^ N = 1) {x : PadicAlgCl p} (hx : x ∈ L⟮ω⟯) (h1 : ‖x‖ < 1) : ‖x‖ ≤ ρ := by
  have hN0 : N ≠ 0 := by rintro rfl; simp at hN
  have : FiniteDimensional L L⟮ω⟯ := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral ω)
  have hn : ‖ω‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) hN0).1 (by
    rw [← norm_pow, hω, norm_one])
  have hω0 : ω ≠ 0 := by rintro rfl; simp at hn
  let w : L⟮ω⟯ := AdjoinSimple.gen L ω
  have hw : w ^ N = 1 := Subtype.ext hω
  let y : L⟮ω⟯ := ⟨x, hx⟩
  have hiso : ∀ (σ : L⟮ω⟯ →ₐ[L] PadicAlgCl p) (z : L⟮ω⟯), ‖σ z‖ = ‖(z : PadicAlgCl p)‖ :=
    fun σ z => norm_algHom_eq_norm_algHom (σ.restrictScalars ℚ_[p]) ((L⟮ω⟯).val.restrictScalars ℚ_[p]) z
  have hc : ∀ i : ℕ, ‖∑ σ : L⟮ω⟯ →ₐ[L] PadicAlgCl p, σ (y * w ^ i)‖ ≤ ρ := fun i => by
    apply hρ
    · rw [← trace_eq_sum_embeddings]; exact Subtype.property _
    · refine lt_of_le_of_lt (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg x)
        fun σ _ => ?_) h1
      rw [hiso]
      show ‖x * ω ^ i‖ ≤ _
      simp [hn]
  have e : ∑ i ∈ Finset.range N, (∑ σ : L⟮ω⟯ →ₐ[L] PadicAlgCl p, σ (y * w ^ i)) * ω⁻¹ ^ i
      = N * x := by
    simp only [Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_eq_single (L⟮ω⟯).val]
    · rw [Finset.sum_congr rfl (g := fun _ => x)]
      · simp
      · intro i _
        show x * ω ^ i * ω⁻¹ ^ i = x
        rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ hω0, one_pow, mul_one]
    · intro σ _ hσ
      have h2 : σ w * ω⁻¹ ≠ 1 := by
        intro h
        apply hσ
        rw [mul_inv_eq_one₀ hω0] at h
        refine (adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := L) ω)).algHom_ext ?_
        exact h
      have h3 : (σ w * ω⁻¹) ^ N = 1 := by
        rw [mul_pow, ← map_pow, hw, map_one, inv_pow, hω]; simp
      have h4 := geom_sum_eq h2 N
      rw [h3, sub_self, zero_div] at h4
      simp only [map_mul, map_pow, mul_assoc, ← mul_pow, ← Finset.mul_sum, h4, mul_zero]
    · simp
  have : ‖(N : PadicAlgCl p) * x‖ ≤ ρ := by
    rw [← e]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hρ0 fun i _ => ?_
    simpa [hn, -map_mul] using hc i
  rwa [norm_mul, padicAlgCl_norm_natCast_eq_one hN, one_mul] at this

theorem exists_norm_gap_fixed_by_inertia (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    ∃ ρ : ℝ, ρ < 1 ∧ ‖(p : PadicAlgCl p)‖ ≤ ρ ∧
      ∀ x, (∀ σ ∈ InertiaFixingSet L ∅, σ x = x) → ‖x‖ < 1 → ‖x‖ ≤ ρ := by
  obtain ⟨ρ, h1, hρ⟩ := disc_base L
  have hp := hρ p (_root_.natCast_mem L p) padicAlgCl_norm_prime_lt_one₂
  refine ⟨ρ, h1, hp, fun x hx hx1 => ?_⟩
  let S : Set (PadicAlgCl p) := {ω | ∃ N, ¬ p ∣ N ∧ ω ^ N = 1}
  have : IsAlgClosure L (PadicAlgCl p) := ⟨inferInstance, inferInstance⟩
  have hxS : x ∈ adjoin L S := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup (adjoin L S)]
    intro ⟨σ, hσ⟩
    refine hx σ ⟨by simp, fun z hz => ?_⟩
    rcases hz.lt_or_eq with hz | hz
    · exact padicAlgCl_norm_sub_le_max.trans_lt (by rw [norm_algEquiv_apply_padicAlgCl]; simpa using hz)
    · obtain ⟨N, ω, hN, hω, h⟩ := exists_teichmuller_rootOfUnity_near hz
      have e : σ ω = ω := hσ ⟨ω, subset_adjoin L S ⟨N, hN, hω⟩⟩
      have : σ z - z = σ (z - ω) - (z - ω) := by rw [map_sub, e]; ring
      rw [this]
      exact padicAlgCl_norm_sub_le_max.trans_lt (by rw [norm_algEquiv_apply_padicAlgCl]; simpa using h)
  obtain ⟨T, hT, hxT⟩ := exists_finset_of_mem_adjoin hxS
  have hT2 : ∀ t ∈ T, ∃ N, ¬ p ∣ N ∧ t ^ N = 1 := fun t ht => hT ht
  choose! n hn using hT2
  have hN : ¬ p ∣ ∏ t ∈ T, n t := by
    rw [(Nat.Prime.prime Fact.out).dvd_finsetProd_iff]
    rintro ⟨t, ht, h⟩
    exact (hn t ht).1 h
  have : NeZero (∏ t ∈ T, n t) := ⟨fun h => hN (h ▸ dvd_zero p)⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (∏ t ∈ T, n t)
  refine norm_le_of_mem_adjoin_rootOfUnity L ((norm_nonneg _).trans hp) hρ hN hζ.pow_eq_one ?_ hx1
  refine adjoin_le_iff.2 (fun t ht => ?_) hxT
  obtain ⟨k, hk⟩ := Finset.dvd_prod_of_mem n ht
  obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one (ξ := t) (by rw [hk, pow_mul, (hn t ht).2, one_pow])
  exact pow_mem (mem_adjoin_simple_self _ ζ) i

theorem eq_zero_and_eq_one_of_inertia_fixed_divisible (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L]
    {A : PadicAlgCl p} (hA : ∀ k, ∃ m ≥ k, ∃ y, (∀ σ ∈ InertiaFixingSet L ∅, σ y = y) ∧ y ^ p ^ m = A) :
    (‖A‖ < 1 → A = 0) ∧ (‖A - 1‖ < 1 → A = 1) := by
  obtain ⟨ρ, h1, hp, hρ⟩ := exists_norm_gap_fixed_by_inertia L
  have h0 : 0 ≤ ρ := (norm_nonneg _).trans hp
  have lim : ∀ B : PadicAlgCl p, (∀ k : ℕ, ‖B‖ ≤ ρ ^ k) → B = 0 := fun B hB =>
    norm_le_zero_iff.1 (ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1) hB)
  refine ⟨fun h => lim _ fun k => ?_, fun h => sub_eq_zero.1 (lim _ fun k => ?_)⟩
  · obtain ⟨m, hm, y, hy, rfl⟩ := hA k
    rw [norm_pow] at h ⊢
    have h2 := hρ y hy (lt_of_pow_lt_pow_left₀ (p ^ m) zero_le_one (by simpa using h))
    calc _ ≤ ρ ^ p ^ m := by gcongr
      _ ≤ ρ ^ k := pow_le_pow_of_le_one h0 h1.le
        (hm.le.trans (Nat.lt_pow_self (Fact.out : p.Prime).one_lt).le)
  · obtain ⟨m, hm, y, hy, rfl⟩ := hA k
    have h2 := hρ (y - 1) (fun σ hσ => by rw [map_sub, hy σ hσ, map_one]) (norm_sub_one_lt_one_of_pow_prime_pow₅ m h)
    exact (norm_pow_prime_pow_sub_one_le_pow h1.le hp h2 m).trans (pow_le_pow_of_le_one h0 h1.le (by omega))

theorem isOfFinOrder_of_inertia_fixed_divisible (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L]
    {A : PadicAlgCl p} (h0 : A ≠ 0)
    (hA : ∀ k, ∃ m ≥ k, ∃ y, (∀ σ ∈ InertiaFixingSet L ∅, σ y = y) ∧ y ^ p ^ m = A) : IsOfFinOrder A := by
  have hz : ∀ n : ℤ, ∀ k, ∃ m ≥ k, ∃ y, (∀ σ ∈ InertiaFixingSet L ∅, σ y = y) ∧ y ^ p ^ m = A ^ n := by
    intro n k
    obtain ⟨m, hm, y, hy, rfl⟩ := hA k
    refine ⟨m, hm, y ^ n, fun σ hσ => by rw [map_zpow₀, hy σ hσ], ?_⟩
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]
  have hn : ‖A‖ = 1 := by
    rcases lt_trichotomy ‖A‖ 1 with h | h | h
    · exact absurd ((eq_zero_and_eq_one_of_inertia_fixed_divisible L hA).1 h) h0
    · exact h
    · exact absurd ((eq_zero_and_eq_one_of_inertia_fixed_divisible L (hz (-1))).1 (by simpa using inv_lt_one_of_one_lt₀ h))
        (by simpa using h0)
  obtain ⟨N, hN, h⟩ := exists_norm_pow_sub_one_lt_one₃ hn
  have := (eq_zero_and_eq_one_of_inertia_fixed_divisible L (hz N)).2 (by simpa using h)
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨N, Nat.pos_of_ne_zero hN, by simpa using this⟩

theorem exists_rootOfUnity_moved_by_inertia (L : IntermediateField ℚ_[p] (PadicAlgCl p)) [FiniteDimensional ℚ_[p] L] :
    ∃ (n : ℕ) (ξ : PadicAlgCl p), ξ ^ p ^ n = 1 ∧ ∃ τ ∈ InertiaFixingSet L ∅, τ ξ ≠ ξ := by
  by_contra hc
  push Not at hc
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) p
  refine hζ.ne_one (Fact.out : p.Prime).one_lt ((eq_zero_and_eq_one_of_inertia_fixed_divisible L fun k => ⟨k, le_rfl, ?_⟩).2
    (norm_sub_one_lt_one_of_pow_prime₂ (by simp [hζ.pow_eq_one])))
  obtain ⟨y, hy⟩ := IsAlgClosed.exists_pow_nat_eq ζ (pow_pos (Fact.out : p.Prime).pos k)
  exact ⟨y, hc (k + 1) y (by rw [pow_succ, pow_mul, hy, hζ.pow_eq_one]), hy⟩

theorem commutator_mem_inertia_fixing {L : IntermediateField ℚ_[p] (PadicAlgCl p)} {A : Set (PadicAlgCl p)}
    {σ τ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p} (hτ : τ ∈ InertiaFixingSet L ∅)
    (h : ∀ a ∈ A, τ (σ a) = σ (τ a)) : (σ * τ)⁻¹ * (τ * σ) ∈ InertiaFixingSet L A := by
  have e : ∀ x, (σ * τ) (((σ * τ)⁻¹ * (τ * σ)) x) = τ (σ x) := fun x => by
    rw [← AlgEquiv.mul_apply, mul_inv_cancel_left]; rfl
  refine ⟨fun a ha => (σ * τ).injective ((e a).trans (h a ha)), fun x hx => ?_⟩
  rw [← norm_algEquiv_apply_padicAlgCl (σ * τ), map_sub, e]
  have : τ (σ x) - (σ * τ) x = (τ (σ x) - σ x) - σ (τ x - x) := by
    rw [map_sub, AlgEquiv.mul_apply]; ring
  rw [this]
  exact padicAlgCl_norm_sub_le_max.trans_lt (max_lt (hτ.2 _ (by rwa [norm_algEquiv_apply_padicAlgCl])) (by rw [norm_algEquiv_apply_padicAlgCl]; exact hτ.2 x hx))

theorem rootsMovedByInertia_holds : RootsMovedByInertia := by
  intro p _ L _ a b ha ha0 hfin hb
  have hp : p.Prime := Fact.out
  by_contra hc
  push Not at hc
  obtain ⟨n, ξ, hξ, τ, hτ, hne⟩ := exists_rootOfUnity_moved_by_inertia L
  apply hfin
  suffices h : IsOfFinOrder ((a ^ b) ^ p ^ n) from
    (h.of_pow (pow_ne_zero _ hp.ne_zero)).of_pow hb
  refine isOfFinOrder_of_inertia_fixed_divisible L (by simp [ha0]) fun k => ?_
  obtain ⟨m, hm, r, hr, hs⟩ := hc (max k n)
  refine ⟨m, (le_max_left _ _).trans hm, ?_⟩
  have hA : (r ^ b) ^ p ^ m = a ^ b := by rw [← pow_mul, mul_comm, pow_mul, hr]
  have hA0 : a ^ b ≠ 0 := pow_ne_zero _ ha0
  have hAf : ∀ σ : PadicAlgCl p ≃ₐ[L] PadicAlgCl p, σ (a ^ b) = a ^ b := fun σ =>
    σ.commutes (⟨a ^ b, pow_mem ha b⟩ : L)
  generalize r ^ b = s at hs hA
  generalize a ^ b = A at hA hA0 hAf
  have hs0 : s ≠ 0 := by
    rintro rfl
    exact hA0 (by rw [← hA, zero_pow (pow_ne_zero _ hp.ne_zero)])
  have : NeZero (p ^ m) := ⟨pow_ne_zero _ hp.ne_zero⟩
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot (PadicAlgCl p) (p ^ m)
  obtain ⟨c, -, hc⟩ := hζ.eq_pow_of_pow_eq_one (ξ := τ ζ) (by rw [← map_pow, hζ.pow_eq_one, map_one])
  have hτc : ∀ x, x ^ p ^ m = 1 → τ x = x ^ c := fun x hx => by
    obtain ⟨i, -, rfl⟩ := hζ.eq_pow_of_pow_eq_one hx
    rw [map_pow, ← hc, ← pow_mul, ← pow_mul, mul_comm]
  have hτ0 : τ s ≠ 0 := by simpa using hs0
  have hy : ∀ σ ∈ InertiaFixingSet L ∅, σ (s ^ c / τ s) = s ^ c / τ s := fun σ hσ => by
    have h1 := hs _ (commutator_mem_inertia_fixing (A := {x | x ^ p ^ m = 1}) (σ := σ) hτ fun x hx => by
      have hx : x ^ p ^ m = 1 := hx
      rw [hτc x hx, hτc (σ x) (by rw [← map_pow, hx, map_one]), map_pow])
    have h2 : σ (τ s) = τ (σ s) := by
      conv_lhs => rw [← h1, ← AlgEquiv.mul_apply, ← AlgEquiv.mul_apply, mul_inv_cancel_left]
      rfl
    have h3 := hτc (σ s / s) (by rw [div_pow, ← map_pow, hA, hAf, div_self hA0])
    have h4 : σ s ≠ 0 := by simpa using hs0
    rw [map_div₀, div_eq_iff hτ0] at h3
    rw [map_div₀, h2, h3, map_pow, div_pow]
    field_simp
  have hyp : (s ^ c / τ s) ^ p ^ m = A ^ ((c : ℤ) - 1) := by
    rw [div_pow, ← map_pow, hA, hAf, ← pow_mul, mul_comm, pow_mul, hA, zpow_sub₀ hA0]; simp
  generalize s ^ c / τ s = y at hy hyp
  have hg : Int.gcd ((c : ℤ) - 1) ((p ^ m : ℕ) : ℤ) ∣ p ^ n := by
    have h1 : Int.gcd ((c : ℤ) - 1) ((p ^ m : ℕ) : ℤ) ∣ p ^ m :=
      Int.natCast_dvd_natCast.1 (Int.gcd_dvd_right _ _)
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hp).1 h1
    rw [hj]
    refine pow_dvd_pow _ (not_lt.1 fun hlt => hne ?_)
    have h2 : ((p ^ n : ℕ) : ℤ) ∣ (c : ℤ) - 1 :=
      (Int.natCast_dvd_natCast.2 (hj ▸ pow_dvd_pow p hlt.le)).trans (Int.gcd_dvd_left _ _)
    obtain ⟨u, hu⟩ := h2
    obtain ⟨v, hv⟩ := pow_dvd_pow p ((le_max_right k n).trans hm)
    have hξ0 : ξ ≠ 0 := by
      rintro rfl
      exact hne (map_zero _)
    rw [hτc ξ (by rw [hv, pow_mul, hξ, one_pow]), ← zpow_natCast, sub_eq_iff_eq_add.1 hu,
      zpow_add₀ hξ0, zpow_mul, zpow_natCast, hξ]
    simp
  obtain ⟨h, hh⟩ := hg
  have hb := Int.gcd_eq_gcd_ab ((c : ℤ) - 1) ((p ^ m : ℕ) : ℤ)
  generalize Int.gcdA _ _ = u at hb
  generalize Int.gcdB _ _ = v at hb
  refine ⟨(y ^ u * A ^ v) ^ h, fun σ hσ => by
    rw [map_pow, map_mul, map_zpow₀, map_zpow₀, hy σ hσ, hAf], ?_⟩
  rw [hh, ← pow_mul, mul_comm h, pow_mul, pow_mul]
  congr 1
  rw [← zpow_natCast A, hb, zpow_add₀ hA0, zpow_mul, ← hyp, mul_pow, ← zpow_natCast,
    ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_mul, mul_comm u, mul_comm v]

theorem exists_inertia_moving_root_of_prime : ∃ m₀, ∀ m ≥ m₀, ∀ r : PadicAlgCl p, r ^ p ^ m = p →
    ∃ σ ∈ InertiaFixingSet (⊥ : IntermediateField ℚ_[p] (PadicAlgCl p)) {x | x ^ p ^ m = 1},
      σ (r ^ 1) ≠ r ^ 1 :=
  rootsMovedByInertia_holds p ⊥ p 1 (_root_.natCast_mem _ p) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
    (fun h => by
      obtain ⟨n, hn, e⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      have := congrArg norm e
      rw [norm_pow, norm_one, pow_eq_one_iff_of_nonneg (norm_nonneg _) hn.ne'] at this
      exact padicAlgCl_norm_prime_lt_one₂.ne this) one_ne_zero

end ProPGrothendieck.AbsoluteGenusZero
