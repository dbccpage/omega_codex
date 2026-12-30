import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Curves.LemmasTwentyOne.Section14.Part03

noncomputable section
namespace ProPGrothendieck.CurveTowers.U
open Filter N

section
variable {p : ℕ} [hp : Fact p.Prime] {Ω : Type} [Field Ω] [Algebra (PadicAlgCl p) Ω] {v : AbsoluteValue Ω ℝ} {L : LimitField₂ p v}
  {a b : ℕ → PadicAlgCl p} {k k' : L.K}

theorem lc_unique (h : L.Lc a k) (h' : L.Lc a k') : k = k' := by
  obtain ⟨_, rfl⟩ := h
  obtain ⟨_, rfl⟩ := h'
  rfl

theorem mapsIntoFinitePadicExtension_of_algebraMap (x : L.A) (h : ∀ n, x.1 n = algebraMap _ _ (a n)) (e : L.r x = k) : L.Lc a k := by
  obtain ⟨x, hx⟩ := x
  obtain rfl : x = fun n => algebraMap _ _ (a n) := funext h
  exact ⟨hx, e⟩

theorem lc_sub₂ (h : L.Lc a k) (h' : L.Lc b k') : L.Lc (fun n => a n - b n) (k - k') := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', rfl⟩ := h'
  exact mapsIntoFinitePadicExtension_of_algebraMap (⟨_, h⟩ - ⟨_, h'⟩) (fun n => by simp) (map_sub _ _ _)

theorem lc_mul₂ (h : L.Lc a k) (h' : L.Lc b k') : L.Lc (fun n => a n * b n) (k * k') := by
  obtain ⟨h, rfl⟩ := h
  obtain ⟨h', rfl⟩ := h'
  exact mapsIntoFinitePadicExtension_of_algebraMap (⟨_, h⟩ * ⟨_, h'⟩) (fun n => by simp) (map_mul _ _ _)

theorem lc_pow₂ (h : L.Lc a k) (s : ℕ) : L.Lc (fun n => a n ^ s) (k ^ s) := by
  obtain ⟨h, rfl⟩ := h
  exact mapsIntoFinitePadicExtension_of_algebraMap (⟨_, h⟩ ^ s) (fun n => by simp) (map_pow _ _ _)

theorem lc_one₂ : L.Lc (fun _ => 1) 1 := mapsIntoFinitePadicExtension_of_algebraMap 1 (fun n => by simp) (map_one _)

theorem lc_zero₂ : L.Lc (fun _ => 0) 0 := mapsIntoFinitePadicExtension_of_algebraMap 0 (fun n => by simp) (map_zero _)

theorem lc_inv₂ (h : L.Lc a k) (h0 : k ≠ 0) : L.Lc (fun n => (a n)⁻¹) k⁻¹ := by
  obtain ⟨h, rfl⟩ := h
  have hn := L.nrm ⟨_, h⟩
  have hk := norm_pos_iff.2 h0
  have hm : (fun n => algebraMap _ Ω (a n)⁻¹) ∈ L.A := by
    refine (L.mem _).2 ⟨‖L.r ⟨_, h⟩‖⁻¹ + 1, ((hn.inv₀ hk.ne').eventually_le_const (lt_add_one _)).mono fun n h2 => ?_⟩
    simpa using h2
  refine ⟨hm, ?_⟩
  have h1 := L.nrm (⟨_, h⟩ * ⟨_, hm⟩ - 1)
  have h2 : (fun n => v ((⟨_, h⟩ * ⟨_, hm⟩ - 1 : L.A).1 n) ^ p ^ n) =ᶠ[L.F] fun _ => 0 := by
    filter_upwards [hn.eventually_const_lt hk] with n h3
    have hq : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
    have h4 : algebraMap _ Ω (a n) ≠ 0 := by
      intro h5
      simp [h5, zero_pow hq] at h3
    simp [h4, hp.out.ne_zero]
  have h3 := tendsto_nhds_unique (h1.congr' h2) tendsto_const_nhds
  rw [norm_eq_zero, map_sub, map_mul, map_one, sub_eq_zero] at h3
  exact eq_inv_of_mul_eq_one_right h3

theorem tendsto_norm_pow_prime_pow_of_lc (hv : ∀ c : PadicAlgCl p, v (algebraMap _ Ω c) = ‖c‖) (h : L.Lc a k) :
    Tendsto (fun n => ‖a n‖ ^ p ^ n) L.F (nhds ‖k‖) := by
  obtain ⟨h, rfl⟩ := h
  simpa [hv] using L.nrm ⟨_, h⟩

variable (L) (H : ℕ → OpenSubgroup (PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p))

def lfF : Subfield L.K where
  carrier := {k | ∃ a : ℕ → PadicAlgCl p, (∀ᶠ n in atTop, ∀ σ ∈ H n, σ (a n) = a n) ∧ L.Lc a k}
  mul_mem' := by
    rintro _ _ ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    refine ⟨_, ?_, lc_mul₂ h h'⟩
    filter_upwards [ha, hb] with n h1 h2 σ hσ
    rw [map_mul, h1 σ hσ, h2 σ hσ]
  one_mem' := ⟨_, by simp, lc_one₂⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, h⟩ ⟨b, hb, h'⟩
    refine ⟨_, ?_, by simpa only [zero_sub, sub_neg_eq_add] using lc_sub₂ h (lc_sub₂ lc_zero₂ h')⟩
    filter_upwards [ha, hb] with n h1 h2 σ hσ
    rw [map_add, h1 σ hσ, h2 σ hσ]
  zero_mem' := ⟨_, by simp, lc_zero₂⟩
  neg_mem' := by
    rintro _ ⟨a, ha, h⟩
    refine ⟨_, ?_, by simpa only [zero_sub] using lc_sub₂ lc_zero₂ h⟩
    filter_upwards [ha] with n h1 σ hσ
    rw [map_neg, h1 σ hσ]
  inv_mem' := by
    rintro k ⟨a, ha, h⟩
    by_cases h0 : k = 0
    · exact ⟨fun _ => 0, by simp, by simpa [h0] using lc_zero₂⟩
    refine ⟨_, ?_, lc_inv₂ h h0⟩
    filter_upwards [ha] with n h1 σ hσ
    rw [map_inv₀, h1 σ hσ]

theorem f0_le_lfF : L.F0 H ≤ lfF L H := Subfield.closure_le.2 fun _ ⟨a, ha, h⟩ => ⟨a, ha.2, h⟩

variable {L H}

theorem exists_ne_norm_sub_lt_of_mem_lfF (hv : ∀ c : PadicAlgCl p, v (algebraMap _ Ω c) = ‖c‖) (hH : LimitFieldCondition H) (ha : SequenceCondition H a) (h0 : k ≠ 0) (h1 : ‖k‖ < 1)
    (he : ∀ᶠ n in atTop, ‖a n‖ ^ p ^ n = ‖k‖) : ∀ ε > (0 : ℝ), ∀ u : ℕ → L.K, (∀ n, u n ∈ lfF L H ∧ ‖u n‖ < 1) →
      ∃ i j, i ≠ j ∧ ‖u i - u j‖ < ε := by
  intro ε hε u hu
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  obtain ⟨s, hs⟩ := exists_pow_lt_of_lt_one hε h1
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (pow_pos (norm_pos_iff.2 h0) s) (inv_lt_one_of_one_lt₀ hp1)
  choose x hx hL using fun n => (hu n).1
  by_contra hn
  push Not at hn
  let I := Fin (p ^ (t * (H 0).toSubgroup.index) + 1)
  have e1 : ∀ᶠ n in L.F, ∀ i : I, ‖x i n‖ ^ p ^ n < 1 :=
    eventually_all.2 fun i => (tendsto_norm_pow_prime_pow_of_lc hv (hL i)).eventually_lt_const (hu i).2
  have e2 : ∀ᶠ n in L.F, ∀ i : I, ∀ σ ∈ H n, σ (x i n) = x i n := eventually_all.2 fun i => (hx i).filter_mono L.le
  have e3 : ∀ᶠ n in L.F, ∀ i j : I, i ≠ j → ‖k‖ ^ s < ‖x i n - x j n‖ ^ p ^ n :=
    eventually_all.2 fun i => eventually_all.2 fun j => eventually_all.2 fun hij =>
      (tendsto_norm_pow_prime_pow_of_lc hv (lc_sub₂ (hL i) (hL j))).eventually_const_lt (hs.trans_le (hn i j (Fin.val_ne_of_ne hij)))
  obtain ⟨n, f1, f2, f3, f4, f5⟩ := (e1.and (e2.and (e3.and ((ha.2.and he).filter_mono L.le)))).exists
  have hq : p ^ n ≠ 0 := pow_ne_zero _ hp.out.ne_zero
  have g : ‖a n ^ s‖ ^ p ^ n = ‖k‖ ^ s := by rw [norm_pow, ← pow_mul, mul_comm, pow_mul, f5]
  obtain ⟨i, j, hij, h⟩ := exists_ne_norm_sub_le_of_fixed hH n t (a n ^ s) (fun σ hσ => by rw [map_pow, f4 σ hσ])
    ((pow_le_one_iff_of_nonneg (norm_nonneg _) hq).1 (g ▸ pow_le_one₀ (norm_nonneg _) h1.le)) (g ▸ ht.le) (fun i => x i n)
    (fun i => (pow_le_one_iff_of_nonneg (norm_nonneg _) hq).1 (f1 i).le) f2
  exact absurd (f3 i j hij) (not_lt.2 (g ▸ pow_le_pow_left₀ (norm_nonneg _) h _))

theorem norm_pow_sub_one_pow_sub_le (hp2 : p ≠ 2) {x y : PadicAlgCl p} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (N : ℕ) {c : ℝ} (hc : (p : ℝ)⁻¹ ≤ c)
    (h : ‖x ^ p - y‖ ≤ c) : ‖(x ^ N - 1) ^ p - (y ^ N - 1)‖ ≤ c := by
  let O : Subring (PadicAlgCl p) :=
    { carrier := {z | ‖z‖ ≤ 1}
      mul_mem' := fun {a b} ha hb => by
        change ‖a * b‖ ≤ 1
        rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb
      one_mem' := norm_one.le
      add_mem' := fun ha hb => ultrametric_norm_add_le_of_le ha hb
      zero_mem' := by simp
      neg_mem' := fun {a} ha => by simpa using ha }
  let X : O := ⟨x, hx⟩
  let Y : O := ⟨y, hy⟩
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hp.out (X ^ N) (-1)
  obtain ⟨w, hw⟩ := sub_dvd_pow_sub_pow (X ^ p) Y N
  have e : (X ^ N - 1) ^ p - (Y ^ N - 1) = (X ^ p - Y) * w + p * (X ^ N * (-1) * r) := by
    rw [sub_eq_add_neg (X ^ N), hr, (hp.out.odd_of_ne_two hp2).neg_one_pow, ← hw]; ring
  have e2 : (x ^ N - 1) ^ p - (y ^ N - 1) = (x ^ p - y) * w.1 + p * (X ^ N * (-1) * r).1 := congrArg Subtype.val e
  rw [e2]
  refine ultrametric_norm_add_le_of_le ?_ ?_
  · rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) w.2).trans h
  · rw [norm_mul, norm_natCast_prime_eq_inv p]
    exact (mul_le_of_le_one_right (by positivity) (X ^ N * (-1) * r).2).trans hc

theorem exists_mapsIntoFinitePadicExtension_norm_lt_one (hp2 : p ≠ 2) (hH : LimitFieldCondition H) (ha : SequenceCondition H a) (hL : L.Lc a k) (ht : Transcendental (⊥ : Subfield L.K) k)
    (U : ∀ a k, IsCompatibleSequence a → L.Lc a k → k ≠ 0 → ∀ᶠ n in atTop, ‖a n‖ ^ p ^ n = ‖k‖) :
    ∃ l l', SequenceCondition H l ∧ L.Lc l l' ∧ l' ≠ 0 ∧ ‖l'‖ < 1 := by
  have h0 : k ≠ 0 := by rintro rfl; exact ht isAlgebraic_zero
  have hq : ∀ n, p ^ n ≠ 0 := fun n => pow_ne_zero _ hp.out.ne_zero
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have hpl : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have he := U a k ha.1 hL h0
  obtain ⟨⟨c, hc, hcm⟩, hf⟩ := id ha
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 (he.and (hcm.and hf))
  rcases lt_trichotomy ‖k‖ 1 with h | h | h
  · exact ⟨a, k, ha, hL, h0, h⟩
  · have h1 : ∀ n ≥ n0, ‖a n‖ = 1 := fun n hn =>
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) (hq n)).1 ((hn0 n hn).1.trans h)
    obtain ⟨N, hN, hN2⟩ : ∃ N, N ≠ 0 ∧ ‖a n0 ^ N - 1‖ < 1 := by
      obtain ⟨i, j, hij, h2⟩ := exists_ne_norm_sub_le_of_fixed hH n0 (p ^ n0) p (fun σ _ => map_natCast σ p) (by rw [norm_natCast_prime_eq_inv p]; exact hpl.le)
        (by rw [norm_natCast_prime_eq_inv p]) (fun i => a n0 ^ i.1) (fun i => by rw [norm_pow, h1 n0 le_rfl, one_pow])
        (fun i σ hσ => by rw [map_pow, (hn0 n0 le_rfl).2.2 σ hσ])
      have h3 : ∀ i j : ℕ, i < j → ‖a n0 ^ j - a n0 ^ i‖ < 1 → ∃ N, N ≠ 0 ∧ ‖a n0 ^ N - 1‖ < 1 := by
        intro i j hij h4
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij.le
        refine ⟨d, by omega, ?_⟩
        rwa [pow_add, ← mul_sub_one, norm_mul, norm_pow, h1 n0 le_rfl, one_pow, one_mul] at h4
      rw [norm_natCast_prime_eq_inv p] at h2
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h4 | h4
      · exact h3 _ _ h4 (by rw [norm_sub_rev]; exact h2.trans_lt hpl)
      · exact h3 _ _ h4 (h2.trans_lt hpl)
    have h2 : ∀ n ≥ n0, ‖(a (n + 1) ^ N - 1) ^ p - (a n ^ N - 1)‖ ≤ max c (p : ℝ)⁻¹ := fun n hn =>
      norm_pow_sub_one_pow_sub_le hp2 (h1 _ (by omega)).le (h1 n hn).le N (le_max_right _ _) ((hn0 n hn).2.1.trans (le_max_left _ _))
    have h3 : ∀ n ≥ n0, ‖a n ^ N - 1‖ < 1 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact hN2
      | succ n hn ih =>
        have := ultrametric_norm_add_lt_of_lt ((h2 n hn).trans_lt (max_lt hc hpl)) ih
        rw [sub_add_cancel, norm_pow] at this
        exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) hp.out.ne_zero).1 this
    have hC : IsCompatibleSequence fun n => a n ^ N - 1 := ⟨_, max_lt hc hpl, eventually_atTop.2 ⟨n0, h2⟩⟩
    have hL' := lc_sub₂ (lc_pow₂ hL N) lc_one₂
    have hne : k ^ N - 1 ≠ 0 := by simpa using pow_sub_pow_ne_zero_of_transcendental ht hN
    refine ⟨_, _, ⟨hC, hf.mono fun n h4 σ hσ => by rw [map_sub, map_pow, map_one, h4 σ hσ]⟩, hL', hne, ?_⟩
    obtain ⟨n, h4, h5⟩ := ((U _ _ hC hL' hne).and (eventually_ge_atTop n0)).exists
    rw [← h4]
    exact pow_lt_one₀ (norm_nonneg _) (h3 n h5) (hq n)
  · have h1 : ∀ n ≥ n0, 1 < ‖a n‖ := fun n hn =>
      (one_lt_pow_iff_of_nonneg (norm_nonneg _) (hq n)).1 ((hn0 n hn).1 ▸ h)
    refine ⟨_, _, ⟨⟨c, hc, eventually_atTop.2 ⟨n0, fun n hn => ?_⟩⟩, hf.mono fun n h4 σ hσ => by rw [map_inv₀, h4 σ hσ]⟩,
      lc_inv₂ hL h0, inv_ne_zero h0, by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h⟩
    have h2 := h1 n hn
    have h3 : 1 ≤ ‖a (n + 1) ^ p‖ := by rw [norm_pow]; exact one_le_pow₀ (h1 _ (by omega)).le
    rw [inv_pow, inv_sub_inv (norm_pos_iff.1 (by linarith)) (norm_pos_iff.1 (by linarith)), norm_div, norm_mul, norm_sub_rev]
    exact (div_le_self (norm_nonneg _) (one_le_mul_of_one_le_of_one_le h3 h2.le)).trans (hn0 n hn).2.1
end

theorem lf_of : ConstantsAndShiftsAreRoots → LF := by
  intro hU p _ Ω _ _ _ v hp2 hna hv L H μ hH hμ ht
  have U : ∀ a k, IsCompatibleSequence a → L.Lc a k → k ≠ 0 → ∃ α : ℚ, ‖k‖ = (p : ℝ) ^ (α : ℝ) ∧ ∀ᶠ n in atTop, ‖a n‖ ^ p ^ n = ‖k‖ := by
    intro a k hC hL h0
    obtain ⟨k', hk', -, h, -⟩ := (hU p Ω v hp2 hna hv L).2 a hC
    obtain rfl := lc_unique hL hk'
    exact h h0
  obtain ⟨k, a, ha, hL, hk⟩ : ∃ k a, SequenceCondition H a ∧ L.Lc a k ∧ Transcendental (⊥ : Subfield L.K) k := by
    by_contra hn
    push Not at hn
    refine ht (subfield_isAlgebraic_trans (fun x hx => ?_) hμ)
    have : L.F0 H ≤ (algebraicClosure (⊥ : Subfield L.K) L.K).toSubfield :=
      Subfield.closure_le.2 fun k ⟨a, ha, h⟩ => mem_algebraicClosure_iff.2 (not_not.1 (hn k a ha h))
    exact mem_algebraicClosure_iff.1 (this hx)
  obtain ⟨l, l', hl, hL', h0, h1⟩ := exists_mapsIntoFinitePadicExtension_norm_lt_one hp2 hH ha hL hk fun a k h1 h2 h3 => (U a k h1 h2 h3).choose_spec.2
  refine ⟨⟨l, l', hl, hL', h0, h1⟩, ?_⟩
  obtain ⟨β, hβ, he⟩ := U l l' hl.1 hL' h0
  have := locallyCompactSpace_topologicalClosure_of_close_pairs (lfF L H) (exists_ne_norm_sub_lt_of_mem_lfF hv hH hl h0 h1 he)
  have hle : L.F0 H ≤ (lfF L H).topologicalClosure := (f0_le_lfF L H).trans (Subfield.le_topologicalClosure _)
  obtain ⟨m, π, α, f1, f2, f3, f4, f5⟩ := exists_artinSchreier_uniformizer_norm_eq_rpow p (lfF L H).topologicalClosure
    (Subfield.le_topologicalClosure _ (show l' ∈ lfF L H from ⟨l, hl.2, hL'⟩)) h0 h1 hβ (subfield_isAlgebraic_mono hle hμ) ht
  exact ⟨m, π, α, f1, f2, f3, f4, fun k hk => f5 k (subfield_isAlgebraic_mono hle hk)⟩
end ProPGrothendieck.CurveTowers.U
