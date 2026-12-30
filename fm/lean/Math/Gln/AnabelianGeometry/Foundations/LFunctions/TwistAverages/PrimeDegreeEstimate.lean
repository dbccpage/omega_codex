import Gln.AnabelianGeometry.Foundations.LFunctions.TwistAverages.Part01
noncomputable section
open Classical Filter
namespace PadicSections.G.FunctionFieldLanglands.B2
variable {G Om X : Type} [CommGroup G] [Finite G] [Field Om] [CharZero Om] [IsAlgClosed Om]

theorem card_bound_of_prime_power_image (io : Om →+* ℂ) (dg : X → ℕ) (T : Finset X → ℕ → Finset X)
    (hT : ∀ S n V, 1 ≤ n → (V ∈ T S n ↔ V ∉ S ∧ dg V ∣ n)) (S N : Finset X) (w : ℕ → X → ℝ)
    (hw : ∀ n x, 0 ≤ w n x) (Q : ℕ → ℝ) (hQ : ∀ n, 0 < Q n) (C : ℝ)
    (ha : ∀ n, 1 ≤ n → ∑ x ∈ T S n, w n x ≤ C * Q n)
    (hb : ∀ V, V ∉ S → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, dg V ∣ n → w n V ≤ δ * Q n)
    (c : X → G) (U : (G →* Omˣ) → Prop) (h : ℕ) (hU : Nat.card {χ // U χ} ≤ h)
    (hc : ∀ χ, ¬ U χ → ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
      ‖∑ x ∈ T (S ∪ N) n, (w n x : ℂ) * io (χ (c x ^ (n / dg x)))‖ ≤ δ * Q n)
    (n₀ M : ℕ) (hn : 1 ≤ n₀) (hM : 1 ≤ M) (hMG : M ≤ Nat.card G)
    (hi : ∀ i : ℕ, i.Prime → i ∣ n₀ → M * Nat.card (powMonoidHom i : G →* G).range ≤ Nat.card G)
    (ε : ℝ) (hε : 0 < ε) (hεM : (n₀ : ℝ) / M * (h * C) ≤ ε / 2) :
    ∃ e₀, ∀ e : ℕ, e.Prime → e₀ ≤ e →
      ∑ x ∈ T S (n₀ * e) with dg x ≠ n₀ * e, w (n₀ * e) x ≤ ε * Q (n₀ * e) ∧
      ∀ V, V ∉ S → dg V = n₀ * e → w (n₀ * e) V ≤ ε * Q (n₀ * e) := by
  have := finite_monoidHom_units (G := G) (Om := Om)
  have := Fintype.ofFinite G
  set η : ℝ := (n₀ : ℝ) / M with hη
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM
  have hη0 : 0 ≤ η := by positivity
  set F : Finset X := T S n₀ ∪ N \ S with hF
  have hFS : ∀ V ∈ F, V ∉ S := by
    intro V hV
    rcases Finset.mem_union.1 hV with h | h
    · exact ((hT _ _ _ hn).1 h).1
    · exact (Finset.mem_sdiff.1 h).2
  obtain ⟨δ, hδ, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ (η * Nat.card G + F.card + 1) * δ = ε / 2 :=
    ⟨ε / 2 / (η * Nat.card G + F.card + 1), by positivity, by field_simp⟩
  have e1 := (eventually_all_finset F).2 fun V hV => hb V (hFS V hV) δ hδ
  have e2 : ∀ᶠ n in atTop, ∀ χ, ¬ U χ →
      ‖∑ x ∈ T (S ∪ N) n, (w n x : ℂ) * io (χ (c x ^ (n / dg x)))‖ ≤ δ * Q n :=
    eventually_all.2 fun χ => by
      by_cases hu : U χ
      · exact Eventually.of_forall fun n h => absurd hu h
      · exact (hc χ hu δ hδ).mono fun n h _ => h
  obtain ⟨e₀, he₀⟩ := eventually_atTop.1 (e1.and e2)
  refine ⟨e₀, fun e he hee => ?_⟩
  set n := n₀ * e with hne
  have hn1 : 1 ≤ n := Nat.mul_pos hn he.pos
  obtain ⟨f1, f2⟩ := he₀ n (hee.trans (Nat.le_mul_of_pos_left _ hn))
  have hq := hQ n
  have hsub : ∑ x ∈ T (S ∪ N) n, w n x ≤ C * Q n := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hw n x).trans (ha n hn1)
    rw [hT _ _ _ hn1] at hx ⊢
    exact ⟨fun h => hx.1 (Finset.mem_union_left _ h), hx.2⟩
  have main : ∀ (Y : Finset G) (Z : Finset X), M * Y.card ≤ n₀ * Nat.card G →
      (∀ x ∈ Z, x ∉ S ∧ dg x ∣ n ∧ (x ∉ F → c x ^ (n / dg x) ∈ Y)) → ∑ x ∈ Z, w n x ≤ ε * Q n := by
    intro Y Z hY hZ
    have hY' : (Y.card : ℝ) ≤ η * Nat.card G := by
      rw [hη, div_mul_eq_mul_div, le_div_iff₀ hM0, mul_comm]; exact_mod_cast hY
    have s1 := preimage_sum_le_of_character_sums io _ (w n) (hw n) (fun x => c x ^ (n / dg x)) U h hU _ _ η
      (by positivity) hsub f2 Y hY'
    rw [← Finset.sum_filter_add_sum_filter_not Z (· ∈ F)]
    have s2 : ∑ x ∈ Z with x ∈ F, w n x ≤ F.card * (δ * Q n) := by
      refine (Finset.sum_le_sum fun x hx => f1 x (Finset.mem_filter.1 hx).2
        (hZ x (Finset.mem_filter.1 hx).1).2.1).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      gcongr
      exact fun x hx => (Finset.mem_filter.1 hx).2
    have s3 : ∑ x ∈ Z with x ∉ F, w n x ≤ η * (h * (C * Q n) + Nat.card G * (δ * Q n)) := by
      refine (Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x _ _ => hw n x).trans s1
      obtain ⟨hx, hxF⟩ := Finset.mem_filter.1 hx
      obtain ⟨a1, a2, a3⟩ := hZ x hx
      refine Finset.mem_filter.2 ⟨(hT _ _ _ hn1).2 ⟨fun h => ?_, a2⟩, a3 hxF⟩
      rcases Finset.mem_union.1 h with h | h
      · exact a1 h
      · exact hxF (Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨h, a1⟩))
    have s4 := mul_le_mul_of_nonneg_right hεM hq.le
    have s5 : (η * Nat.card G + F.card + 1) * δ * Q n = ε / 2 * Q n := by rw [hδε]
    have s6 := mul_pos hδ hq
    nlinarith
  refine ⟨main (n₀.primeFactors.biUnion fun i => Finset.univ.filter (· ∈ (powMonoidHom i : G →* G).range))
    _ ?_ fun x hx => ?_, fun V hV hd => ?_⟩
  · refine (Nat.mul_le_mul_left _ Finset.card_biUnion_le).trans ?_
    rw [Finset.mul_sum]
    refine (Finset.sum_le_card_nsmul _ _ (Nat.card G) fun i hi' => ?_).trans ?_
    · have := hi i (Nat.prime_of_mem_primeFactors hi') (Nat.dvd_of_mem_primeFactors hi')
      rwa [Nat.card_eq_fintype_card (α := MonoidHom.range _), Fintype.card_subtype] at this
    · rw [smul_eq_mul]
      refine Nat.mul_le_mul_right _ ?_
      have : n₀.primeFactors ⊆ Finset.Icc 1 n₀ := fun i hi' => Finset.mem_Icc.2
        ⟨(Nat.prime_of_mem_primeFactors hi').pos, Nat.le_of_mem_primeFactors hi'⟩
      simpa using Finset.card_le_card this
  · obtain ⟨hx, hne'⟩ := Finset.mem_filter.1 hx
    obtain ⟨a1, m, hm⟩ := (hT _ _ _ hn1).1 hx
    refine ⟨a1, ⟨m, hm⟩, fun hxF => ?_⟩
    have hd : 0 < dg x := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm; omega
    have hm1 : m ≠ 1 := fun h1 => hne' (by simp [hm, h1])
    obtain ⟨i, hip, j, hj⟩ := Nat.exists_prime_and_dvd hm1
    have hdiv : n / dg x = m := by rw [hm, Nat.mul_div_cancel_left _ hd]
    have hin : i ∣ n₀ * e := ⟨dg x * j, by rw [← hne, hm, hj]; ring⟩
    rcases (Nat.Prime.dvd_mul hip).1 hin with h1 | h1
    · refine Finset.mem_biUnion.2 ⟨i, Nat.mem_primeFactors.2 ⟨hip, h1, by omega⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _, c x ^ j, ?_⟩⟩
      simp [hdiv, hj, ← pow_mul, mul_comm]
    · have := (Nat.prime_dvd_prime_iff_eq hip he).1 h1
      subst this
      refine absurd (Finset.mem_union_left _ ((hT _ _ _ hn).2 ⟨a1, j, ?_⟩)) hxF
      refine Nat.eq_of_mul_eq_mul_right hip.pos ?_
      rw [← hne, hm, hj]; ring
  · have := main {c V ^ (n / dg V)} {V} (by simpa using hMG.trans (Nat.le_mul_of_pos_left _ hn))
      (fun x hx => by
        obtain rfl := Finset.mem_singleton.1 hx
        exact ⟨hV, hd ▸ dvd_rfl, fun _ => Finset.mem_singleton_self _⟩)
    simpa using this
end PadicSections.G.FunctionFieldLanglands.B2
