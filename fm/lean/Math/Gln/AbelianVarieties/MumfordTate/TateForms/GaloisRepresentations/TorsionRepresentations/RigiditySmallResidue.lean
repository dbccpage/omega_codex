import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSeries.ThetaPairingDefs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

lemma exists_balanced_residue (x : ℤ) (N : ℕ) (hN : N ≠ 0) : ∃ a : ℤ, (N : ℤ) ∣ x - a ∧ 2 * |a| ≤ N := by
  have hNpos : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h1 := Int.emod_nonneg x hNpos.ne'
  have h2 := Int.emod_lt_of_pos x hNpos
  by_cases h : 2 * (x % N) ≤ N
  · refine ⟨x % N, ⟨x / N, by rw [Int.emod_def]; ring⟩, ?_⟩
    rw [abs_of_nonneg h1]; exact h
  · push_neg at h
    refine ⟨x % N - N, ⟨x / N + 1, by rw [Int.emod_def]; ring⟩, ?_⟩
    rw [abs_of_neg (by linarith)]; linarith

lemma exists_radius_coords_near_int {T : Type} [Fintype T] {Y G : T → (Fin n → ℝ) → ℂ}
    (hY : ∀ i, Continuous (Y i)) (hG : ∀ i, Continuous (G i)) (h0 : ∀ i, G i 0 = Y i 0)
    (hp : ∀ (l : Fin n → ℤ) x, ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, Y i (x + zr (8 • l)) = u * Y i x)
    (inj : ∀ s (c : ℂ), (∀ i, Y i s = c * Y i 0) → ∃ l, s = zr l) :
    ∃ δ > (0 : ℝ), ∀ (x s : Fin n → ℝ), ‖x‖ < δ → (∀ i, Y i s = G i x) →
      ∀ j, ∃ k : ℤ, |s j - k| < 1 / 4 := by
  obtain ⟨K, hK⟩ : ∃ K : Set ((Fin n → ℝ) × ℂ), K = (Set.Icc (0 : Fin n → ℝ) 8 ×ˢ
      Metric.sphere (0 : ℂ) 1) ∩ ⋃ j, ⋂ k : ℤ, {p | (1 : ℝ) / 4 ≤ |p.1 j - k|} := ⟨_, rfl⟩
  have hKc : IsCompact K := by
    rw [hK]
    apply IsCompact.inter_right
    · exact isCompact_Icc.prod (isCompact_sphere 0 1)
    · apply isClosed_iUnion_of_finite
      intro j
      apply isClosed_iInter
      intro k
      exact isClosed_le continuous_const
        (((continuous_apply j).comp continuous_fst).sub continuous_const).abs
  let φ : (Fin n → ℝ) × ℂ → ℝ := fun p => ‖fun i => Y i p.1 - p.2 * Y i 0‖
  have hφ : Continuous φ := by
    apply continuous_norm.comp
    apply continuous_pi
    intro i
    exact ((hY i).comp continuous_fst).sub (continuous_snd.mul continuous_const)
  have hpos : ∀ p ∈ K, 0 < φ p := by
    intro p hpK
    rw [hK] at hpK
    obtain ⟨_, hU⟩ := hpK
    rcases Set.mem_iUnion.mp hU with ⟨j, hj⟩
    rw [Set.mem_iInter] at hj
    by_contra hle
    push_neg at hle
    have h0' : ‖(fun i => Y i p.1 - p.2 * Y i 0)‖ = 0 := le_antisymm hle (norm_nonneg _)
    have hall : ∀ i, Y i p.1 = p.2 * Y i 0 := by
      intro i
      have := congrFun (norm_eq_zero.mp h0') i
      simpa [sub_eq_zero] using this
    obtain ⟨l, hl⟩ := inj p.1 p.2 hall
    have := hj (l j)
    simp [hl, zr] at this <;> norm_num at this
  have hm : ∃ m > (0 : ℝ), ∀ p ∈ K, m ≤ φ p := by
    rcases K.eq_empty_or_nonempty with he | hne
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨p0, hp0, hmin⟩ := hKc.exists_isMinOn hne hφ.continuousOn
      exact ⟨φ p0, hpos p0 hp0, fun p hp => hmin hp⟩
  obtain ⟨m, hm0, hmK⟩ := hm
  let Gv : (Fin n → ℝ) → (T → ℂ) := fun x i => G i x
  have hGv : Continuous Gv := continuous_pi hG
  obtain ⟨δ, hδ, hδG⟩ := Metric.continuousAt_iff.mp (hGv.continuousAt (x := 0)) m hm0
  refine ⟨δ, hδ, ?_⟩
  intro x s hx hs j
  by_contra hno
  push_neg at hno
  let l : Fin n → ℤ := fun i => ⌊s i / 8⌋
  obtain ⟨s', hs'⟩ : ∃ s' : Fin n → ℝ, s' = s - zr (8 • l) := ⟨_, rfl⟩
  have hsi : ∀ i, s' i = s i - 8 * ⌊s i / 8⌋ := by
    intro i; simp [hs', zr, l]
  obtain ⟨u, hu, hY'⟩ := hp l s'
  have hss : s' + zr (8 • l) = s := by rw [hs']; exact sub_add_cancel _ _
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu
  have hmem : (s', u⁻¹) ∈ K := by
    rw [hK]
    refine Set.mem_inter (Set.mk_mem_prod ?_ ?_) ?_
    · refine Set.mem_Icc.mpr ⟨Pi.le_def.mpr fun i => ?_, Pi.le_def.mpr fun i => ?_⟩
      · show (0 : ℝ) ≤ s' i
        rw [hsi]
        have := Int.floor_le (s i / 8)
        linarith
      · show s' i ≤ (8 : ℝ)
        rw [hsi]
        have := Int.lt_floor_add_one (s i / 8)
        linarith
    · simp [hu]
    · refine Set.mem_iUnion.mpr ⟨j, Set.mem_iInter.mpr fun k => ?_⟩
      show (1 : ℝ) / 4 ≤ |s' j - k|
      have e : s' j - k = s j - ((k + 8 * l j : ℤ) : ℝ) := by
        rw [hsi]; push_cast; ring
      rw [e]; exact hno _
  have hlt : φ (s', u⁻¹) < m := by
    have hd := hδG (x := x) (by rw [dist_zero_right]; exact hx)
    rw [dist_eq_norm] at hd
    have hfun : (fun i => Y i s' - u⁻¹ * Y i 0) = u⁻¹ • (Gv x - Gv 0) := by
      funext i
      have h1 := hY' i
      rw [hss, hs i] at h1
      show Y i s' - u⁻¹ * Y i 0 = u⁻¹ * (G i x - G i 0)
      rw [h0 i, h1, mul_sub, ← mul_assoc, inv_mul_cancel₀ hu0, one_mul]
    show ‖(fun i => Y i s' - u⁻¹ * Y i 0)‖ < m
    rw [hfun, norm_smul, norm_inv, hu, inv_one, one_mul]
    exact hd
  exact absurd (hmK _ hmem) (not_le.mpr hlt)

theorem exists_small_residue {T : Type} [Fintype T] {Y G : T → (Fin n → ℝ) → ℂ}
    (hY : ∀ i, Continuous (Y i)) (hG : ∀ i, Continuous (G i)) (h0 : ∀ i, G i 0 = Y i 0)
    (hp : ∀ (l : Fin n → ℤ) x, ∃ u : ℂ, ‖u‖ = 1 ∧ ∀ i, Y i (x + zr (8 • l)) = u * Y i x)
    (inj : ∀ s (c : ℂ), (∀ i, Y i s = c * Y i 0) → ∃ l, s = zr l) :
    ∃ B : ℕ, ∀ (N : ℕ) (A : Mat ℤ n), N ≠ 0 → (∀ l i, Y i (rr N (A *ᵥ l)) = G i (rr N l)) →
      ∃ A' : Mat ℤ n, (∀ i j, |A' i j| ≤ B) ∧ ∀ i j, (N : ℤ) ∣ (A - A') i j := by
  obtain ⟨δ, hδ, hnear⟩ := exists_radius_coords_near_int hY hG h0 hp inj
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨N₀, fun N A hN hA => ?_⟩
  choose A' hA'd hA'b using fun i j => exists_balanced_residue (A i j) N hN
  refine ⟨Matrix.of A', fun i j => ?_, fun i j => ?_⟩
  swap
  · rw [Matrix.sub_apply, Matrix.of_apply]; exact hA'd i j
  rw [Matrix.of_apply]
  by_contra norms_le_uniformBound
  push_neg at norms_le_uniformBound
  set a := A' i j with ha
  obtain ⟨q, hq⟩ := hA'd i j
  rw [← ha] at hq
  have hAeq : A i j = a + N * q := by linarith
  have hNpos : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have hNr : (N : ℝ) ≠ 0 := hNpos.ne'
  set α : ℝ := |(a : ℝ)| with hα
  have h2 : 2 * α ≤ N := by
    rw [hα, ← Int.cast_abs]; exact_mod_cast hA'b i j
  have hαN₀ : (N₀ : ℝ) < α := by
    rw [hα, ← Int.cast_abs]; exact_mod_cast norms_le_uniformBound
  have hN₀0 : (0 : ℝ) ≤ N₀ := Nat.cast_nonneg _
  have hα0 : 0 < α := by linarith
  have hαδ : 1 < α * δ := (div_lt_iff₀ hδ).mp (hN₀.trans hαN₀)
  set t : ℕ := ⌈(N : ℝ) / (4 * α)⌉₊ with ht
  have ht1 : (N : ℝ) / (4 * α) ≤ t := Nat.le_ceil _
  have ht2 : (t : ℝ) < N / (4 * α) + 1 := Nat.ceil_lt_add_one (by positivity)
  have e1 : (N : ℝ) ≤ t * (4 * α) := (div_le_iff₀ (by positivity)).mp ht1
  have e2 : ((t : ℝ) - 1) * (4 * α) < N := (lt_div_iff₀ (by positivity)).mp (by linarith)
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have htδ : (t : ℝ) < δ * N := by
    nlinarith [mul_pos (sub_pos.mpr hαδ) hNpos, mul_pos hα0 hδ]
  have hx : ‖rr N (Pi.single j (t : ℤ))‖ < δ := by
    refine (pi_norm_lt_iff hδ).mpr fun k => ?_
    simp only [rr, Real.norm_eq_abs]
    rcases eq_or_ne k j with rfl | hk
    · rw [Pi.single_eq_same]
      push_cast
      rw [abs_of_nonneg (by positivity), div_lt_iff₀ hNpos]
      exact htδ
    · rw [Pi.single_eq_of_ne hk]
      simp [hδ]
  obtain ⟨k, hk⟩ := hnear _ _ hx (fun i' => hA _ i') i
  have hAv : (A *ᵥ Pi.single j (t : ℤ)) i = (a + N * q) * t := by
    show (fun j' => A i j') ⬝ᵥ Pi.single j (t : ℤ) = _
    rw [dotProduct_single]; simp only [hAeq]
  have hsv : rr N (A *ᵥ Pi.single j (t : ℤ)) i = (a : ℝ) * t / N + ((q * t : ℤ) : ℝ) := by
    show ((A *ᵥ Pi.single j (t : ℤ)) i : ℝ) / N = _
    rw [hAv]; push_cast; field_simp
  rw [hsv] at hk
  have hk' : |(a : ℝ) * t / N - ((k - q * t : ℤ) : ℝ)| < 1 / 4 := by
    have e : (a : ℝ) * t / N - ((k - q * t : ℤ) : ℝ) = (a : ℝ) * t / N + ((q * t : ℤ) : ℝ) - k := by
      push_cast; ring
    rw [e]; exact hk
  have hr : |(a : ℝ) * t / N| = α * t / N := by
    rw [abs_div, abs_mul, Nat.abs_cast, Nat.abs_cast]
  have hr1 : 1 / 4 ≤ α * t / N := by
    rw [le_div_iff₀ hNpos]; linarith
  have hr2 : α * t / N < 3 / 4 := by
    rw [div_lt_iff₀ hNpos]; linarith
  rcases eq_or_ne (k - q * t) 0 with h0k | h0k
  · rw [h0k, Int.cast_zero, sub_zero] at hk'
    linarith
  · have h1k : (1 : ℝ) ≤ |((k - q * t : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0k
    have := abs_sub_abs_le_abs_sub (((k - q * t : ℤ) : ℝ)) ((a : ℝ) * t / N)
    rw [abs_sub_comm] at this
    linarith

end MumfordTateTateForms
