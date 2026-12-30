import Gln.AbelianVarieties.MumfordTate.TateForms.NumberFields.PrimeSets.Defs

open Matrix Filter Topology Fintype NumberField
noncomputable section
namespace MumfordTateTateForms.N
open MumfordTateTateForms.Q MumfordTateTateForms.T

theorem cnt_mono {A B : Set ℕ} (h : ∀ p, p.Prime → p ∈ A → p ∈ B) (X : ℕ) : cnt A X ≤ cnt B X := by
  unfold cnt
  refine Nat.cast_le.mpr (Finset.card_le_card fun p hp => ?_)
  simp only [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, h p hp.2.1 hp.2.2⟩

theorem cnt_union (A B : Set ℕ) (X : ℕ) : cnt (A ∪ B) X ≤ cnt A X + cnt B X := by
  unfold cnt
  rw [← Nat.cast_add]
  refine Nat.cast_le.mpr ((Finset.card_le_card fun p hp => ?_).trans (Finset.card_union_le _ _))
  simp only [Finset.mem_filter, Finset.mem_union, Set.mem_union] at hp ⊢
  rcases hp with ⟨h1, h2, h3 | h3⟩
  · exact Or.inl ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h2, h3⟩

theorem primeSetCount_nonneg (B : Set ℕ) (X : ℕ) : 0 ≤ cnt B X := by
  unfold cnt; positivity

theorem primeSetCount_div_primeCounting_nonneg (B : Set ℕ) (X : ℕ) : 0 ≤ cnt B X / Nat.primeCounting X :=
  div_nonneg (primeSetCount_nonneg B X) (Nat.cast_nonneg _)

theorem tendsto_primeCounting_real_atTop : Tendsto (fun X : ℕ => (Nat.primeCounting X : ℝ)) atTop atTop :=
  tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting

theorem Thin.mono {A B : Set ℕ} (hB : Thin B) (h : ∀ p, p.Prime → p ∈ A → p ∈ B) : Thin A := by
  unfold Thin at hB ⊢
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hB
    (fun X => primeSetCount_div_primeCounting_nonneg A X)
    (fun X => div_le_div_of_nonneg_right (cnt_mono h X) (Nat.cast_nonneg _))

theorem Thin.union {A B : Set ℕ} (hA : Thin A) (hB : Thin B) : Thin (A ∪ B) := by
  unfold Thin at hA hB ⊢
  have h2 := hA.add hB
  rw [add_zero] at h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun X => primeSetCount_div_primeCounting_nonneg _ X) (fun X => ?_)
  have := div_le_div_of_nonneg_right (cnt_union A B X) (Nat.cast_nonneg (Nat.primeCounting X))
  rw [add_div] at this
  exact this

theorem thin_dvd {c : ℤ} (h : c ≠ 0) : Thin {p | (p : ℤ) ∣ c} := by
  unfold Thin
  have hK : ∀ X, cnt {p | (p : ℤ) ∣ c} X ≤ ((c.natAbs + 1 : ℕ) : ℝ) := by
    intro X
    unfold cnt
    refine Nat.cast_le.mpr ((Finset.card_le_card fun p hp => ?_).trans (Finset.card_range _).le)
    simp only [Finset.mem_filter, Set.mem_setOf_eq, Finset.mem_range] at hp ⊢
    have hd : p ∣ c.natAbs := by simpa using Int.natAbs_dvd_natAbs.mpr hp.2.2
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr h) hd
    omega
  have hlim : Tendsto (fun X : ℕ => ((c.natAbs + 1 : ℕ) : ℝ) / Nat.primeCounting X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_primeCounting_real_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun X => primeSetCount_div_primeCounting_nonneg _ X)
    (fun X => div_le_div_of_nonneg_right (hK X) (Nat.cast_nonneg _))

theorem Fat.of {A B C : Set ℕ} (hA : Fat A) (hB : Thin B) (h : ∀ p, p.Prime → p ∈ A → p ∈ B ∨ p ∈ C) : Fat C := by
  obtain ⟨c, hc, hA⟩ := hA
  unfold Thin at hB
  refine ⟨c / 2, by positivity, ?_⟩
  have hB' : ∀ᶠ X : ℕ in atTop, cnt B X / Nat.primeCounting X < c / 2 :=
    hB.eventually (gt_mem_nhds (half_pos hc))
  have hpos : ∀ᶠ X : ℕ in atTop, (0 : ℝ) < Nat.primeCounting X :=
    tendsto_primeCounting_real_atTop.eventually_gt_atTop 0
  filter_upwards [hA, hB', hpos] with X h1 h2 h3
  have h4 : cnt A X ≤ cnt B X + cnt C X :=
    (cnt_mono (B := B ∪ C) (fun p hp ha => h p hp ha) X).trans (cnt_union B C X)
  have h5 : cnt B X < c / 2 * Nat.primeCounting X := (div_lt_iff₀ h3).mp h2
  linarith

theorem not_thin {A : Set ℕ} (h : ¬ Thin A) : ∃ δ : ℝ, 0 < δ ∧ ∃ᶠ X : ℕ in atTop, δ * Nat.primeCounting X ≤ cnt A X := by
  by_contra hne
  apply h
  unfold Thin
  refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun X => lt_of_lt_of_le ha (primeSetCount_div_primeCounting_nonneg A X),
    fun b hb => ?_⟩
  have h1 : ¬ ∃ᶠ X : ℕ in atTop, b * Nat.primeCounting X ≤ cnt A X := fun hf => hne ⟨b, hb, hf⟩
  rw [Filter.not_frequently] at h1
  filter_upwards [h1] with X hX
  have hX' : cnt A X < b * Nat.primeCounting X := not_le.mp hX
  have hp : (0 : ℝ) < Nat.primeCounting X := by
    by_contra hz
    push_neg at hz
    nlinarith [primeSetCount_nonneg A X]
  exact (div_lt_iff₀ hp).mpr hX'

theorem fat_univ : Fat Set.univ := by
  refine ⟨1 / 2, by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with X hX
  have e : cnt Set.univ X = (Nat.primeCounting' X : ℝ) := by
    rw [Nat.primeCounting', Nat.count_eq_card_filter_range]
    unfold cnt
    norm_cast
    apply le_antisymm <;> refine Finset.card_le_card fun p hp => ?_ <;> simp_all [Finset.mem_filter]
  have h1 : Nat.primeCounting X ≤ Nat.primeCounting' X + 1 := by
    simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_succ]
    split_ifs <;> omega
  have h2 : 1 ≤ Nat.primeCounting' X :=
    le_trans (by decide : 1 ≤ Nat.primeCounting' 3) (Nat.monotone_primeCounting' hX)
  have h1' : (Nat.primeCounting X : ℝ) ≤ Nat.primeCounting' X + 1 := by exact_mod_cast h1
  have h2' : (1 : ℝ) ≤ Nat.primeCounting' X := by exact_mod_cast h2
  rw [e]
  linarith

end MumfordTateTateForms.N
