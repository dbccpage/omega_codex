import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.Defs

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

theorem exists_shrinking_sets_near_zeroSet {f : (Fin n → ℝ) → ℂ} (hf : Continuous f)
    (h : MeasureTheory.volume {x | f x = 0} = 0) : ∃ Z : ℕ → Set (Fin n → ℝ),
    (∀ k, IsCompact (Z k)) ∧
    Filter.Tendsto (MeasureTheory.volume ∘ Z) Filter.atTop (nhds 0) ∧
    ∀ (k : ℕ) x y, x ∈ Set.Icc 0 1 → y ∈ Set.Icc 0 1 → dist y x ≤ 1 / ((k : ℝ) + 1) →
      ‖f y‖ ≤ 1 / ((k : ℝ) + 1) → x ∈ Z k := by
  classical
  let Z : ℕ → Set (Fin n → ℝ) := fun k => Prod.fst '' ((Set.Icc 0 1 ×ˢ Set.Icc 0 1) ∩
    {p : (Fin n → ℝ) × (Fin n → ℝ) | dist p.2 p.1 ≤ 1 / ((k : ℝ) + 1) ∧ ‖f p.2‖ ≤ 1 / ((k : ℝ) + 1)})
  have hc : ∀ k, IsCompact (Z k) := fun k => by
    refine IsCompact.image ((isCompact_Icc.prod isCompact_Icc).inter_right ?_) continuous_fst
    rw [Set.setOf_and]
    exact (isClosed_le (continuous_snd.dist continuous_fst) continuous_const).inter
      (isClosed_le (hf.comp continuous_snd).norm continuous_const)
  have ha : Antitone Z := fun k k' hk => Set.image_mono fun p hp =>
    ⟨hp.1, hp.2.1.trans (Nat.one_div_le_one_div hk), hp.2.2.trans (Nat.one_div_le_one_div hk)⟩
  have hi : ⋂ k, Z k ⊆ {x | f x = 0} := fun x hx => by
    have hx' : ∀ k : ℕ, ∃ y, dist y x ≤ 1 / ((k : ℝ) + 1) ∧ ‖f y‖ ≤ 1 / ((k : ℝ) + 1) := fun k => by
      obtain ⟨p, hp, rfl⟩ := Set.mem_iInter.1 hx k
      exact ⟨p.2, hp.2⟩
    choose p hp hp' using hx'
    have t := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have t1 : Filter.Tendsto p Filter.atTop (nhds x) :=
      tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun _ => dist_nonneg)
        hp t)
    have t2 : Filter.Tendsto (fun k => f (p k)) Filter.atTop (nhds 0) := squeeze_zero_norm hp' t
    exact tendsto_nhds_unique ((hf.tendsto x).comp t1) t2
  have ht := MeasureTheory.tendsto_measure_iInter_atTop (μ := MeasureTheory.volume)
    (fun k => (hc k).measurableSet.nullMeasurableSet) ha ⟨0, (hc 0).measure_lt_top.ne⟩
  rw [MeasureTheory.measure_mono_null hi h] at ht
  exact ⟨Z, hc, ht, fun k x y h1 h2 h3 h4 => ⟨(x, y), ⟨⟨h1, h2⟩, h3, h4⟩, rfl⟩⟩

theorem share_of_null {f : (Fin n → ℝ) → ℂ} (hf : Continuous f)
    (h : MeasureTheory.volume {x | f x = 0} = 0) :
    ∃ ν : ℕ → ℝ, Filter.Tendsto ν Filter.atTop (nhds 0) ∧ ∀ N : ℕ, N ≠ 0 →
      ∃ G : Finset (Fin n → ZMod N), (1 - ν N) * (N : ℝ) ^ n ≤ G.card ∧
        ∀ P ∈ G, 1 / (N : ℝ) ≤ ‖f (pt N P)‖ := by
  classical
  obtain ⟨Z, hc, ht, hZ⟩ := exists_shrinking_sets_near_zeroSet hf h
  refine ⟨fun N => MeasureTheory.volume.real (Z (N - 1)), ?_, fun N hN => ?_⟩
  · exact ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht).comp
      (Filter.tendsto_sub_atTop_nat 1)
  haveI : NeZero N := ⟨hN⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have eN : ((N - 1 : ℕ) : ℝ) + 1 = N := by exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hN)
  refine ⟨Finset.univ.filter fun P => 1 / (N : ℝ) ≤ ‖f (pt N P)‖, ?_,
    fun P hP => (Finset.mem_filter.1 hP).2⟩
  have cnt := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n → ZMod N)))
    fun P => 1 / (N : ℝ) ≤ ‖f (pt N P)‖
  set Bad := Finset.univ.filter fun P : Fin n → ZMod N => ¬ 1 / (N : ℝ) ≤ ‖f (pt N P)‖ with hBad
  let C : (Fin n → ZMod N) → Set (Fin n → ℝ) := fun P =>
    Set.univ.pi fun i => Set.Ico (pt N P i) (pt N P i + 1 / N)
  have hfl : ∀ P x, x ∈ C P → ∀ i, ⌊x i * N⌋ = ((P i).val : ℤ) := fun P x hx i => by
    obtain ⟨h1, h2⟩ := hx i trivial
    rw [pt] at h1 h2
    rw [← add_div, lt_div_iff₀ hN'] at h2
    rw [div_le_iff₀ hN'] at h1
    rw [Int.floor_eq_iff, Int.cast_natCast]
    exact ⟨h1, h2⟩
  have hd : Set.PairwiseDisjoint (Bad : Set _) C := fun P _ Q _ hne =>
    Set.disjoint_left.2 fun x h1 h2 => hne (funext fun i => ZMod.val_injective N
      (by exact_mod_cast (hfl P x h1 i).symm.trans (hfl Q x h2 i)))
  have i0 : (0 : ℝ) ≤ 1 / N := by positivity
  have hv : ∀ P, MeasureTheory.volume.real (C P) = (1 / (N : ℝ)) ^ n := fun P => by
    rw [MeasureTheory.Measure.real, Real.volume_pi_Ico_toReal fun i => le_add_of_nonneg_right i0]
    simp
  have hs : ∀ P ∈ Bad, C P ⊆ Z (N - 1) := fun P hP x hx => by
    have p0 : ∀ i, 0 ≤ pt N P i := fun i => by rw [pt]; positivity
    have p1 : ∀ i, pt N P i + 1 / N ≤ 1 := fun i => by
      rw [pt, ← add_div, div_le_one hN']
      exact_mod_cast ZMod.val_lt (P i)
    refine hZ _ x (pt N P) ⟨fun i => (p0 i).trans (hx i trivial).1,
      fun i => (hx i trivial).2.le.trans (p1 i)⟩ ⟨p0,
      fun i => (le_add_of_nonneg_right i0).trans (p1 i)⟩ ?_ ?_
    · rw [eN, dist_pi_le_iff i0]
      intro i
      obtain ⟨h1, h2⟩ := hx i trivial
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith
    · rw [eN]
      exact (not_le.1 (Finset.mem_filter.1 hP).2).le
  have hz := (hc (N - 1)).measure_lt_top (μ := MeasureTheory.volume)
  have hm := MeasureTheory.measureReal_mono (μ := MeasureTheory.volume)
    (Set.iUnion₂_subset hs) hz.ne
  rw [MeasureTheory.measureReal_biUnion_finset hd
    (fun P _ => MeasurableSet.univ_pi fun i => measurableSet_Ico)
    (fun P hP => ((MeasureTheory.measure_mono (hs P hP)).trans_lt hz).ne)] at hm
  simp only [hv, Finset.sum_const, nsmul_eq_mul] at hm
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)] at hm
  rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at cnt
  have := congrArg (Nat.cast : ℕ → ℝ) cnt
  push_cast at this
  linarith

end MumfordTateTateForms
