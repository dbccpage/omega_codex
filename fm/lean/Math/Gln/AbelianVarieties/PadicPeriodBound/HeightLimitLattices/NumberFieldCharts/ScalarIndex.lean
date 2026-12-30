import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.NumberFieldCharts.EmbeddingCoordinates

open Matrix NumberField
noncomputable section
namespace HeightLimitLattices
open AbcFoundations FiniteLengthSystem Fintype
variable {L : Type} [Field L] [NumberField L] {G : Type} [Fintype G]

theorem exists_box (L : Type) [Field L] [NumberField L] : ∃ c : ℝ, ∀ γ : L, γ ≠ 0 → ∃ β : 𝓞 L, β ≠ 0 ∧
    ∀ σ : L →+* ℂ, ‖σ (γ * β)‖ ≤ Real.exp (c + Real.log |(Algebra.norm ℚ γ : ℝ)| / card (B L)) := by
  classical
  set M := mixedEmbedding.minkowskiBound L 1 with hM
  refine ⟨M.toReal, fun γ hγ => ?_⟩
  set E := Real.exp (M.toReal + Real.log |(Algebra.norm ℚ γ : ℝ)| / card (B L)) with hE
  have E0 : 0 < E := Real.exp_pos _
  have w0 : ∀ w : InfinitePlace L, 0 < w γ := fun w => InfinitePlace.pos_iff.2 hγ
  let f : InfinitePlace L → NNReal := fun w => ⟨E / w γ, (div_pos E0 (w0 w)).le⟩
  have d1 : (1 : ℝ) ≤ card (B L) := by exact_mod_cast card_B_pos (L := L)
  have n0 : 0 < |(Algebra.norm ℚ γ : ℝ)| := by
    rw [abs_pos]; exact_mod_cast Algebra.norm_ne_zero_iff.2 hγ
  have hp : M.toReal < ((∏ w, f w ^ w.mult : NNReal) : ℝ) := by
    have e : ((∏ w, f w ^ w.mult : NNReal) : ℝ) = ∏ w : InfinitePlace L, (E / w γ) ^ w.mult := by
      push_cast; rfl
    rw [e]
    simp only [div_pow]
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← card_B,
      InfinitePlace.prod_eq_abs_norm, Rat.cast_abs, hE, ← Real.exp_nat_mul, mul_add,
      mul_div_cancel₀ _ (by linarith), Real.exp_add, Real.exp_log n0, mul_div_cancel_right₀ _ n0.ne']
    nlinarith [Real.add_one_le_exp (card (B L) * M.toReal), (ENNReal.toReal_nonneg : 0 ≤ M.toReal)]
  have hlt : M < MeasureTheory.volume (mixedEmbedding.convexBodyLT L f) := by
    rw [mixedEmbedding.convexBodyLT_volume]
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left' (by exact_mod_cast mixedEmbedding.one_le_convexBodyLTFactor L))
    rw [← ENNReal.toReal_lt_toReal (mixedEmbedding.minkowskiBound_lt_top L 1).ne ENNReal.coe_ne_top]
    exact hp
  obtain ⟨β, hβ, hb⟩ := mixedEmbedding.exists_ne_zero_mem_ringOfIntegers_lt L hlt
  refine ⟨β, hβ, fun σ => ?_⟩
  have := (lt_div_iff₀ (w0 _)).1 (hb (InfinitePlace.mk σ))
  rw [map_mul, norm_mul, mul_comm]
  exact this.le

variable {A : Arith} {dg : Degree A} {C : ℝ}
open Classical in
theorem sc_mul (K : ChartLaws L) (α β : L) : sc G (α * β) = sc G α * sc G β := by
  rw [← K.rat_mul, diagonal_mul_diagonal]
open Classical in
theorem sc_one (K : ChartLaws L) : sc G (1 : L) = 1 := by
  rw [sc, diagonal_one]; convert K.rat_one G
open Classical in
theorem sc_inv (K : ChartLaws L) {α : L} (h : α ≠ 0) : sc G α⁻¹ * sc G α = 1 := by
  rw [← sc_mul K, inv_mul_cancel₀ h, sc_one K]
open Classical in
theorem sc_inj (K : ChartLaws L) {α : L} (h : α ≠ 0) : Function.Injective (sc G α).mulVec := fun x y e => by
  have := congrArg (sc G α⁻¹).mulVec e
  rwa [mulVec_mulVec, mulVec_mulVec, sc_inv K h, one_mulVec, one_mulVec] at this
open Classical in
theorem map_sc (K : ChartLaws L) {S : A.M.Sub (G × B L)} (hs : Stable S) {α : L} (h : α ≠ 0) :
    S.map (sc G α) = S := by
  refine le_antisymm (hs α) ?_
  have := PP.Sub.map_mono (sc G α) (hs α⁻¹)
  rwa [PP.Sub.map_map, ← sc_mul K, mul_inv_cancel₀ h, sc_one K, PP.Sub.map_one] at this
theorem ht_sc (H : HtLaws dg C) (K : ChartLaws L) {S : A.M.Sub (G × B L)} (hS : A.Word S) (hs : Stable S) {α : L}
    (h : α ≠ 0) : HeightForForm dg S (pull (re (sc G α)) (EmbeddingNormSqForm L G)) = HeightForForm dg S (EmbeddingNormSqForm L G) + tauQ (sc G α) S := by
  rw [H.change _ S _ hS (K.pos G) (sc_inj K h), map_sc K hs h]

theorem field_index (F : FormLaws) (T : TauLaws dg) (H : HtLaws dg C) (K : ChartLaws L)
    (S : A.M.Sub (G × B L)) (α : L) (hS : A.Word S) (hs : Stable S) (hα : α ≠ 0) :
    tauQ (sc G α) S = lg S * Real.log |(Algebra.norm ℚ α : ℝ)| / card (B L) := by
  classical
  have mul : ∀ a b : L, a ≠ 0 → b ≠ 0 → tauQ (sc G (a * b)) S = tauQ (sc G a) S + tauQ (sc G b) S := by
    intro a b ha hb
    rw [sc_mul K, T.mul_inj _ _ S hS (by rw [kerQ, comap_bot_of_inj F (sc_inj K ha), inf_bot_eq]), map_sc K hs hb]
  have one : tauQ (sc G (1 : L)) S = 0 := by
    have := mul 1 1 one_ne_zero one_ne_zero
    rw [mul_one] at this; linarith
  have pow : ∀ a : L, a ≠ 0 → ∀ n : ℕ, tauQ (sc G (a ^ n)) S = n * tauQ (sc G a) S := by
    intro a ha n
    induction n with
    | zero => simpa using one
    | succ n ih => rw [pow_succ, mul _ _ (pow_ne_zero _ ha) ha, ih]; push_cast; ring
  have int : ∀ b : 𝓞 L, 0 ≤ tauQ (sc G (b : L)) S := by
    intro b
    obtain ⟨t, ht⟩ := K.rat_int (diagonal fun _ : G => b)
    rw [diagonal_map (by simp)] at ht
    have e : sc G (b : L) = intCastMatrix₂ ℚ t := ht
    rw [e, (T.int t S hS).1]; exact (T.int t S hS).2
  have house : ∀ a : L, a ≠ 0 → ∀ h : ℝ, (∀ σ : L →+* ℂ, ‖σ a‖ ≤ Real.exp h) → tauQ (sc G a) S ≤ h * lg S := by
    intro a ha h hh
    have := H.mono S _ _ h hS (posDef_pull4 F (K.pos G) (sc_inj K ha)) (K.pos G) (fun x => by
      rw [pull_apply, embeddingForm_eq_sum_normSq, embeddingForm_eq_sum_normSq, Finset.mul_sum]
      refine Finset.sum_le_sum fun σ _ => ?_
      rw [normSqAt_scalar_mulVec, two_mul, Real.exp_add, ← sq]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hh σ) 2) (embeddingNormSq_nonneg σ x))
    rw [ht_sc H K hS hs ha] at this
    linarith
  obtain ⟨c, hc⟩ := exists_box L
  have le : ∀ a : L, a ≠ 0 → tauQ (sc G a) S ≤ lg S * Real.log |(Algebra.norm ℚ a : ℝ)| / card (B L) := by
    intro a ha
    by_contra hlt
    rw [not_le, ← sub_pos] at hlt
    obtain ⟨n, hn⟩ := exists_nat_gt (c * lg S / (tauQ (sc G a) S - lg S * Real.log |(Algebra.norm ℚ a : ℝ)| / card (B L)))
    rw [div_lt_iff₀ hlt] at hn
    obtain ⟨β, hβ, hb⟩ := hc (a ^ n) (pow_ne_zero _ ha)
    have hβ' : (β : L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hβ
    have h1 := house _ (mul_ne_zero (pow_ne_zero _ ha) hβ') _ hb
    rw [mul _ _ (pow_ne_zero _ ha) hβ', pow a ha, map_pow, Rat.cast_pow, abs_pow, Real.log_pow] at h1
    have := int β
    have e : (c + n * Real.log |(Algebra.norm ℚ a : ℝ)| / card (B L)) * lg S =
      c * lg S + n * (lg S * Real.log |(Algebra.norm ℚ a : ℝ)| / card (B L)) := by ring
    linarith
  have h1 := le α⁻¹ (inv_ne_zero hα)
  have h2 := mul α α⁻¹ hα (inv_ne_zero hα)
  rw [mul_inv_cancel₀ hα, one] at h2
  rw [Algebra.norm_inv, Rat.cast_inv, abs_inv, Real.log_inv, mul_neg, neg_div] at h1
  linarith [le α hα]

end HeightLimitLattices
