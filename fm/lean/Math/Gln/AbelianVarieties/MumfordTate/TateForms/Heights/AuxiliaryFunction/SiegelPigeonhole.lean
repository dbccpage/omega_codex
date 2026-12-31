import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.InterpolationBound

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

theorem exists_small_signed_sum_pigeonhole {ι : Type} [Fintype ι] {r : ℕ} (v : Fin r → ι → ℂ) {M η : ℝ} (hη : 0 < η)
    (hM : 0 ≤ M) (h : ∀ i a, ‖v i a‖ ≤ M) (k : (3 + 4 * r * M / η) ^ (2 * Fintype.card ι) < 2 ^ r) :
    ∃ e : Fin r → ℤ, e ≠ 0 ∧ (∀ i, |e i| ≤ 1) ∧ ∀ a, ‖∑ i, e i * v i a‖ ≤ η := by
  classical
  set δ : ℝ := η / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  set N : ℤ := ⌊2 * r * M / δ⌋ with hN
  have hN0 : 0 ≤ N := Int.floor_nonneg.2 (by positivity)
  set t : Finset ℤ := Finset.Icc 0 N with ht
  let s : Finset (Fin r) → ι → ℂ := fun S a => ∑ i ∈ S, v i a
  have hs : ∀ S a, ‖s S a‖ ≤ r * M := by
    intro S a
    calc ‖s S a‖ ≤ ∑ i ∈ S, ‖v i a‖ := norm_sum_le _ _
      _ ≤ ∑ i ∈ S, M := Finset.sum_le_sum fun i _ => h i a
      _ = S.card * M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ r * M := by
        gcongr
        simpa using Finset.card_le_univ S
  let key : Finset (Fin r) → ι → ℤ × ℤ := fun S a =>
    (⌊((s S a).re + r * M) / δ⌋, ⌊((s S a).im + r * M) / δ⌋)
  have hbd : ∀ x : ℝ, |x| ≤ r * M → ⌊(x + r * M) / δ⌋ ∈ t := by
    intro x hx
    rw [ht, Finset.mem_Icc]
    have h1 := neg_abs_le x
    have h2 := le_abs_self x
    constructor
    · exact Int.floor_nonneg.2 (div_nonneg (by linarith) hδ0.le)
    · apply Int.floor_le_floor
      apply div_le_div_of_nonneg_right _ hδ0.le
      linarith
  have hmaps : ∀ S ∈ (Finset.univ : Finset (Finset (Fin r))),
      key S ∈ Fintype.piFinset (fun _ : ι => t ×ˢ t) := by
    intro S _
    rw [Fintype.mem_piFinset]
    intro a
    rw [Finset.mem_product]
    exact ⟨hbd _ ((Complex.abs_re_le_norm _).trans (hs S a)),
      hbd _ ((Complex.abs_im_le_norm _).trans (hs S a))⟩
  have htc : (t.card : ℝ) ≤ 3 + 4 * r * M / η := by
    have hc : t.card = (N + 1).toNat := by rw [ht, Int.card_Icc]; congr 1; ring
    have hc' : ((t.card : ℤ) : ℝ) = (N : ℝ) + 1 := by
      rw [hc, Int.toNat_of_nonneg (by omega)]; push_cast; ring
    have hNle : (N : ℝ) ≤ 2 * r * M / δ := Int.floor_le _
    have : 2 * r * M / δ = 4 * r * M / η := by rw [hδ]; field_simp; ring
    have h4 : 0 ≤ 4 * r * M / η := by positivity
    push_cast at hc'
    linarith
  have hcard : (Fintype.piFinset fun _ : ι => t ×ˢ t).card <
      (Finset.univ : Finset (Finset (Fin r))).card := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_product, Finset.card_univ,
      Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
    have : (((t.card * t.card) ^ Fintype.card ι : ℕ) : ℝ) < ((2 ^ r : ℕ) : ℝ) := by
      push_cast
      calc ((t.card : ℝ) * t.card) ^ Fintype.card ι = (t.card : ℝ) ^ (2 * Fintype.card ι) := by
            rw [pow_mul, sq]
        _ ≤ (3 + 4 * r * M / η) ^ (2 * Fintype.card ι) := by gcongr
        _ < 2 ^ r := k
    exact_mod_cast this
  obtain ⟨S, -, S', -, hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨fun i => (if i ∈ S then 1 else 0) - (if i ∈ S' then 1 else 0), ?_, ?_, ?_⟩
  · intro h0
    apply hne
    ext i
    have := congrFun h0 i
    simp only [Pi.zero_apply] at this
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;> simp_all
  · intro i
    by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ S' <;> simp [h1, h2]
  · intro a
    have hsum : ∑ i, (((fun i => (if i ∈ S then (1 : ℤ) else 0) - (if i ∈ S' then 1 else 0)) i : ℤ) : ℂ)
        * v i a = s S a - s S' a := by
      simp only [s, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      congr 1 <;> simp [Finset.sum_ite_mem]
    rw [hsum]
    have hk := congrFun heq a
    simp only [key, Prod.mk.injEq] at hk
    have hre := Int.abs_sub_lt_one_of_floor_eq_floor hk.1
    have him := Int.abs_sub_lt_one_of_floor_eq_floor hk.2
    rw [← sub_div, abs_div, abs_of_pos hδ0, div_lt_one hδ0] at hre him
    have e1 : (s S a).re + r * M - ((s S' a).re + r * M) = (s S a - s S' a).re := by
      simp only [Complex.sub_re, Complex.sub_im]; ring
    have e2 : (s S a).im + r * M - ((s S' a).im + r * M) = (s S a - s S' a).im := by
      simp only [Complex.sub_re, Complex.sub_im]; ring
    rw [e1] at hre
    rw [e2] at him
    calc ‖s S a - s S' a‖ ≤ |(s S a - s S' a).re| + |(s S a - s S' a).im| :=
          Complex.norm_le_abs_re_add_abs_im _
      _ ≤ η := by linarith

end MumfordTateTateForms
