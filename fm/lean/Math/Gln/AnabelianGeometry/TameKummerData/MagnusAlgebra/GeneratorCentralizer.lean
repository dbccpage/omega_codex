import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.FreeProPGroupLemmas
import Gln.ForMathlib.Compatibility.MemLp

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι : Type} [DecidableEq ι]

def isSingleLetterWord (c : ι) (w : List ι) : Prop := ∀ x ∈ w, x = c

open Classical in
def singleLetterPart (c : ι) (f : NoncommPadicPowerSeries p ι) : NoncommPadicPowerSeries p ι := fun w => if isSingleLetterWord c w then f w else 0

theorem only_nil (c : ι) : isSingleLetterWord c [] := by simp [isSingleLetterWord]

theorem only_append {c : ι} {u v : List ι} :
    isSingleLetterWord c (u ++ v) ↔ isSingleLetterWord c u ∧ isSingleLetterWord c v := by
  unfold isSingleLetterWord; simp [or_imp, forall_and]

theorem not_only_drop {c : ι} {w : List ι} (hn : ¬ isSingleLetterWord c w) (b : ℕ)
    (ht : isSingleLetterWord c (w.take b)) : ¬ isSingleLetterWord c (w.drop b) := by
  intro hd; apply hn; rw [← List.take_append_drop b w, only_append]; exact ⟨ht, hd⟩

theorem not_only_take {c : ι} {w : List ι} (hn : ¬ isSingleLetterWord c w) (b : ℕ)
    (hd : isSingleLetterWord c (w.drop b)) : ¬ isSingleLetterWord c (w.take b) := by
  intro ht; apply hn; rw [← List.take_append_drop b w, only_append]; exact ⟨ht, hd⟩

theorem mul_eq_zero_of_not_isSingleLetterWord {c : ι} {f g : NoncommPadicPowerSeries p ι} (hf : ∀ w, ¬ isSingleLetterWord c w → f w = 0)
    (hg : ∀ w, ¬ isSingleLetterWord c w → g w = 0) : ∀ w, ¬ isSingleLetterWord c w → mul f g w = 0 := by
  intro w hw
  simp only [mul]
  apply Finset.sum_eq_zero
  intro b _
  by_cases ht : isSingleLetterWord c (w.take b)
  · rw [hg _ (not_only_drop hw b ht), mul_zero]
  · rw [hf _ ht, zero_mul]

theorem one_eq_zero_of_not_isSingleLetterWord (c : ι) : ∀ w, ¬ isSingleLetterWord c w → (one : NoncommPadicPowerSeries p ι) w = 0 := by
  intro w hw
  have : w ≠ [] := by rintro rfl; exact hw (only_nil c)
  simp [one, this]

theorem gen_eq_zero_of_not_isSingleLetterWord (c : ι) : ∀ w, ¬ isSingleLetterWord c w → (gen c : NoncommPadicPowerSeries p ι) w = 0 := by
  intro w hw
  have h1 : w ≠ [] := by rintro rfl; exact hw (only_nil c)
  have h2 : w ≠ [c] := by rintro rfl; exact hw (by simp [isSingleLetterWord])
  simp [gen, add, one, var, h1, h2]

theorem aug_supp {c : ι} {f : NoncommPadicPowerSeries p ι} (hf : ∀ w, ¬ isSingleLetterWord c w → f w = 0) :
    ∀ w, ¬ isSingleLetterWord c w → aug f w = 0 := by
  intro w hw
  by_cases h : w = []
  · simp [aug, h]
  · simp only [aug, if_neg h]; exact hf w hw

theorem npow_supp {c : ι} {f : NoncommPadicPowerSeries p ι} (hf : ∀ w, ¬ isSingleLetterWord c w → f w = 0) (n : ℕ) :
    ∀ w, ¬ isSingleLetterWord c w → npow f n w = 0 := by
  induction n with
  | zero => exact one_eq_zero_of_not_isSingleLetterWord c
  | succ n ih => exact mul_eq_zero_of_not_isSingleLetterWord ih hf

theorem padicIntPow_gen_eq_zero_of_not_isSingleLetterWord (c : ι) (a : ℤ_[p]) :
    ∀ w, ¬ isSingleLetterWord c w → padicIntPow (gen c : NoncommPadicPowerSeries p ι) a w = 0 := by
  intro w hw
  simp only [padicIntPow]
  apply Finset.sum_eq_zero
  intro n _
  rw [npow_supp (aug_supp (gen_eq_zero_of_not_isSingleLetterWord c)) n w hw, mul_zero]

theorem padicIntPow_apply_singleton (g : NoncommPadicPowerSeries p ι) (a : ℤ_[p]) (f : ι) : padicIntPow g a [f] = a * g [f] := by
  simp only [padicIntPow, List.length_singleton, Finset.sum_range_succ, Finset.sum_range_zero]
  show 0 + Ring.choose a 0 * one [f] + Ring.choose a 1 * mul one (aug g) [f] = a * g [f]
  rw [tr_one_mul]; simp [one, aug]

theorem only_comm {c : ι} {f g : NoncommPadicPowerSeries p ι} (hf : ∀ w, ¬ isSingleLetterWord c w → f w = 0)
    (hg : ∀ w, ¬ isSingleLetterWord c w → g w = 0) : mul f g = mul g f := by
  funext w
  by_cases h : isSingleLetterWord c w
  · obtain ⟨m, rfl⟩ : ∃ m, w = List.replicate m c := ⟨_, List.eq_replicate_iff.2 ⟨rfl, h⟩⟩
    simp only [mul, List.length_replicate]
    rw [← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    simp only [List.take_replicate, List.drop_replicate]
    rw [mul_comm]
    congr 2 <;> congr 1 <;> omega
  · rw [mul_eq_zero_of_not_isSingleLetterWord hf hg w h, mul_eq_zero_of_not_isSingleLetterWord hg hf w h]

section Supp

variable {c : ι} {Y z : NoncommPadicPowerSeries p ι}

theorem coeff_mul_apply_cons_eq_coeff_mul_apply_concat (hY : ∀ w, ¬ isSingleLetterWord c w → Y w = 0) (hY0 : Y [] = 0)
    (hc : mul z Y = mul Y z) {L : ℕ} (IH : ∀ v : List ι, v.length < L → ¬ isSingleLetterWord c v → z v = 0)
    (e : ι) (v : List ι) (hv : (e :: v).length = L) (hn : ¬ isSingleLetterWord c (e :: v)) :
    Y [c] * z (e :: v) = Y [e] * z (v ++ [c]) := by
  have hvl : v.length + 1 = L := by simpa using hv
  have hn' : ¬ isSingleLetterWord c ((e :: v) ++ [c]) := by
    rw [only_append]; exact fun h => hn h.1
  have h1 : mul z Y ((e :: v) ++ [c]) = z (e :: v) * Y [c] := by
    simp only [mul]
    rw [Finset.sum_eq_single L]
    · rw [List.take_left' hv, List.drop_left' hv]
    · intro b hb hne
      rw [Finset.mem_range] at hb
      simp at hb
      by_cases hbL : b = L + 1
      · subst hbL
        rw [List.drop_eq_nil_of_le (by simp; omega), hY0, mul_zero]
      · by_cases hd : isSingleLetterWord c (((e :: v) ++ [c]).drop b)
        · rw [IH _ (by simp; omega)
            (not_only_take hn' b hd), zero_mul]
        · rw [hY _ hd, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 (by simp; omega)) h
  have h2 : mul Y z (e :: (v ++ [c])) = Y [e] * z (v ++ [c]) := by
    have hn2 : ¬ isSingleLetterWord c (e :: (v ++ [c])) := by rwa [← List.cons_append]
    simp only [mul]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b hb hne
      rw [Finset.mem_range] at hb
      simp at hb
      rcases Nat.lt_or_ge b 1 with hb1 | hb1
      · obtain rfl : b = 0 := by omega
        simp [hY0]
      · by_cases ht : isSingleLetterWord c ((e :: (v ++ [c])).take b)
        · rw [IH _ (by simp; omega)
            (not_only_drop hn2 b ht), mul_zero]
        · rw [hY _ ht, zero_mul]
    · intro h; exact absurd (Finset.mem_range.2 (by simp)) h
  rw [mul_comm, ← h1, ← h2, hc]
  rfl

theorem apply_replicate_append_cons_eq_zero (hY : ∀ w, ¬ isSingleLetterWord c w → Y w = 0) (ha : Y [c] ≠ 0) {L : ℕ}
    (E : ∀ (e : ι) (v : List ι), (e :: v).length = L → ¬ isSingleLetterWord c (e :: v) →
      Y [c] * z (e :: v) = Y [e] * z (v ++ [c])) :
    ∀ (m : ℕ) (v : List ι) (d : ι), d ≠ c → (List.replicate m c ++ d :: v).length = L →
      z (List.replicate m c ++ d :: v) = 0 := by
  intro m
  induction m with
  | zero =>
    intro v d hd hL
    simp only [List.replicate_zero, List.nil_append] at hL ⊢
    have hnd : ¬ isSingleLetterWord c (d :: v) := fun h => hd (h d (by simp))
    have := E d v hL hnd
    rw [hY [d] (fun h => hd (h d (by simp))), zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_left ha
  | succ m ih =>
    intro v d hd hL
    have hnd : ¬ isSingleLetterWord c (c :: (List.replicate m c ++ d :: v)) := fun h => hd (h d (by simp))
    rw [List.replicate_succ, List.cons_append] at hL ⊢
    have := E c _ hL hnd
    have e2 : List.replicate m c ++ d :: v ++ [c] = List.replicate m c ++ d :: (v ++ [c]) := by simp
    rw [e2, ih (v ++ [c]) d hd (by simp at hL ⊢; omega), mul_zero] at this
    exact (mul_eq_zero.1 this).resolve_left ha

theorem apply_replicate_append_eq_zero (hY : ∀ w, ¬ isSingleLetterWord c w → Y w = 0) (ha : Y [c] ≠ 0) {L : ℕ}
    (E : ∀ (e : ι) (v : List ι), (e :: v).length = L → ¬ isSingleLetterWord c (e :: v) →
      Y [c] * z (e :: v) = Y [e] * z (v ++ [c])) :
    ∀ w : List ι, ¬ isSingleLetterWord c w → ∀ m : ℕ, (List.replicate m c ++ w).length = L →
      z (List.replicate m c ++ w) = 0 := by
  intro w
  induction w with
  | nil => intro h; exact absurd (only_nil c) h
  | cons e w ih =>
    intro hn m hL
    by_cases he : e = c
    · subst he
      have hw : ¬ isSingleLetterWord e w := fun h => hn (by
        intro x hx; rcases List.mem_cons.1 hx with rfl | hx; rfl; exact h x hx)
      have e2 : List.replicate m e ++ e :: w = List.replicate (m + 1) e ++ w := by
        rw [List.replicate_succ']; simp
      rw [e2] at hL ⊢
      exact ih hw (m + 1) hL
    · exact apply_replicate_append_cons_eq_zero hY ha E m w e he hL

theorem eq_zero_of_commute_of_not_isSingleLetterWord (hY : ∀ w, ¬ isSingleLetterWord c w → Y w = 0) (hY0 : Y [] = 0) (ha : Y [c] ≠ 0)
    (hc : mul z Y = mul Y z) : ∀ w, ¬ isSingleLetterWord c w → z w = 0 := by
  suffices h : ∀ L : ℕ, ∀ w : List ι, w.length = L → ¬ isSingleLetterWord c w → z w = 0 from
    fun w => h _ w rfl
  intro L
  induction L using Nat.strong_induction_on with
  | _ L IH =>
    have IH' : ∀ v : List ι, v.length < L → ¬ isSingleLetterWord c v → z v = 0 := fun v hv => IH _ hv v rfl
    intro w hw hn
    have := apply_replicate_append_eq_zero hY ha (coeff_mul_apply_cons_eq_coeff_mul_apply_concat hY hY0 hc IH') w hn 0 (by simpa using hw)
    simpa using this

end Supp

theorem singleLetterPart_mul (c : ι) (f g : NoncommPadicPowerSeries p ι) :
    singleLetterPart c (mul f g) = mul (singleLetterPart c f) (singleLetterPart c g) := by
  have hf : ∀ w, ¬ isSingleLetterWord c w → singleLetterPart c f w = 0 := fun w hw => by simp [singleLetterPart, hw]
  have hg : ∀ w, ¬ isSingleLetterWord c w → singleLetterPart c g w = 0 := fun w hw => by simp [singleLetterPart, hw]
  funext w
  by_cases h : isSingleLetterWord c w
  · have ht : ∀ b, isSingleLetterWord c (w.take b) := fun b x hx => h x (List.mem_of_mem_take hx)
    have hd : ∀ b, isSingleLetterWord c (w.drop b) := fun b x hx => h x (List.mem_of_mem_drop hx)
    simp only [singleLetterPart, if_pos h, mul, if_pos (ht _), if_pos (hd _)]
  · rw [mul_eq_zero_of_not_isSingleLetterWord hf hg w h]
    simp [singleLetterPart, h]

theorem singleLetterPart_one (c : ι) : singleLetterPart c (one : NoncommPadicPowerSeries p ι) = one := by
  funext w
  by_cases h : isSingleLetterWord c w
  · simp [singleLetterPart, h]
  · simp only [singleLetterPart, if_neg h]; exact (one_eq_zero_of_not_isSingleLetterWord c w h).symm

theorem singleLetterPart_eq_self {c : ι} {f : NoncommPadicPowerSeries p ι} (hf : ∀ w, ¬ isSingleLetterWord c w → f w = 0) :
    singleLetterPart c f = f := by
  funext w
  by_cases h : isSingleLetterWord c w
  · simp [singleLetterPart, h]
  · simp only [singleLetterPart, if_neg h]; exact (hf w h).symm

theorem singleLetterPart_inv (c : ι) {f : NoncommPadicPowerSeries p ι} (hf : f [] = 1) : singleLetterPart c (inv f) = inv (singleLetterPart c f) := by
  apply ncSeries_eq_inv_of_mul_eq_one
  · rw [← singleLetterPart_mul, tr_inv_mul hf, singleLetterPart_one]
  · simp [singleLetterPart, only_nil, hf]

theorem pi_gen_ne {c d : ι} (hd : d ≠ c) : singleLetterPart c (gen d : NoncommPadicPowerSeries p ι) = one := by
  funext w
  by_cases h : isSingleLetterWord c w
  · have h2 : w ≠ [d] := by rintro rfl; exact hd (h d (by simp))
    simp [singleLetterPart, h, gen, add, var, h2]
  · simp only [singleLetterPart, if_neg h]; exact (one_eq_zero_of_not_isSingleLetterWord c w h).symm

theorem pi_magnus (c : ι) (w : FreeGroup ι) :
    ∃ n : ℤ, singleLetterPart c (magnus w : NoncommPadicPowerSeries p ι) = padicIntPow (gen c) (n : ℤ_[p]) := by
  have hg1 := ncSeries_gen_apply_nil (p := p) c
  induction w using CompatibilityTheory.FreeGroup.induction_on with
  | C1 => exact ⟨0, by rw [magnus_map_one, singleLetterPart_one, Int.cast_zero, padicIntPow_zero]⟩
  | of d =>
    by_cases hd : d = c
    · subst hd
      exact ⟨1, by rw [magnus_of, singleLetterPart_eq_self (gen_eq_zero_of_not_isSingleLetterWord d), Int.cast_one, padicIntPow_one hg1]⟩
    · exact ⟨0, by rw [magnus_of, pi_gen_ne hd, Int.cast_zero, padicIntPow_zero]⟩
  | inv_of d _ =>
    rw [magnus_of_inv, singleLetterPart_inv c (ncSeries_gen_apply_nil d)]
    by_cases hd : d = c
    · subst hd
      exact ⟨-1, by rw [singleLetterPart_eq_self (gen_eq_zero_of_not_isSingleLetterWord d), inv_eq_padicIntPow_neg_one hg1, Int.cast_neg, Int.cast_one]⟩
    · exact ⟨0, by rw [pi_gen_ne hd, ncSeries_inv_one, Int.cast_zero, padicIntPow_zero]⟩
  | mul x y hx hy =>
    obtain ⟨n, hn⟩ := hx
    obtain ⟨m, hm⟩ := hy
    exact ⟨n + m, by rw [magnus_map_mul, singleLetterPart_mul, hn, hm, Int.cast_add, padicIntPow_add hg1]⟩

theorem pow_of_only {c : ι} {z : NoncommPadicPowerSeries p ι} (hz : z ∈ F p ι)
    (hs : ∀ w, ¬ isSingleLetterWord c w → z w = 0) : z = padicIntPow (gen c) (z [c]) := by
  have hg1 := ncSeries_gen_apply_nil (p := p) c
  funext u
  apply padicInt_eq_of_forall_pow_dvd_sub
  intro k
  obtain ⟨K, hK⟩ := padicIntPow_coeffwise_continuous hg1 k u.length
  obtain ⟨w, hw⟩ := hz (u.length + 1) (k + K)
  obtain ⟨n, hn⟩ := pi_magnus (p := p) c w
  have hpi : ∀ v : List ι, v.length ≤ u.length + 1 →
      (p : ℤ_[p]) ^ (k + K) ∣ z v - padicIntPow (gen c) (n : ℤ_[p]) v := by
    intro v hv
    rw [← hn]
    rw [show z v = singleLetterPart c z v by rw [singleLetterPart_eq_self hs]]
    simp only [singleLetterPart]
    split_ifs
    · exact hw v hv
    · simp
  have h1 := hpi [c] (by simp)
  rw [padicIntPow_apply_singleton, show (gen c : NoncommPadicPowerSeries p ι) [c] = 1 by simp [gen, add, one, var],
    mul_one] at h1
  have h2 := hK (z [c]) (n : ℤ_[p]) ((pow_dvd_pow _ (by omega)).trans h1) u le_rfl
  have h3 := (pow_dvd_pow _ (by omega : k ≤ k + K)).trans (hpi u (by omega))
  have := dvd_sub h3 h2
  rwa [sub_sub_sub_cancel_right] at this

theorem exists_eq_pow_of_commute_gen {c : ι} {z : NoncommPadicPowerSeries p ι} (hz : z ∈ F p ι)
    (hc : mul z (gen c) = mul (gen c) z) : ∃ a : ℤ_[p], z = padicIntPow (gen c) a := by
  have hg1 := ncSeries_gen_apply_nil (p := p) c
  rw [ncSeries_eq_one_add_aug hg1, tr_mul_add, tr_mul_one, tr_add_mul, tr_one_mul] at hc
  have hc' : mul z (aug (gen c)) = mul (aug (gen c)) z := by
    funext w; have := congrFun hc w; simp only [add] at this; exact add_left_cancel this
  have hs := eq_zero_of_commute_of_not_isSingleLetterWord (aug_supp (gen_eq_zero_of_not_isSingleLetterWord c)) (by simp [aug])
    (by simp [aug, gen, add, one, var]) hc'
  exact ⟨_, pow_of_only hz hs⟩

theorem commute_gen_of_commute_padicIntPow_gen {c : ι} {z : NoncommPadicPowerSeries p ι} {a : ℤ_[p]} (ha : a ≠ 0)
    (hc : mul z (padicIntPow (gen c) a) = mul (padicIntPow (gen c) a) z) : mul z (gen c) = mul (gen c) z := by
  have hg1 := ncSeries_gen_apply_nil (p := p) c
  have hz1 := padicIntPow_apply_nil hg1 a
  rw [ncSeries_eq_one_add_aug hz1, tr_mul_add, tr_mul_one, tr_add_mul, tr_one_mul] at hc
  have hc' : mul z (aug (padicIntPow (gen c) a)) = mul (aug (padicIntPow (gen c) a)) z := by
    funext w; have := congrFun hc w; simp only [add] at this; exact add_left_cancel this
  have hY1 : aug (padicIntPow (gen c) a) [c] = a := by
    simp only [aug, if_neg (List.cons_ne_nil c [])]
    rw [padicIntPow_apply_singleton]; simp [gen, add, one, var]
  have hs := eq_zero_of_commute_of_not_isSingleLetterWord (aug_supp (padicIntPow_gen_eq_zero_of_not_isSingleLetterWord c a)) (by simp [aug]) (by rwa [hY1]) hc'
  exact only_comm hs (gen_eq_zero_of_not_isSingleLetterWord c)

end NoncommPadicPowerSeries

end

end TameKummerData
