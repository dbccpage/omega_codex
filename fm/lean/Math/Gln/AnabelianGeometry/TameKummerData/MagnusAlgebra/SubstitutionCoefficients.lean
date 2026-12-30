import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.MagnusCongruences

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι κ μ : Type} [Fintype ι]

open Classical in
def tsW (ι : Type) [Fintype ι] (N : ℕ) : Finset (List ι) :=
  (Finset.range (N + 1)).biUnion fun l => Finset.univ.image fun v : Fin l → ι => List.ofFn v

theorem mem_words_iff_length_le {N : ℕ} {u : List ι} : u ∈ tsW ι N ↔ u.length ≤ N := by
  classical
  simp only [tsW, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨l, hl, v, rfl⟩
    simp only [List.length_ofFn]
    omega
  · intro h
    exact ⟨u.length, by omega, u.get, List.ofFn_get u⟩

def tsP (img : ι → NoncommPadicPowerSeries p κ) (u : List ι) : NoncommPadicPowerSeries p κ := prodL (u.map fun c => aug (img c))

theorem prodL_zero (l : List (NoncommPadicPowerSeries p κ)) (hl : ∀ f ∈ l, f [] = 0) (w : List κ)
    (hw : w.length < l.length) : prodL l w = 0 := by
  induction l generalizing w with
  | nil => simp at hw
  | cons f l ih =>
    show mul f (prodL l) w = 0
    unfold mul
    apply Finset.sum_eq_zero
    intro i hi
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp [hl f (by simp)]
    · rw [Finset.mem_range] at hi
      rw [ih (fun g hg => hl g (by simp [hg])) _ (by simp at hw ⊢; omega), mul_zero]

theorem wordProd_eq_zero_of_length_lt (img : ι → NoncommPadicPowerSeries p κ) (u : List ι) (w : List κ) (hw : w.length < u.length) :
    tsP img u w = 0 := by
  apply prodL_zero
  · intro f hf
    simp only [List.mem_map] at hf
    obtain ⟨c, -, rfl⟩ := hf
    simp [aug]
  · simpa using hw

theorem subst_apply_eq_sum_wordProd (img : ι → NoncommPadicPowerSeries p κ) (f : NoncommPadicPowerSeries p ι) (w : List κ) :
    subst img f w = ∑ u ∈ tsW ι w.length, f u * tsP img u w := by
  classical
  unfold subst tsW
  rw [Finset.sum_biUnion]
  · apply Finset.sum_congr rfl
    intro l _
    rw [Finset.sum_image (fun v _ v' _ h => List.ofFn_injective h)]
    apply Finset.sum_congr rfl
    intro v _
    rw [tsP, List.map_ofFn]
    rfl
  · intro l _ l' _ hne
    simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨v, rfl⟩ ⟨v', h⟩
    apply hne
    have := congrArg List.length h
    simpa using this.symm

theorem subst_apply_eq_sum_wordProd_of_length_le (img : ι → NoncommPadicPowerSeries p κ) (f : NoncommPadicPowerSeries p ι) (w : List κ) {N : ℕ}
    (hN : w.length ≤ N) : subst img f w = ∑ u ∈ tsW ι N, f u * tsP img u w := by
  rw [subst_apply_eq_sum_wordProd]
  apply Finset.sum_subset
  · intro u hu
    rw [mem_words_iff_length_le] at hu ⊢
    omega
  · intro u _ hu
    rw [mem_words_iff_length_le] at hu
    rw [wordProd_eq_zero_of_length_lt img u w (by omega), mul_zero]

theorem ncSeries_subst_add_aux (img : ι → NoncommPadicPowerSeries p κ) (f g : NoncommPadicPowerSeries p ι) :
    subst img (add f g) = add (subst img f) (subst img g) := by
  funext w
  show subst img (add f g) w = subst img f w + subst img g w
  simp only [subst_apply_eq_sum_wordProd, add, add_mul, Finset.sum_add_distrib]
theorem ncSeries_subst_smul_aux (img : ι → NoncommPadicPowerSeries p κ) (a : ℤ_[p]) (f : NoncommPadicPowerSeries p ι) :
    subst img (smul a f) = smul a (subst img f) := by
  funext w
  show subst img (smul a f) w = a * subst img f w
  simp only [subst_apply_eq_sum_wordProd, smul, mul_assoc, Finset.mul_sum]
theorem ncSeries_subst_neg_aux (img : ι → NoncommPadicPowerSeries p κ) (f : NoncommPadicPowerSeries p ι) :
    subst img (neg f) = neg (subst img f) := by
  funext w
  show subst img (neg f) w = - subst img f w
  simp only [subst_apply_eq_sum_wordProd, neg, neg_mul, Finset.sum_neg_distrib]
theorem magnusSubst_one (img : ι → NoncommPadicPowerSeries p κ) : subst img (one : NoncommPadicPowerSeries p ι) = one := by
  funext w
  rw [subst_apply_eq_sum_wordProd, Finset.sum_eq_single []]
  · simp [one, tsP, prodL]
  · intro u _ hu
    simp [one, hu]
  · intro h
    exact absurd (mem_words_iff_length_le.2 (Nat.zero_le _)) h

theorem subst_finset_sum_mul {α : Type} (img : ι → NoncommPadicPowerSeries p κ) (s : Finset α) (c : α → ℤ_[p])
    (F : α → NoncommPadicPowerSeries p ι) (w : List κ) :
    subst img (fun u => ∑ a ∈ s, c a * F a u) w = ∑ a ∈ s, c a * subst img (F a) w := by
  rw [subst_apply_eq_sum_wordProd img (fun u => ∑ a ∈ s, c a * F a u) w]
  simp only [subst_apply_eq_sum_wordProd, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem wordProd_append_eq_mul (img : ι → NoncommPadicPowerSeries p κ) (u1 u2 : List ι) :
    tsP img (u1 ++ u2) = mul (tsP img u1) (tsP img u2) := by
  simp only [tsP, List.map_append, prodL_append]

theorem ncSeries_subst_mul_aux (img : ι → NoncommPadicPowerSeries p κ) (f g : NoncommPadicPowerSeries p ι) :
    subst img (mul f g) = mul (subst img f) (subst img g) := by
  funext w
  set n := w.length with hn
  have hR : mul (subst img f) (subst img g) w =
      ∑ x ∈ tsW ι n ×ˢ tsW ι n, f x.1 * g x.2 * tsP img (x.1 ++ x.2) w := by
    show ∑ k ∈ Finset.range (w.length + 1), subst img f (w.take k) * subst img g (w.drop k) = _
    have h1 : ∀ k ∈ Finset.range (w.length + 1),
        subst img f (w.take k) * subst img g (w.drop k) =
          ∑ u1 ∈ tsW ι n, ∑ u2 ∈ tsW ι n,
            f u1 * g u2 * (tsP img u1 (w.take k) * tsP img u2 (w.drop k)) := by
      intro k _
      rw [subst_apply_eq_sum_wordProd_of_length_le img f _ (N := n) (by simp [hn]), subst_apply_eq_sum_wordProd_of_length_le img g _ (N := n) (by simp [hn]),
        Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro u1 _
      apply Finset.sum_congr rfl
      intro u2 _
      ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro u1 _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u2 _
    rw [← Finset.mul_sum, wordProd_append_eq_mul]
    rfl
  rw [hR, subst_apply_eq_sum_wordProd]
  have hL : ∀ u ∈ tsW ι n, mul f g u * tsP img u w =
      ∑ i ∈ Finset.range (u.length + 1), f (u.take i) * g (u.drop i) * tsP img u w := by
    intro u _
    show (∑ i ∈ Finset.range (u.length + 1), f (u.take i) * g (u.drop i)) * _ = _
    rw [Finset.sum_mul]
  rw [Finset.sum_congr rfl hL, Finset.sum_sigma']
  apply Finset.sum_bij_ne_zero (fun x _ _ => (x.1.take x.2, x.1.drop x.2))
  · intro x hx _
    simp only [Finset.mem_sigma, Finset.mem_range, mem_words_iff_length_le] at hx
    simp only [Finset.mem_product, mem_words_iff_length_le, List.length_take, List.length_drop]
    omega
  · intro x hx _ y hy _ hxy
    simp only [Prod.mk.injEq] at hxy
    simp only [Finset.mem_sigma, Finset.mem_range] at hx hy
    have h1 : x.2 = y.2 := by
      have := congrArg List.length hxy.1
      simp only [List.length_take] at this
      omega
    have h2 : x.1 = y.1 := by
      rw [← List.take_append_drop x.2 x.1, ← List.take_append_drop y.2 y.1, hxy.1, hxy.2]
    exact Sigma.ext h2 (heq_of_eq h1)
  · intro y hy hne
    simp only [Finset.mem_product, mem_words_iff_length_le] at hy
    have hlen : y.1.length + y.2.length ≤ n := by
      by_contra hc
      apply hne
      rw [wordProd_eq_zero_of_length_lt img _ w (by simp only [List.length_append]; omega), mul_zero]
    refine ⟨⟨y.1 ++ y.2, y.1.length⟩, ?_, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range, mem_words_iff_length_le, List.length_append]
      omega
    · intro h0
      apply hne
      simpa using h0
    · simp
  · intro x _ _
    simp only [List.take_append_drop]

theorem ncSeries_subst_apply_nil_aux (img : ι → NoncommPadicPowerSeries p κ) (f : NoncommPadicPowerSeries p ι) : subst img f [] = f [] := by
  rw [subst_apply_eq_sum_wordProd, Finset.sum_eq_single []]
  · simp [tsP, prodL, one]
  · intro u hu h
    rw [mem_words_iff_length_le] at hu
    simp at hu
    exact absurd hu h
  · intro h
    exact absurd (mem_words_iff_length_le.2 (Nat.zero_le _)) h
theorem ncSeries_eqUpTo_subst_aux (img : ι → NoncommPadicPowerSeries p κ) {n : ℕ} {f g : NoncommPadicPowerSeries p ι} (h : tEqUpTo n f g) :
    tEqUpTo n (subst img f) (subst img g) := by
  intro w hw
  rw [subst_apply_eq_sum_wordProd, subst_apply_eq_sum_wordProd]
  apply Finset.sum_congr rfl
  intro u hu
  rw [mem_words_iff_length_le] at hu
  rw [h u (by omega)]
theorem pow_dvd_subst_sub_subst_of_length_le (img : ι → NoncommPadicPowerSeries p κ) {n k : ℕ} {f g : NoncommPadicPowerSeries p ι}
    (h : ∀ u : List ι, u.length ≤ n → (p : ℤ_[p]) ^ k ∣ f u - g u) :
    ∀ w : List κ, w.length ≤ n → (p : ℤ_[p]) ^ k ∣ subst img f w - subst img g w := by
  intro w hw
  rw [subst_apply_eq_sum_wordProd, subst_apply_eq_sum_wordProd, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro u hu
  rw [mem_words_iff_length_le] at hu
  rw [← sub_mul]
  exact Dvd.dvd.mul_right (h u (by omega)) _

end NoncommPadicPowerSeries

end

end TameKummerData
