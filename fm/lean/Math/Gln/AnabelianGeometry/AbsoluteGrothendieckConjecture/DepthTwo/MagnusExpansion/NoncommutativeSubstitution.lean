import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.Statement

namespace AbsoluteGrothendieck.SenOperatorDepthTwo.Top

noncomputable section

open Finset

section Alg

variable {R : Type} [CommRing R] {h : ℕ}

def wordSeriesOne : List (Fin h) → R := fun w => if w = [] then 1 else 0

def wordSeriesX (i : Fin h) : List (Fin h) → R := fun w => if w = [i] then 1 else 0

def wordsLengthLe (h N : ℕ) : Finset (List (Fin h)) :=
  (List.finite_length_le (Fin h) N).toFinset

theorem mem_wordsLengthLe {N : ℕ} {u : List (Fin h)} : u ∈ wordsLengthLe h N ↔ u.length ≤ N := by
  simp [wordsLengthLe]

theorem sigma_nat_mk_eq {a b c d : ℕ} (h1 : a = c) (h2 : b = d) :
    (⟨a, b⟩ : Σ _ : ℕ, ℕ) = ⟨c, d⟩ := by
  subst h1; subst h2; rfl

theorem wordSeriesMul_wordSeriesMul_assoc (x y z : List (Fin h) → R) :
    wordSeriesMul (wordSeriesMul x y) z = wordSeriesMul x (wordSeriesMul y z) := by
  funext w
  simp only [wordSeriesMul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun a _ => (⟨a.2, a.1 - a.2⟩ : Σ _ : ℕ, ℕ))
    (fun b _ => (⟨b.1 + b.2, b.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_range, List.length_take, List.length_drop] at ha
    simp only [Finset.mem_sigma, Finset.mem_range, List.length_drop]
    omega
  · rintro ⟨j, k⟩ hb
    dsimp only at hb ⊢
    simp only [Finset.mem_sigma, Finset.mem_range, List.length_take, List.length_drop] at hb ⊢
    omega
  · rintro ⟨i, j⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_range, List.length_take] at ha
    exact sigma_nat_mk_eq (by dsimp only; omega) rfl
  · rintro ⟨j, k⟩ hb
    exact sigma_nat_mk_eq rfl (by dsimp only; omega)
  · rintro ⟨i, j⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_range, List.length_take] at ha
    have e1 : List.take j (List.take i w) = List.take j w := by
      rw [List.take_take]; congr 1; omega
    have e2 : List.drop j (List.take i w) = List.take (i - j) (List.drop j w) := by
      rw [List.drop_take]
    have e3 : List.drop (i - j) (List.drop j w) = List.drop i w := by
      rw [List.drop_drop]; congr 1; omega
    simp only
    rw [e1, e2, e3]
    ring

theorem wordSeriesOne_mul (y : List (Fin h) → R) : wordSeriesMul wordSeriesOne y = y := by
  funext w
  simp only [wordSeriesMul, wordSeriesOne]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i hi hi0
    have : List.take i w ≠ [] := by
      intro he
      rcases List.take_eq_nil_iff.1 he with h1 | h1
      · exact hi0 h1
      · subst h1; simp at hi; exact hi0 hi
    simp [this]
  · intro h0; simp at h0

theorem wordSeriesMul_one (x : List (Fin h) → R) : wordSeriesMul x wordSeriesOne = x := by
  funext w
  simp only [wordSeriesMul, wordSeriesOne]
  rw [Finset.sum_eq_single w.length]
  · simp
  · intro i hi hiw
    have : List.drop i w ≠ [] := by
      intro he
      have := congrArg List.length he
      simp at this hi; omega
    simp [this]
  · intro h0; simp at h0

theorem wordSeriesMul_left_cancel {x y y' : List (Fin h) → R} (hx : x [] = 1)
    (he : wordSeriesMul x y = wordSeriesMul x y') : y = y' := by
  have key : ∀ n, ∀ w : List (Fin h), w.length = n → y w = y' w := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro w hw
      have := congrFun he w
      simp only [wordSeriesMul] at this
      rw [Finset.sum_range_succ', Finset.sum_range_succ'] at this
      simp only [List.take_zero, List.drop_zero, hx, one_mul] at this
      have hs : ∑ i ∈ range w.length, x (List.take (i + 1) w) * y (List.drop (i + 1) w) =
          ∑ i ∈ range w.length, x (List.take (i + 1) w) * y' (List.drop (i + 1) w) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp only [Finset.mem_range] at hi
        rw [ih (List.drop (i + 1) w).length (by rw [List.length_drop]; omega) _ rfl]
      rw [hs] at this
      exact add_left_cancel this
  funext w
  exact key _ w rfl

def wordSeriesProd (a : Fin h → List (Fin h) → R) : List (Fin h) → List (Fin h) → R
  | [] => wordSeriesOne
  | i :: u => wordSeriesMul (a i) (wordSeriesProd a u)

def wordSeriesSubst (a : Fin h → List (Fin h) → R) (x : List (Fin h) → R) : List (Fin h) → R :=
  fun w => ∑ u ∈ wordsLengthLe h w.length, x u * wordSeriesProd a u w

theorem wordSeriesProd_append (a : Fin h → List (Fin h) → R) (u v : List (Fin h)) :
    wordSeriesProd a (u ++ v) = wordSeriesMul (wordSeriesProd a u) (wordSeriesProd a v) := by
  induction u with
  | nil => simp only [List.nil_append, wordSeriesProd]; rw [wordSeriesOne_mul]
  | cons i u ih => simp only [List.cons_append, wordSeriesProd, ih, wordSeriesMul_wordSeriesMul_assoc]

theorem wordSeriesProd_low {a : Fin h → List (Fin h) → R} (ha : ∀ i, a i [] = 0) :
    ∀ (u w : List (Fin h)), w.length < u.length → wordSeriesProd a u w = 0
  | [], w, hw => by simp at hw
  | i :: u, w, hw => by
    simp only [wordSeriesProd, wordSeriesMul]
    apply Finset.sum_eq_zero
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp [ha]
    · rw [wordSeriesProd_low ha u (List.drop k w) (by
        simp only [List.length_drop]; simp at hw hk; omega), mul_zero]

theorem sum_wordsLengthLe_take_drop (N : ℕ) (G : List (Fin h) → List (Fin h) → R)
    (hG : ∀ u v, N < u.length + v.length → G u v = 0) :
    ∑ w ∈ wordsLengthLe h N, ∑ i ∈ range (w.length + 1), G (w.take i) (w.drop i) =
      ∑ u ∈ wordsLengthLe h N, ∑ v ∈ wordsLengthLe h N, G u v := by
  rw [Finset.sum_sigma', ← Finset.sum_product']
  have hf : ∑ q ∈ (wordsLengthLe h N ×ˢ wordsLengthLe h N).filter
      (fun q : List (Fin h) × List (Fin h) => q.1.length + q.2.length ≤ N), G q.1 q.2 =
      ∑ q ∈ wordsLengthLe h N ×ˢ wordsLengthLe h N, G q.1 q.2 :=
    Finset.sum_filter_of_ne fun q _ hq => by
      by_contra hc; exact hq (hG _ _ (by omega))
  rw [← hf]
  refine Finset.sum_bij' (fun a _ => (a.1.take a.2, a.1.drop a.2))
    (fun b _ => (⟨b.1 ++ b.2, b.1.length⟩ : Σ _ : List (Fin h), ℕ)) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨w, i⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_range, mem_wordsLengthLe] at ha
    simp only [Finset.mem_filter, Finset.mem_product, mem_wordsLengthLe, List.length_take,
      List.length_drop]
    omega
  · rintro ⟨u, v⟩ hb
    simp only [Finset.mem_filter, Finset.mem_product, mem_wordsLengthLe] at hb
    simp only [Finset.mem_sigma, Finset.mem_range, mem_wordsLengthLe, List.length_append]
    omega
  · rintro ⟨w, i⟩ ha
    simp only [Finset.mem_sigma, Finset.mem_range, mem_wordsLengthLe] at ha
    simp only [List.take_append_drop, List.length_take]
    congr 1
    · omega
  · rintro ⟨u, v⟩ hb
    simp
  · rintro ⟨w, i⟩ ha
    rfl

theorem wordSeriesSubst_mul {a : Fin h → List (Fin h) → R} (ha : ∀ i, a i [] = 0)
    (x y : List (Fin h) → R) :
    wordSeriesSubst a (wordSeriesMul x y) = wordSeriesMul (wordSeriesSubst a x) (wordSeriesSubst a y) := by
  funext w
  have hlow := wordSeriesProd_low ha
  have hext : ∀ (m : ℕ) (z : List (Fin h) → R) (t : List (Fin h)), t.length ≤ m →
      ∑ u ∈ wordsLengthLe h t.length, z u * wordSeriesProd a u t =
        ∑ u ∈ wordsLengthLe h m, z u * wordSeriesProd a u t := by
    intro m z t ht
    refine Finset.sum_subset (fun u hu => ?_) (fun u _ hu => ?_)
    · rw [mem_wordsLengthLe] at hu ⊢; omega
    · rw [mem_wordsLengthLe] at hu
      rw [hlow u t (by omega), mul_zero]
  have hR : wordSeriesMul (wordSeriesSubst a x) (wordSeriesSubst a y) w =
      ∑ u ∈ wordsLengthLe h w.length, ∑ v ∈ wordsLengthLe h w.length,
        x u * y v * wordSeriesProd a (u ++ v) w := by
    simp only [wordSeriesMul, wordSeriesSubst]
    rw [Finset.sum_congr rfl fun j hj => by
      rw [hext w.length x (List.take j w) (by simp),
        hext w.length y (List.drop j w) (by simp), Finset.sum_mul_sum]]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [wordSeriesProd_append, wordSeriesMul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hR]
  simp only [wordSeriesSubst, wordSeriesMul, Finset.sum_mul]
  rw [← sum_wordsLengthLe_take_drop w.length (fun u v => x u * y v * wordSeriesProd a (u ++ v) w)
    (fun u v huv => by rw [hlow _ _ (by simpa using huv), mul_zero])]
  refine Finset.sum_congr rfl fun w' _ => Finset.sum_congr rfl fun i _ => ?_
  simp only [List.take_append_drop]

theorem wordSeriesSubst_one (a : Fin h → List (Fin h) → R) :
    wordSeriesSubst a wordSeriesOne = wordSeriesOne := by
  funext w
  simp only [wordSeriesSubst]
  rw [Finset.sum_eq_single []]
  · simp [wordSeriesOne, wordSeriesProd]
  · intro u _ hu; simp [wordSeriesOne, hu]
  · intro h0; exact absurd (mem_wordsLengthLe.2 (Nat.zero_le _)) h0

theorem wordSeriesSubst_sub (a : Fin h → List (Fin h) → R) (x y : List (Fin h) → R) :
    wordSeriesSubst a (x - y) = wordSeriesSubst a x - wordSeriesSubst a y := by
  funext w
  simp only [wordSeriesSubst, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem gen1_eq (i : Fin h) (u : List (Fin h)) :
    (wordSeriesOnePlusX i u : R) = wordSeriesOne u + wordSeriesX i u := by
  simp only [wordSeriesOnePlusX, wordSeriesOne, wordSeriesX]
  by_cases h1 : u = [] <;> by_cases h2 : u = [i] <;> simp_all

theorem wordSeriesSubst_gen {a : Fin h → List (Fin h) → R} (ha : ∀ i, a i [] = 0) (i : Fin h) :
    wordSeriesSubst a (wordSeriesOnePlusX i) = fun w => wordSeriesOne w + a i w := by
  funext w
  simp only [wordSeriesSubst]
  rcases w with _ | ⟨j, r⟩
  · rw [Finset.sum_eq_single []]
    · simp [wordSeriesOnePlusX, wordSeriesProd, wordSeriesOne, ha]
    · intro u hu hu0
      rw [mem_wordsLengthLe] at hu
      exact absurd (List.eq_nil_of_length_eq_zero (by simpa using hu)) hu0
    · intro h0; exact absurd (mem_wordsLengthLe.2 (Nat.zero_le _)) h0
  · rw [Finset.sum_eq_add_of_mem [] [i] (mem_wordsLengthLe.2 (Nat.zero_le _))
      (mem_wordsLengthLe.2 (by simp)) (by simp)]
    · simp only [wordSeriesOnePlusX, wordSeriesProd, true_or, or_true, if_true, one_mul, wordSeriesMul_one]
    · intro u _ hu
      simp [wordSeriesOnePlusX, hu.1, hu.2]

def wordSeriesCongMod (q : R) (n : ℕ) (x y : List (Fin h) → R) : Prop :=
  ∀ u : List (Fin h), u.length ≤ n → q ∣ x u - y u

theorem wordSeriesCongMod_mul {q : R} {n : ℕ} {x x' y y' : List (Fin h) → R}
    (hx : wordSeriesCongMod q n x x') (hy : wordSeriesCongMod q n y y') :
    wordSeriesCongMod q n (wordSeriesMul x y) (wordSeriesMul x' y') := by
  intro w hw
  simp only [wordSeriesMul, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i _
  have h1 := hx (w.take i) (by simp; omega)
  have h2 := hy (w.drop i) (by simp; omega)
  have e : x (w.take i) * y (w.drop i) - x' (w.take i) * y' (w.drop i) =
      x (w.take i) * (y (w.drop i) - y' (w.drop i)) +
        (x (w.take i) - x' (w.take i)) * y' (w.drop i) := by ring
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right h2 _) (dvd_mul_of_dvd_left h1 _)

theorem wordSeriesProd_cong {q : R} {n : ℕ} {a b : Fin h → List (Fin h) → R}
    (hab : ∀ i, wordSeriesCongMod q n (a i) (b i)) :
    ∀ u, wordSeriesCongMod q n (wordSeriesProd a u) (wordSeriesProd b u)
  | [] => fun w _ => by simp [wordSeriesProd]
  | i :: u => by
    simp only [wordSeriesProd]
    exact wordSeriesCongMod_mul (hab i) (wordSeriesProd_cong hab u)

theorem wordSeriesProd_X : ∀ (u w : List (Fin h)),
    wordSeriesProd (R := R) wordSeriesX u w = if w = u then 1 else 0
  | [], w => by simp [wordSeriesProd, wordSeriesOne]
  | i :: u, w => by
    simp only [wordSeriesProd, wordSeriesMul]
    rcases w with _ | ⟨j, r⟩
    · simp [wordSeriesX]
    · rw [Finset.sum_eq_single 1]
      · simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero,
          wordSeriesX, wordSeriesProd_X u r]
        by_cases hji : j = i <;> by_cases hru : r = u <;> simp [hji, hru]
      · intro k hk hk1
        have : wordSeriesX (R := R) i (List.take k (j :: r)) = 0 := by
          simp only [wordSeriesX]
          rw [if_neg]
          intro he
          have := congrArg List.length he
          simp at this hk
          omega
        rw [this, zero_mul]
      · intro h1; simp at h1

theorem sum_Wd {n : ℕ} (w : nonemptyWordLe h n) (c : List (Fin h) → R)
    (Q : List (Fin h) → List (Fin h) → R) (hQ : ∀ u, w.1.length < u.length → Q u w.1 = 0)
    (h0 : c [] * Q [] w.1 = 0) :
    ∑ u ∈ wordsLengthLe h w.1.length, c u * Q u w.1 = ∑ u : nonemptyWordLe h n, c u.1 * Q u.1 w.1 := by
  have e1 : ∑ u ∈ wordsLengthLe h w.1.length, c u * Q u w.1 =
      ∑ u ∈ wordsLengthLe h n, c u * Q u w.1 := by
    refine Finset.sum_subset (fun u hu => ?_) (fun u _ hu => ?_)
    · rw [mem_wordsLengthLe] at hu ⊢; exact hu.trans w.2.2
    · rw [mem_wordsLengthLe] at hu
      rw [hQ u (by omega), mul_zero]
  have e2 : ∑ u : nonemptyWordLe h n, c u.1 * Q u.1 w.1 =
      ∑ u ∈ (wordsLengthLe h n).filter (fun u => 1 ≤ u.length), c u * Q u w.1 := by
    rw [Finset.sum_subtype ((wordsLengthLe h n).filter (fun u => 1 ≤ u.length))
      (p := fun u : List (Fin h) => 1 ≤ u.length ∧ u.length ≤ n)
      (fun u => by simp only [Finset.mem_filter, mem_wordsLengthLe]; tauto)]
  have e3 : ∑ u ∈ (wordsLengthLe h n).filter (fun u => 1 ≤ u.length), c u * Q u w.1 =
      ∑ u ∈ wordsLengthLe h n, c u * Q u w.1 :=
    Finset.sum_filter_of_ne fun u _ hu => by
      by_contra hc
      have : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      exact hu h0
  rw [e1, e2, e3]

end Alg

end

end AbsoluteGrothendieck.SenOperatorDepthTwo.Top
