import Gln.AnabelianGeometry.TameKummerData.MarkedActions.MagnusMetabelianQuotient
import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.Substitution
import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.Ring

namespace TameKummerData

noncomputable section

open Classical NoncommPadicPowerSeries S6Cusps MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

def wordMultidegree (u : List (Fin 2)) : Fin 2 →₀ ℕ := Multiset.toFinsupp (u : Multiset (Fin 2))

theorem aUm_wt_apply (u : List (Fin 2)) (i : Fin 2) : wordMultidegree u i = u.count i := by
  simp [wordMultidegree, Multiset.toFinsupp_apply]

theorem aUm_wt_append (u v : List (Fin 2)) : wordMultidegree (u ++ v) = wordMultidegree u + wordMultidegree v := by
  ext i
  simp [aUm_wt_apply, List.count_append]

theorem aUm_wt_len (u : List (Fin 2)) : wordMultidegree u 0 + wordMultidegree u 1 = u.length := by
  simp only [aUm_wt_apply]
  induction u with
  | nil => simp
  | cons a u ih =>
    fin_cases a <;> simp [List.count_cons] <;> omega

theorem aUm_wt_nil : wordMultidegree [] = 0 := by
  ext i; simp [aUm_wt_apply]

theorem aUm_wt_eq_zero {u : List (Fin 2)} (h : wordMultidegree u = 0) : u = [] := by
  have := aUm_wt_len u
  rw [h] at this
  simp at this
  exact List.eq_nil_of_length_eq_zero this.symm

def wordsOfMultidegree (k : Fin 2 →₀ ℕ) : Finset (List (Fin 2)) :=
  (tsW (Fin 2) (k 0 + k 1)).filter fun u => wordMultidegree u = k

theorem aUm_mem_W {k : Fin 2 →₀ ℕ} {u : List (Fin 2)} : u ∈ wordsOfMultidegree k ↔ wordMultidegree u = k := by
  unfold wordsOfMultidegree
  rw [Finset.mem_filter, mem_words_iff_length_le]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [← h, aUm_wt_len]

theorem aUm_count_ofFn {n : ℕ} (v : Fin n → Fin 2) (a : Fin 2) :
    (List.ofFn v).count a = (Finset.univ.filter fun i => v i = a).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.count_cons, ih, Finset.card_filter, Finset.card_filter,
      Fin.sum_univ_succ]
    by_cases h : v 0 = a <;> simp [h] <;> omega

theorem aUm_ab_eq (f : NoncommPadicPowerSeries p (Fin 2)) (k : Fin 2 →₀ ℕ) :
    commutativeImage f k = ∑ u ∈ wordsOfMultidegree k, f u := by
  unfold commutativeImage
  symm
  have himg : wordsOfMultidegree k = ((Finset.univ : Finset (Fin (k 0 + k 1) → Fin 2)).filter
      (fun v => (Finset.univ.filter fun i => v i = 0).card = k 0)).image List.ofFn := by
    ext u
    rw [aUm_mem_W, Finset.mem_image]
    constructor
    · intro h
      have hl : u.length = k 0 + k 1 := by rw [← h, aUm_wt_len]
      refine ⟨fun i => u.get (Fin.cast hl.symm i), ?_, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [← aUm_count_ofFn]
        have : List.ofFn (fun i : Fin (k 0 + k 1) => u.get (Fin.cast hl.symm i)) = u :=
          List.ext_get (by simp [hl]) (fun n h1 h2 => by simp)
        rw [this, ← aUm_wt_apply, h]
      · exact List.ext_get (by simp [hl]) (fun n h1 h2 => by simp)
    · rintro ⟨v, hv, rfl⟩
      rw [Finset.mem_filter] at hv
      have h0 : wordMultidegree (List.ofFn v) 0 = k 0 := by rw [aUm_wt_apply, aUm_count_ofFn, hv.2]
      have hl := aUm_wt_len (List.ofFn v)
      rw [List.length_ofFn] at hl
      ext i
      fin_cases i
      · exact h0
      · show wordMultidegree (List.ofFn v) 1 = k 1
        omega
  rw [himg]
  exact Finset.sum_image (f := fun u : List (Fin 2) => (f u : ℤ_[p]))
    (fun v _ v' _ h => List.ofFn_injective h)

theorem aUm_coeff_ab (f : NoncommPadicPowerSeries p (Fin 2)) (k : Fin 2 →₀ ℕ) : coeff k (commutativeImage f) = commutativeImage f k := rfl

theorem aUm_ab_mul (f g : NoncommPadicPowerSeries p (Fin 2)) : commutativeImage (mul f g) = commutativeImage f * commutativeImage g := by
  ext k
  rw [MvPowerSeries.coeff_mul]
  simp only [aUm_coeff_ab]
  have hL : commutativeImage (mul f g) k = ∑ z ∈ (wordsOfMultidegree k).sigma (fun u => Finset.range (u.length + 1)),
      (f (z.1.take z.2) * g (z.1.drop z.2) : ℤ_[p]) := by
    rw [aUm_ab_eq, Finset.sum_sigma]
    rfl
  have hR : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal k, commutativeImage f x.1 * commutativeImage g x.2 =
      ∑ z ∈ (Finset.HasAntidiagonal.antidiagonal k).sigma (fun x => wordsOfMultidegree x.1 ×ˢ wordsOfMultidegree x.2),
      (f z.2.1 * g z.2.2 : ℤ_[p]) := by
    rw [Finset.sum_sigma]
    apply Finset.sum_congr rfl
    intro x _
    rw [aUm_ab_eq, aUm_ab_eq, Finset.sum_product]
    exact Finset.sum_mul_sum (wordsOfMultidegree x.1) (wordsOfMultidegree x.2) (fun u => (f u : ℤ_[p])) (fun u => (g u : ℤ_[p]))
  rw [hL, hR]
  apply Finset.sum_nbij'
    (fun z => (⟨(wordMultidegree (z.1.take z.2), wordMultidegree (z.1.drop z.2)), (z.1.take z.2, z.1.drop z.2)⟩ :
      (_ : (Fin 2 →₀ ℕ) × (Fin 2 →₀ ℕ)) × (List (Fin 2) × List (Fin 2))))
    (fun z => (⟨z.2.1 ++ z.2.2, z.2.1.length⟩ : (_ : List (Fin 2)) × ℕ))
  · rintro ⟨u, i⟩ hz
    simp only [Finset.mem_coe, Finset.mem_sigma, aUm_mem_W] at hz
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
      aUm_mem_W, and_self, and_true]
    rw [← aUm_wt_append, List.take_append_drop, hz.1]
  · rintro ⟨x, u1, u2⟩ hz
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
      aUm_mem_W] at hz
    simp only [Finset.mem_coe, Finset.mem_sigma, aUm_mem_W, Finset.mem_range, List.length_append]
    refine ⟨?_, by omega⟩
    rw [aUm_wt_append, hz.2.1, hz.2.2, hz.1]
  · rintro ⟨u, i⟩ hz
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hz
    simp only [List.take_append_drop, List.length_take, Sigma.mk.injEq, heq_eq_eq, true_and]
    omega
  · rintro ⟨x, u1, u2⟩ hz
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.HasAntidiagonal.mem_antidiagonal, Finset.mem_product,
      aUm_mem_W] at hz
    simp only [List.take_left', List.drop_left', Sigma.mk.injEq, heq_eq_eq, and_true, hz.2.1, hz.2.2]
  · intro z _
    rfl

theorem aUm_W_zero : wordsOfMultidegree 0 = {[]} := by
  ext u
  rw [aUm_mem_W, Finset.mem_singleton]
  constructor
  · exact aUm_wt_eq_zero
  · rintro rfl; exact aUm_wt_nil

theorem aUm_ab_zero_coeff (f : NoncommPadicPowerSeries p (Fin 2)) : commutativeImage f 0 = f [] := by
  rw [aUm_ab_eq, aUm_W_zero]
  exact Finset.sum_singleton (fun u => (f u : ℤ_[p])) []

theorem aUm_ab_const (f : NoncommPadicPowerSeries p (Fin 2)) : constantCoeff (commutativeImage f) = f [] := by
  rw [← coeff_zero_eq_constantCoeff_apply, aUm_coeff_ab, aUm_ab_zero_coeff]

theorem aUm_ab_add (f g : NoncommPadicPowerSeries p (Fin 2)) : commutativeImage (add f g) = commutativeImage f + commutativeImage g := by
  ext k
  simp only [map_add, aUm_coeff_ab, aUm_ab_eq]
  exact Finset.sum_add_distrib

theorem aUm_ab_smul (a : ℤ_[p]) (f : NoncommPadicPowerSeries p (Fin 2)) : commutativeImage (smul a f) = C a * commutativeImage f := by
  ext k
  rw [coeff_C_mul, aUm_coeff_ab, aUm_coeff_ab, aUm_ab_eq, aUm_ab_eq]
  exact (Finset.mul_sum (wordsOfMultidegree k) (fun u => (f u : ℤ_[p])) a).symm

theorem aUm_ab_one : commutativeImage (one : NoncommPadicPowerSeries p (Fin 2)) = 1 := by
  ext k
  rw [aUm_coeff_ab, aUm_ab_eq, coeff_one]
  have : ∀ u ∈ wordsOfMultidegree k, (one : NoncommPadicPowerSeries p (Fin 2)) u = if u = [] then 1 else 0 := fun u _ => rfl
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (wordsOfMultidegree k) [] (fun _ => (1 : ℤ_[p]))]
  by_cases h : k = 0
  · simp [h, aUm_mem_W, aUm_wt_nil]
  · simp [h, Ne.symm h, aUm_mem_W, aUm_wt_nil]

theorem aUm_ab_var (i : Fin 2) : commutativeImage (var i : NoncommPadicPowerSeries p (Fin 2)) = X i := by
  ext k
  rw [aUm_coeff_ab, aUm_ab_eq, coeff_X]
  have : ∀ u ∈ wordsOfMultidegree k, (var i : NoncommPadicPowerSeries p (Fin 2)) u = if u = [i] then 1 else 0 := fun u _ => rfl
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq' (wordsOfMultidegree k) [i] (fun _ => (1 : ℤ_[p]))]
  have hw : wordMultidegree [i] = Finsupp.single i 1 := by
    ext j
    rw [aUm_wt_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; simp
    · simp [h, Ne.symm h]
  by_cases h : k = Finsupp.single i 1
  · simp [h, aUm_mem_W, hw]
  · simp [h, Ne.symm h, aUm_mem_W, hw]

theorem aUm_ab_gen (i : Fin 2) : commutativeImage (gen i : NoncommPadicPowerSeries p (Fin 2)) = 1 + X i := by
  rw [gen, aUm_ab_add, aUm_ab_one, aUm_ab_var]

theorem aUm_ab_aug (f : NoncommPadicPowerSeries p (Fin 2)) : commutativeImage (aug f) = commutativeImage f - C (f []) := by
  rw [aug_eq_add_smul_one, aUm_ab_add, aUm_ab_smul, aUm_ab_one, mul_one, map_neg, sub_eq_add_neg]

theorem aUm_ab_npow (f : NoncommPadicPowerSeries p (Fin 2)) (n : ℕ) : commutativeImage (npow f n) = commutativeImage f ^ n := by
  induction n with
  | zero => exact aUm_ab_one
  | succ n ih => rw [npow, aUm_ab_mul, ih, pow_succ]

theorem aUm_ab_trunc (F : ℕ → NoncommPadicPowerSeries p (Fin 2)) :
    commutativeImage (fun w => ∑ n ∈ Finset.range (w.length + 1), F n w) =
      fun k => ∑ n ∈ Finset.range (k 0 + k 1 + 1), commutativeImage (F n) k := by
  funext k
  refine (aUm_ab_eq _ k).trans ?_
  have h2 : ∀ n, commutativeImage (F n) k = ∑ u ∈ wordsOfMultidegree k, (F n u : ℤ_[p]) := fun n => aUm_ab_eq _ _
  simp only [h2]
  refine (Finset.sum_congr rfl (fun u hu => ?_)).trans Finset.sum_comm
  rw [aUm_mem_W] at hu
  rw [← hu, aUm_wt_len]

def binomialSeriesSubOne₂ (c : ℤ_[p]) (i : Fin 2) : MvPowerSeries (Fin 2) ℤ_[p] :=
  fun k => if k = Finsupp.single i (k i) ∧ 1 ≤ k i then Ring.choose c (k i) else 0

theorem aUm_ab_padicIntPow_gen (c : ℤ_[p]) (i : Fin 2) :
    commutativeImage (padicIntPow (gen i : NoncommPadicPowerSeries p (Fin 2)) c) = 1 + binomialSeriesSubOne₂ c i := by
  have hz : padicIntPow (gen i : NoncommPadicPowerSeries p (Fin 2)) c = fun w => ∑ n ∈ Finset.range (w.length + 1),
      smul (Ring.choose c n) (npow (aug (gen i)) n) w := rfl
  have ha : commutativeImage (aug (gen i : NoncommPadicPowerSeries p (Fin 2))) = X i := by
    rw [aUm_ab_aug, aUm_ab_gen, ncSeries_gen_apply_nil_aux, map_one, add_sub_cancel_left]
  rw [hz, aUm_ab_trunc]
  ext k
  rw [map_add, coeff_one]
  show ∑ n ∈ Finset.range (k 0 + k 1 + 1), commutativeImage (smul (Ring.choose c n) (npow (aug (gen i)) n)) k = _
  simp only [← aUm_coeff_ab, aUm_ab_smul, aUm_ab_npow, ha, coeff_C_mul, coeff_X_pow]
  show _ = _ + (if k = Finsupp.single i (k i) ∧ 1 ≤ k i then Ring.choose c (k i) else 0)
  by_cases hk : k = Finsupp.single i (k i)
  · have hle : k i ∈ Finset.range (k 0 + k 1 + 1) := by
      rw [Finset.mem_range]; fin_cases i <;> simp <;> omega
    have : ∀ n ∈ Finset.range (k 0 + k 1 + 1),
        Ring.choose c n * (if k = Finsupp.single i n then (1 : ℤ_[p]) else 0) =
        if k i = n then Ring.choose c n else 0 := by
      intro n _
      by_cases hn : k i = n
      · rw [if_pos hn, ← hn, if_pos hk, mul_one]
      · rw [if_neg hn, if_neg, mul_zero]
        intro h; apply hn; rw [h, Finsupp.single_eq_same]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq _ _ _, if_pos hle]
    by_cases h0 : k i = 0
    · have : k = 0 := by rw [hk, h0, Finsupp.single_zero]
      rw [if_pos this, if_neg (by omega), h0, Ring.choose_zero_right, add_zero]
    · have : k ≠ 0 := by intro h; apply h0; rw [h, Finsupp.zero_apply]
      rw [if_neg this, if_pos ⟨hk, by omega⟩, zero_add]
  · have : ∀ n ∈ Finset.range (k 0 + k 1 + 1),
        Ring.choose c n * (if k = Finsupp.single i n then (1 : ℤ_[p]) else 0) = 0 := by
      intro n _
      rw [if_neg, mul_zero]
      intro h; apply hk; rw [h, Finsupp.single_eq_same]
    have hk0 : k ≠ 0 := by intro h; apply hk; rw [h]; simp
    rw [Finset.sum_eq_zero this, if_neg hk0, if_neg (fun h => hk h.1), add_zero]

theorem aUm_ab_inv_mul {b : NoncommPadicPowerSeries p (Fin 2)} (hb : b [] = 1) : commutativeImage (inv b) * commutativeImage b = 1 := by
  rw [← aUm_ab_mul, tr_inv_mul hb, aUm_ab_one]

theorem aUm_ab_conj {b : NoncommPadicPowerSeries p (Fin 2)} (hb : b [] = 1) (g : NoncommPadicPowerSeries p (Fin 2)) :
    commutativeImage (conj b g) = commutativeImage g := by
  rw [conj, aUm_ab_mul, aUm_ab_mul, mul_comm (commutativeImage g), ← mul_assoc, aUm_ab_inv_mul hb, one_mul]


def removeLastLetter (i : Fin 2) (f : NoncommPadicPowerSeries p (Fin 2)) : NoncommPadicPowerSeries p (Fin 2) := fun w => f (w ++ [i])

theorem aUm_D_mul (i : Fin 2) (g h : NoncommPadicPowerSeries p (Fin 2)) :
    removeLastLetter i (mul g h) = add (mul g (removeLastLetter i h)) (smul (h []) (removeLastLetter i g)) := by
  funext w
  show (∑ j ∈ Finset.range ((w ++ [i]).length + 1), g ((w ++ [i]).take j) * h ((w ++ [i]).drop j) : ℤ_[p]) =
    (∑ j ∈ Finset.range (w.length + 1), g (w.take j) * h (w.drop j ++ [i])) + h [] * g (w ++ [i])
  rw [List.length_append, List.length_singleton, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro j hj
    rw [Finset.mem_range] at hj
    rw [List.take_append_of_le_length (by omega), List.drop_append_of_le_length (by omega)]
  · rw [List.take_of_length_le (by simp), List.drop_of_length_le (by simp), mul_comm]

theorem aUm_ab_zero : commutativeImage (tZero : NoncommPadicPowerSeries p (Fin 2)) = 0 := by
  ext k
  rw [aUm_coeff_ab, aUm_ab_eq, map_zero]
  exact Finset.sum_const_zero

variable {D : G5Data (MvPowerSeries (Fin 2) ℤ_[p])}

theorem magnus_exists_isMetabelianImage {g : NoncommPadicPowerSeries p (Fin 2)} (hg : g [] = 1) : ∃ m : D.Pr, isMagnusMetabelianImage D g m := by
  have hu : IsUnit (commutativeImage g) := by
    rw [MvPowerSeries.isUnit_iff_constantCoeff, aUm_ab_const, hg]
    exact isUnit_one
  exact ⟨(hu.unit, fun i => commutativeImage (removeLastLetter i g)), hu.unit_spec, fun i => rfl⟩

theorem isMetabelianImage_unique_via_magnus {g : NoncommPadicPowerSeries p (Fin 2)} {m m' : D.Pr} (hm : isMagnusMetabelianImage D g m) (hm' : isMagnusMetabelianImage D g m') :
    m = m' := by
  refine Prod.ext (Units.ext ?_) (funext fun i => ?_)
  · rw [hm.1, hm'.1]
  · rw [hm.2 i, hm'.2 i]

theorem isMetabelianImage_mul_via_magnus {g h : NoncommPadicPowerSeries p (Fin 2)} (hh : h [] = 1) {m n : D.Pr} (hm : isMagnusMetabelianImage D g m)
    (hn : isMagnusMetabelianImage D h n) : isMagnusMetabelianImage D (mul g h) (D.mul m n) := by
  refine ⟨?_, fun i => ?_⟩
  · show (((m.1 * n.1 : _ˣ)) : MvPowerSeries (Fin 2) ℤ_[p]) = _
    rw [Units.val_mul, hm.1, hn.1, aUm_ab_mul]
  · show m.2 i + (m.1 : MvPowerSeries (Fin 2) ℤ_[p]) * n.2 i = commutativeImage (removeLastLetter i (mul g h))
    rw [aUm_D_mul, aUm_ab_add, aUm_ab_smul, aUm_ab_mul, hh, map_one, one_mul, hm.1, hm.2 i, hn.2 i,
      add_comm]
    rfl

theorem isMetabelianImage_one_via_magnus : isMagnusMetabelianImage D (one : NoncommPadicPowerSeries p (Fin 2)) D.one := by
  refine ⟨by rw [aUm_ab_one]; rfl, fun i => ?_⟩
  have : (fun w => (one : NoncommPadicPowerSeries p (Fin 2)) (w ++ [i])) = tZero := by
    funext w
    show (if w ++ [i] = [] then (1 : ℤ_[p]) else 0) = 0
    simp
  rw [this, aUm_ab_zero]
  rfl

theorem isMetabelianImage_inv_via_magnus {b : NoncommPadicPowerSeries p (Fin 2)} (hb : b [] = 1) {m : D.Pr} (hm : isMagnusMetabelianImage D b m) :
    isMagnusMetabelianImage D (inv b) (D.inv m) := by
  obtain ⟨m', hm'⟩ := magnus_exists_isMetabelianImage (D := D) (tr_inv_const hb)
  have h1 := isMetabelianImage_mul_via_magnus hb hm' hm
  rw [tr_inv_mul hb] at h1
  have h2 := isMetabelianImage_unique_via_magnus h1 isMetabelianImage_one_via_magnus
  have hu : m'.1 = m.1⁻¹ := eq_inv_of_mul_eq_one_left (congrArg Prod.fst h2)
  have hv : m'.2 = -(((m.1⁻¹ : _ˣ) : MvPowerSeries (Fin 2) ℤ_[p]) • m.2) := by
    have := congrArg Prod.snd h2
    simp only [G5Data.mul, G5Data.one] at this
    rw [← hu]
    exact eq_neg_of_add_eq_zero_left this
  have : m' = D.inv m := Prod.ext hu hv
  rw [← this]
  exact hm'

theorem aUm_D_gen_same (i : Fin 2) :
    (fun w => (gen i : NoncommPadicPowerSeries p (Fin 2)) (w ++ [i])) = one := by
  funext w
  show (if w ++ [i] = [] then (1 : ℤ_[p]) else 0) + (if w ++ [i] = [i] then 1 else 0) =
    if w = [] then (1 : ℤ_[p]) else 0
  rw [if_neg (by simp), zero_add]
  by_cases hw : w = []
  · subst hw; simp
  · rw [if_neg hw, if_neg]
    intro h'
    apply hw
    have := congrArg List.length h'
    simpa using this

theorem aUm_D_gen_ne {j i : Fin 2} (h : j ≠ i) :
    (fun w => (gen i : NoncommPadicPowerSeries p (Fin 2)) (w ++ [j])) = tZero := by
  funext w
  show (if w ++ [j] = [] then (1 : ℤ_[p]) else 0) + (if w ++ [j] = [i] then 1 else 0) = 0
  rw [if_neg (by simp), zero_add, if_neg]
  intro h'
  have hl := congrArg List.length h'
  simp at hl
  subst hl
  apply h
  simpa using h'

theorem isMetabelianImage_gen_via_magnus (h0 : (D.T0 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 0)
    (h1 : (D.T1 : MvPowerSeries (Fin 2) ℤ_[p]) = 1 + MvPowerSeries.X 1) :
    isMagnusMetabelianImage D (gen (0 : Fin 2)) D.x ∧ isMagnusMetabelianImage D (gen (1 : Fin 2)) D.y := by
  refine ⟨⟨by rw [aUm_ab_gen]; exact h0, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩,
    ⟨by rw [aUm_ab_gen]; exact h1, Fin.forall_fin_two.mpr ⟨?_, ?_⟩⟩⟩
  · rw [aUm_D_gen_same, aUm_ab_one]; rfl
  · rw [aUm_D_gen_ne (by decide), aUm_ab_zero]; rfl
  · rw [aUm_D_gen_ne (by decide), aUm_ab_zero]; rfl
  · rw [aUm_D_gen_same, aUm_ab_one]; rfl

end

end TameKummerData
