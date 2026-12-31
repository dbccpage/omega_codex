import Gln.ArtinConjecture.AllFieldsProofs.NumberFields.SignedFundamentalDomain.LocalConstancy
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open scoped Classical Topology
open Matrix Filter Finset
namespace ArtinAllFieldsLemmas.SignedFundamentalDomain

variable {n : ℕ}

theorem endpoint_count {m : ℕ} (t κ : Fin m → ℝ)
    (gen : ∀ i k, κ i ≠ 0 → k ≠ i → t k - t i / κ i * κ k ≠ 0) :
    ∑ i, (if 0 < κ i ∧ ∀ k, k ≠ i → 0 < t k - t i / κ i * κ k then (1 : ℤ) else 0)
      = if (∃ l : ℝ, ∀ k, 0 < t k + l * κ k) ∧ ∃ i, 0 < κ i then 1 else 0 := by
  let Q : Fin m → Prop := fun i => 0 < κ i ∧ ∀ k, k ≠ i → 0 < t k - t i / κ i * κ k
  have huniq : ∀ i j, Q i → Q j → i = j := by
    rintro i j ⟨hi, hi'⟩ ⟨hj, hj'⟩
    by_contra hne
    have a := hi' j (Ne.symm hne)
    have b := hj' i hne
    rw [sub_pos, ← lt_div_iff₀ hj] at a
    rw [sub_pos, ← lt_div_iff₀ hi] at b
    linarith
  by_cases h : ∃ i, Q i
  · obtain ⟨i, hi⟩ := h
    rw [Finset.sum_eq_single i (fun j _ hj => if_neg fun hQ => hj (huniq j i hQ hi)) (by simp),
      if_pos hi, if_pos]
    refine ⟨?_, i, hi.1⟩
    have ev : ∀ᶠ l in 𝓝[>] (-(t i / κ i)), ∀ k, 0 < t k + l * κ k := by
      refine eventually_all.2 fun k => ?_
      by_cases hk : k = i
      · subst hk
        filter_upwards [eventually_mem_nhdsWithin] with l hl
        have hl' : -(t k / κ k) < l := hl
        rw [← neg_div, div_lt_iff₀ hi.1] at hl'
        linarith
      · refine ((by fun_prop : Continuous fun l : ℝ => t k + l * κ k).continuousAt.eventually
          (eventually_gt_nhds ?_)).filter_mono nhdsWithin_le_nhds
        have := hi.2 k hk
        linarith
    exact ev.exists
  · push Not at h
    rw [Finset.sum_eq_zero (fun j _ => if_neg (h j)), if_neg]
    rintro ⟨⟨l, hl⟩, i₀, hi₀⟩
    obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (univ.filter fun i => 0 < κ i) (fun i => -(t i / κ i))
      ⟨i₀, by simp [hi₀]⟩
    rw [mem_filter] at hi
    refine h i ⟨hi.2, fun k hk => ?_⟩
    refine lt_of_le_of_ne ?_ (gen i k hi.2.ne' hk).symm
    by_cases hκ : 0 < κ k
    · have := hmax k (by simp [hκ])
      rw [sub_nonneg, ← le_div_iff₀ hκ]
      linarith
    · have h1 : -(t i / κ i) < l := by
        rw [← neg_div, div_lt_iff₀ hi.2]
        linarith [hl i]
      nlinarith [hl k]

theorem endpoint_sum {m : ℕ} (t κ : Fin m → ℝ)
    (gen : ∀ i k, κ i ≠ 0 → k ≠ i → t k - t i / κ i * κ k ≠ 0) :
    ∑ i, (SignType.sign (κ i) : ℤ) * (if ∀ k, k ≠ i → 0 < t k - t i / κ i * κ k then 1 else 0)
      = (if (∃ l : ℝ, ∀ k, 0 < t k + l * κ k) ∧ ∃ i, 0 < κ i then 1 else 0)
        - (if (∃ l : ℝ, ∀ k, 0 < t k + l * κ k) ∧ ∃ i, κ i < 0 then 1 else 0) := by
  rw [← endpoint_count t κ gen]
  have hn := endpoint_count t (fun i => -κ i) (fun i k hi hk => by
    simpa [div_neg, neg_mul_neg] using gen i k (by simpa using hi) hk)
  have hF : (∃ l : ℝ, ∀ k, 0 < t k + l * -κ k) ↔ ∃ l : ℝ, ∀ k, 0 < t k + l * κ k := by
    constructor <;> rintro ⟨l, hl⟩ <;> exact ⟨-l, fun k => by simpa using hl k⟩
  simp only [Left.neg_pos_iff, div_neg, neg_mul_neg, hF] at hn
  rw [← hn, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases lt_trichotomy (κ i) 0 with h | h | h
  · simp [sign_neg h, h, not_lt.2 h.le]; split_ifs <;> simp
  · simp [h]
  · simp [sign_pos h, h, not_lt.2 h.le]

def kap (w : Fin (n + 2) → Vx n) (i : Fin (n + 2)) : ℝ :=
  (-1) ^ (i : ℕ) * (Matrix.of fun k => w (i.succAbove k)).det

theorem sum_kap (w : Fin (n + 2) → Vx n) : ∑ i, kap w i • w i = 0 := by
  funext j
  let M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℝ := .of fun i => Fin.cons (w i j) (w i)
  have h0 : M.det = 0 := Matrix.det_zero_of_column_eq (Fin.succ_ne_zero j).symm (fun i => by simp [M])
  rw [Matrix.det_succ_column_zero] at h0
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  rw [← h0]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [kap, M, Matrix.of_apply, Fin.cons_zero]
  rw [show (Matrix.of fun i => Fin.cons (w i j) (w i)).submatrix i.succAbove Fin.succ
    = Matrix.of fun k => w (i.succAbove k) by ext; simp]
  ring

def fc (q : Vx n) (v : Mx n) (i : Fin (n + 1)) : Mx n :=
  .of (Fin.cons (α := fun _ => Vx n) q fun k => v (i.succAbove k))

theorem cocycle {x x' : Vx n} {v : Mx n} (hv : ∀ i, 0 < ∑ j, v i j)
    (g : G1 x v) (g' : G1 x' v) (gf : ∀ i, G1 x (fc (-x') v i)) :
    cc x v - ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * cc x (fc (-x') v i) = cc x' v := by
  let w : Fin (n + 2) → Vx n := Fin.cons (α := fun _ => Vx n) (-x') fun k => v k
  let W : Fin (n + 2) → Mx n := fun i => .of fun k => w (i.succAbove k)
  have W0 : W 0 = v := by ext; simp [W, w]
  have Ws : ∀ i : Fin (n + 1), W i.succ = fc (-x') v i := fun i => by
    ext k j; cases k using Fin.cases <;> simp [W, w, fc, Fin.succ_succAbove_succ]
  have lhs : cc x v - ∑ i : Fin (n + 1), (-1) ^ (i : ℕ) * cc x (fc (-x') v i)
      = ∑ i : Fin (n + 2), (-1) ^ (i : ℕ) * cc x (W i) := by
    rw [Fin.sum_univ_succ (n := n + 1)]; simp [W0, Ws, pow_succ, Finset.sum_neg_distrib, sub_eq_add_neg]
  have gW : ∀ i, G1 x (W i) := by
    intro i; cases i using Fin.cases with
    | zero => rw [W0]; exact g
    | succ i => rw [Ws]; exact gf i
  set κ := kap w with hκdef
  have hk : ∀ i, κ i = (-1) ^ (i : ℕ) * (W i).det := fun i => rfl
  have hk0 : κ 0 = v.det := by rw [hk, W0]; simp
  have hdet : ∀ i, κ i ≠ 0 → (W i).det ≠ 0 := fun i hi h => hi (by simp [hk, h])
  rw [lhs]
  by_cases hall : ∀ i, κ i = 0
  · have hz : ∀ i, (W i).det = 0 := fun i => by have := hall i; rw [hk] at this; simpa using this
    have h0 : v.det = 0 := W0 ▸ hz 0
    rw [Finset.sum_eq_zero fun i _ => by simp [cc, hz i]]
    simp [cc, h0]
  push Not at hall
  obtain ⟨j₀, hj₀⟩ := hall
  let t : Fin (n + 2) → ℝ := Fin.insertNth j₀ 0 (coef x (W j₀))
  have ht : x = ∑ i, t i • w i := by
    rw [Fin.sum_univ_succAbove _ j₀]
    simp only [t, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, zero_smul, zero_add]
    exact sum_coef (x := x) (hdet _ hj₀)
  have hco : ∀ i, κ i ≠ 0 → coef x (W i) = fun k => t (i.succAbove k) - t i / κ i * κ (i.succAbove k) := by
    intro i hi
    refine coef_eq (hdet i hi) ?_
    have e : x = ∑ k, (t k - t i / κ i * κ k) • w k := by
      simp only [sub_smul, mul_smul, Finset.sum_sub_distrib, ← Finset.smul_sum]
      rw [hκdef, sum_kap, smul_zero, sub_zero]; exact ht
    rw [Fin.sum_univ_succAbove _ i, div_mul_cancel₀ _ hi, sub_self, zero_smul, zero_add] at e
    exact e
  have gen : ∀ i k, κ i ≠ 0 → k ≠ i → t k - t i / κ i * κ k ≠ 0 := by
    intro i k hi hki
    obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hki
    have := gW i (hdet i hi) k'
    rwa [hco i hi] at this
  have term : ∀ i : Fin (n + 2), (-1) ^ (i : ℕ) * cc x (W i)
      = (SignType.sign (κ i) : ℤ) * (if ∀ k, k ≠ i → 0 < t k - t i / κ i * κ k then 1 else 0) := by
    intro i
    by_cases hi : κ i = 0
    · have : (W i).det = 0 := by rw [hk] at hi; simpa using hi
      simp [cc, this, hi]
    rw [cc_eq (hdet i hi), hco i hi, ← mul_assoc]
    congr 1
    · rw [hk, sign_mul, SignType.coe_mul]
      congr 1
      rcases neg_one_pow_eq_or ℤ (i : ℕ) with h | h <;> rcases Nat.even_or_odd (i : ℕ) with e | e <;>
        simp [e.neg_one_pow] at h ⊢
    · refine if_congr ⟨fun h k hk => ?_, fun h k => h _ (Fin.succAbove_ne i k)⟩ rfl rfl
      obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq hk
      exact h k'
  rw [Finset.sum_congr rfl fun i _ => term i, endpoint_sum t κ gen]
  have hrel : κ 0 • x' = ∑ i : Fin (n + 1), κ i.succ • v i := by
    have := sum_kap w
    rw [Fin.sum_univ_succ] at this
    simp only [w, Fin.cons_zero, Fin.cons_succ, smul_neg] at this
    exact (neg_add_eq_zero.1 this)
  have hl : κ 0 * ∑ j, x' j = ∑ i : Fin (n + 1), κ i.succ * ∑ j, v i j := by
    have := congrArg (fun z : Vx n => ∑ j, z j) hrel
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at this
    rw [Finset.sum_comm] at this
    simpa [Finset.mul_sum] using this
  by_cases h0 : κ 0 = 0
  · have key : (∃ i, 0 < κ i) ↔ ∃ i, κ i < 0 := by
      rw [h0, zero_mul] at hl
      constructor <;> rintro ⟨i, hi⟩ <;> cases i using Fin.cases with
      | zero => simp [h0] at hi
      | succ i =>
        by_contra hc
        push Not at hc
        first
          | exact hl.symm.not_gt (Finset.sum_pos' (fun k _ => mul_nonneg (hc _) (hv k).le) ⟨i, mem_univ _, mul_pos hi (hv i)⟩)
          | exact hl.symm.not_lt (Finset.sum_neg' (fun k _ => mul_nonpos_of_nonpos_of_nonneg (hc _) (hv k).le) ⟨i, mem_univ _, mul_neg_of_neg_of_pos hi (hv i)⟩)
    simp [key, cc, ← hk0, h0]
  have hd : v.det ≠ 0 := hk0 ▸ h0
  have hb : coef x' v = fun i => κ i.succ / κ 0 := by
    refine coef_eq hd ?_
    rw [← inv_smul_smul₀ h0 x', hrel, Finset.smul_sum]
    simp [smul_smul, div_eq_inv_mul]
  have hne : ∀ i : Fin (n + 1), κ i.succ ≠ 0 := fun i h => g' hd i (by simp [hb, h])
  rw [cc_eq hd, hb, ← hk0]
  rcases lt_or_gt_of_ne h0 with h | h
  · by_cases hp : ∃ i, 0 < κ i
    · obtain ⟨i, hi⟩ := hp
      cases i using Fin.cases with
      | zero => linarith
      | succ i =>
        have a : ∃ i, κ i < 0 := ⟨0, h⟩
        have b : ∃ i, 0 < κ i := ⟨_, hi⟩
        have c : ¬ ∀ k : Fin (n + 1), 0 < κ k.succ / κ 0 := fun hc =>
          absurd (hc i) (not_lt.2 (div_nonpos_of_nonneg_of_nonpos hi.le h.le))
        simp [a, b, c]
    · have hall : ∀ i, κ i < 0 := by
        intro i; cases i using Fin.cases with
        | zero => exact h
        | succ i => exact lt_of_le_of_ne (not_lt.1 fun hh => hp ⟨_, hh⟩) (hne i)
      have F : ∃ l : ℝ, ∀ k, 0 < t k + l * κ k := by
        refine (eventually_all.2 fun k => ?_ : ∀ᶠ l : ℝ in atBot, ∀ k, 0 < t k + l * κ k).exists
        exact (tendsto_atTop_add_const_left _ _ (tendsto_id.atBot_mul_const_of_neg (hall k))).eventually_gt_atTop 0
      have c : ∀ k : Fin (n + 1), 0 < κ k.succ / κ 0 := fun k => div_pos_of_neg_of_neg (hall _) h
      simp [hp, F, c, sign_neg h]
      exact ⟨0, h⟩
  · by_cases hp : ∃ i, κ i < 0
    · obtain ⟨i, hi⟩ := hp
      cases i using Fin.cases with
      | zero => linarith
      | succ i =>
        have a : ∃ i, 0 < κ i := ⟨0, h⟩
        have b : ∃ i, κ i < 0 := ⟨_, hi⟩
        have c : ¬ ∀ k : Fin (n + 1), 0 < κ k.succ / κ 0 := fun hc =>
          absurd (hc i) (not_lt.2 (div_nonpos_of_nonpos_of_nonneg hi.le h.le))
        simp [a, b, c]
    · have hall : ∀ i, 0 < κ i := by
        intro i; cases i using Fin.cases with
        | zero => exact h
        | succ i => exact lt_of_le_of_ne (not_lt.1 fun hh => hp ⟨_, hh⟩) (hne i).symm
      have F : ∃ l : ℝ, ∀ k, 0 < t k + l * κ k := by
        refine (eventually_all.2 fun k => ?_ : ∀ᶠ l : ℝ in atTop, ∀ k, 0 < t k + l * κ k).exists
        exact (tendsto_atTop_add_const_left _ _ (tendsto_id.atTop_mul_const (hall k))).eventually_gt_atTop 0
      have c : ∀ k : Fin (n + 1), 0 < κ k.succ / κ 0 := fun k => div_pos (hall _) h
      simp [hp, F, c, sign_pos h]
      exact ⟨0, h⟩

end ArtinAllFieldsLemmas.SignedFundamentalDomain
