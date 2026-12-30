import Mathlib
set_option autoImplicit false
open scoped BigOperators
noncomputable section
namespace ArtinGaloisProofs.IntersectionSignPoincareDuality
variable {d : ℕ}

abbrev Vec (d : ℕ) : Type := Fin d → ℝ

def det' (u : Fin d → Vec d) : ℝ := Matrix.det (Matrix.of fun i j => u j i)

def rel (u : Fin (d + 1) → Vec d) (l : Fin (d + 1)) : ℝ := (-1) ^ l.val * det' (u ∘ l.succAbove)

lemma rel_sum (u : Fin (d + 1) → Vec d) : ∑ l, rel u l • u l = 0 := by
  funext i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  let M : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := Matrix.of fun r l => (Fin.cons (u l i) (u l) : Fin (d + 1) → ℝ) r
  have h : M.det = 0 := Matrix.det_zero_of_row_eq (Fin.succ_ne_zero i).symm (by funext l; simp [M])
  rw [Matrix.det_succ_row_zero] at h
  refine (Finset.sum_congr rfl fun l _ => ?_).trans h
  simp only [rel, det', M, Matrix.of_apply, Fin.cons_zero]
  have : (Matrix.of fun r l => (Fin.cons (u l i) (u l) : Fin (d + 1) → ℝ) r).submatrix Fin.succ l.succAbove =
      Matrix.of fun i j => (u ∘ l.succAbove) j i := by
    ext a b; simp
  rw [this]; ring

lemma ker_unique (u : Fin (d + 1) → Vec d) (l : Fin (d + 1)) (hl : rel u l ≠ 0) (v : Fin (d + 1) → ℝ)
    (hv : ∑ i, v i • u i = 0) (h0 : v l = 0) : v = 0 := by
  have hd : det' (u ∘ l.succAbove) ≠ 0 := fun h => hl (by simp [rel, h])
  rw [Fin.sum_univ_succAbove _ l, h0, zero_smul, zero_add] at hv
  have := Matrix.eq_zero_of_mulVec_eq_zero hd (v := v ∘ l.succAbove) (by
    funext i
    have := congrFun hv i
    simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using this)
  funext i
  rcases Fin.eq_self_or_eq_succAbove l i with rfl | ⟨j, rfl⟩
  · exact h0
  · exact congrFun this j

def kv (u : Fin (d + 2) → Vec d) (l : Fin (d + 2)) : Fin (d + 2) → ℝ :=
  Fin.insertNth l 0 fun j => (-1) ^ l.val * rel (u ∘ l.succAbove) j

lemma kv_self_eq_zero (u : Fin (d + 2) → Vec d) (l : Fin (d + 2)) : kv u l l = 0 := Fin.insertNth_apply_same ..

lemma kv_succAbove (u : Fin (d + 2) → Vec d) (l : Fin (d + 2)) (j : Fin (d + 1)) :
    kv u l (l.succAbove j) = (-1) ^ l.val * rel (u ∘ l.succAbove) j := Fin.insertNth_apply_succAbove ..

lemma sum_kernelVector_smul_eq_zero (u : Fin (d + 2) → Vec d) (l : Fin (d + 2)) : ∑ m, kv u l m • u m = 0 := by
  rw [Fin.sum_univ_succAbove _ l, kv_self_eq_zero, zero_smul, zero_add]
  simp only [kv_succAbove, mul_smul, ← Finset.smul_sum]
  have := rel_sum (u ∘ l.succAbove)
  simp only [Function.comp_apply] at this
  rw [this, smul_zero]

lemma kv_antisymm (u : Fin (d + 2) → Vec d) (l m : Fin (d + 2)) : kv u l m = -kv u m l := by
  rcases Fin.eq_self_or_eq_succAbove l m with rfl | ⟨j, rfl⟩
  · simp [kv_self_eq_zero]
  · have hl : (l.succAbove j).succAbove (j.predAbove l) = l := Fin.succAbove_succAbove_predAbove l j
    conv_rhs => arg 1; arg 3; rw [← hl]
    rw [kv_succAbove, kv_succAbove, rel, rel]
    have he : (u ∘ (l.succAbove j).succAbove) ∘ (j.predAbove l).succAbove =
        (u ∘ l.succAbove) ∘ j.succAbove := by
      funext i; simp only [Function.comp_apply, Fin.succAbove_succAbove_succAbove_predAbove]
    rw [he, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, Fin.neg_one_pow_succAbove_add_predAbove, neg_mul, neg_neg]

lemma plucker (u : Fin (d + 2) → Vec d) (l k : Fin (d + 2)) (h : kv u l k ≠ 0) (m j : Fin (d + 2)) :
    kv u l k * kv u m j = kv u l m * kv u k j - kv u l j * kv u k m := by
  set w : Fin (d + 2) → ℝ := fun i =>
    kv u l k * kv u m i - kv u l m * kv u k i + kv u l i * kv u k m with hw
  have hs : ∑ i, w i • u i = 0 := by
    simp only [hw, add_smul, sub_smul, mul_smul, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum,
      sum_kernelVector_smul_eq_zero, smul_zero, sub_self, zero_add]
    simp only [smul_comm _ (kv u k m), ← Finset.smul_sum, sum_kernelVector_smul_eq_zero, smul_zero]
  have h1 : w l = 0 := by simp [hw, kv_self_eq_zero, kv_antisymm u m l, kv_antisymm u k l]; ring
  have h2 : w k = 0 := by simp [hw, kv_self_eq_zero, kv_antisymm u m k]
  obtain ⟨k', rfl⟩ := Fin.exists_succAbove_eq (show k ≠ l by rintro rfl; exact h (kv_self_eq_zero u _))
  rw [Fin.sum_univ_succAbove _ l, h1, zero_smul, zero_add] at hs
  have hk : rel (u ∘ l.succAbove) k' ≠ 0 := fun e => h (by rw [kv_succAbove, e, mul_zero])
  have := ker_unique (u ∘ l.succAbove) k' hk (w ∘ l.succAbove) hs h2
  have hj : w j = 0 := by
    rcases Fin.eq_self_or_eq_succAbove l j with rfl | ⟨i, rfl⟩
    · exact h1
    · exact congrFun this i
  simp only [hw] at hj
  linarith

open Classical in
def ext1 {ι : Type} (Q : ι → ι → ℝ) (l : ι) : ℝ :=
  if ∀ m, m ≠ l → 0 < Q l m then 1 else if ∀ m, m ≠ l → Q l m < 0 then -1 else 0

lemma exists_neg {ι : Type} [Fintype ι] [Nontrivial ι] (Q : ι → ι → ℝ) (ha : ∀ l m, Q l m = -Q m l)
    (hp : ∀ l k, Q l k ≠ 0 → ∀ m j, Q l k * Q m j = Q l m * Q k j - Q l j * Q k m)
    (hw : ∀ m j, m ≠ j → Q m j = 0 → (∀ i, Q m i ≤ 0) → ∀ i, Q m i = 0)
    (l : ι) (hl : ∀ m, m ≠ l → 0 < Q l m) : ∃ m, ∀ j, j ≠ m → Q m j < 0 := by
  classical
  obtain ⟨k, hk⟩ := exists_ne l
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image (Finset.univ.erase l) (fun j => Q k j / Q l j)
    ⟨k, by simp [hk]⟩
  have hml : m ≠ l := by simpa using hm
  have hle : ∀ i, Q m i ≤ 0 := by
    intro i
    by_cases hi : i = l
    · subst hi; rw [ha]; exact (neg_nonpos.2 (hl m hml).le)
    have h1 := hmax i (by simp [hi])
    rw [div_le_div_iff₀ (hl i hi) (hl m hml)] at h1
    have h2 := hp l k (hl k hk).ne' m i
    have h3 := hl k hk
    nlinarith
  refine ⟨m, fun j hj => (hle j).lt_of_ne fun h0 => ?_⟩
  have := hw m j hj.symm h0 hle l
  rw [ha] at this
  linarith [hl m hml]

lemma ext_sum {ι : Type} [Fintype ι] [Nontrivial ι] (Q : ι → ι → ℝ) (ha : ∀ l m, Q l m = -Q m l)
    (hp : ∀ l k, Q l k ≠ 0 → ∀ m j, Q l k * Q m j = Q l m * Q k j - Q l j * Q k m)
    (hw : ∀ m j, m ≠ j → Q m j = 0 → (∀ i, Q m i ≤ 0) → ∀ i, Q m i = 0)
    (hw' : ∀ m j, m ≠ j → Q m j = 0 → (∀ i, 0 ≤ Q m i) → ∀ i, Q m i = 0) : ∑ l, ext1 Q l = 0 := by
  classical
  by_cases hex : ∃ l, ∀ m, m ≠ l → 0 < Q l m
  · obtain ⟨l, hl⟩ := hex
    obtain ⟨m, hm⟩ := exists_neg Q ha hp hw l hl
    have hml : m ≠ l := by
      rintro rfl
      obtain ⟨k, hk⟩ := exists_ne m
      exact lt_asymm (hl k hk) (hm k hk)
    rw [← Finset.sum_subset (Finset.subset_univ {l, m}), Finset.sum_pair hml.symm]
    · simp only [ext1, if_pos hl]
      rw [if_neg fun h => lt_asymm (h l hml.symm) (hm l hml.symm), if_pos hm]
      ring
    · intro i _ hi
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp only [ext1]
      rw [if_neg, if_neg]
      · intro h
        have := h m (Ne.symm hi.2); have := hm i hi.2; rw [ha] at this; linarith
      · intro h
        have := h l (Ne.symm hi.1); have := hl i hi.1; rw [ha] at this; linarith
  · refine Finset.sum_eq_zero fun i _ => ?_
    simp only [ext1]
    rw [if_neg fun h => hex ⟨i, h⟩, if_neg]
    intro hi
    obtain ⟨m, hm⟩ := exists_neg (fun a b => -Q a b) (fun a b => by simp [← ha b a])
      (fun l k h a b => by have := hp l k (by simpa using h) a b; linarith)
      (fun a b hab h0 h i => by simp [hw' a b hab (by simpa using h0) (fun i => by simpa using h i) i])
      i (fun m hm => neg_pos.2 (hi m hm))
    exact hex ⟨m, fun j hj => neg_lt_zero.1 (hm j hj)⟩

open Classical in
def signedIntersection (s : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Vec d) : ℝ :=
  if ∀ l, 0 < s l * rel u l then 1 else if ∀ l, s l * rel u l < 0 then -1 else 0

def Gen (s : Fin (d + 2) → ℝ) (u : Fin (d + 2) → Vec d) : Prop :=
  ∀ v : Fin (d + 2) → ℝ, ∀ a b, a ≠ b → v a = 0 → v b = 0 → ∑ i, v i • u i = 0 → (∀ i, 0 ≤ s i * v i) → v = 0

theorem signedIntersection_bdry (s : Fin (d + 2) → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) (u : Fin (d + 2) → Vec d) (hg : Gen s u) :
    ∑ l : Fin (d + 2), (-1) ^ l.val * s l * signedIntersection (s ∘ l.succAbove) (u ∘ l.succAbove) = 0 := by
  set Q : Fin (d + 2) → Fin (d + 2) → ℝ := fun l m => s l * s m * kv u l m with hQ
  have hs2 : ∀ i, s i * s i = 1 := fun i => by rcases hs i with h | h <;> simp [h]
  have hz : ∀ m i, Q m i = 0 → kv u m i = 0 := fun m i h => by
    have : s m * s i * Q m i = (s m * s m) * (s i * s i) * kv u m i := by simp [hQ]; ring
    simpa [h, hs2] using this.symm
  have key : ∀ m j, m ≠ j → Q m j = 0 → ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → (∀ i, 0 ≤ ε * Q m i) → ∀ i, Q m i = 0 := by
    intro m j hmj h0 ε hε h i
    have hv := hg (fun i => (ε * s m) * kv u m i) m j hmj (by simp [kv_self_eq_zero]) (by simp [hz m j h0])
      (by simp only [mul_smul, ← Finset.smul_sum, sum_kernelVector_smul_eq_zero, smul_zero])
      (fun i => by have := h i; simp only [hQ] at this; linarith)
    have := congrFun hv i
    simp only [Pi.zero_apply, mul_eq_zero] at this
    rcases this with (h1 | h1) | h1
    · rcases hε with e | e <;> simp [e] at h1
    · simp [hQ, h1]
    · simp [hQ, h1]
  have := ext_sum Q (fun l m => by simp only [hQ, kv_antisymm u l m]; ring)
    (fun l k h m j => by
      have h' : kv u l k ≠ 0 := fun e => h (by simp [hQ, e])
      have := plucker u l k h' m j
      simp only [hQ]; linear_combination (s l * s k * s m * s j) * this)
    (fun m j h h0 hle => key m j h h0 (-1) (Or.inr rfl) fun i => by linarith [hle i])
    (fun m j h h0 hle => key m j h h0 1 (Or.inl rfl) fun i => by linarith [hle i])
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) this
  have hc : ∀ j, s (l.succAbove j) * rel (u ∘ l.succAbove) j = ((-1) ^ l.val * s l) * Q l (l.succAbove j) := by
    intro j
    simp only [hQ, kv_succAbove]
    have h3 : (-1 : ℝ) ^ l.val * (-1) ^ l.val = 1 := by rw [← pow_add, Even.neg_one_pow ⟨_, rfl⟩]
    linear_combination (-(s (l.succAbove j) * rel (u ∘ l.succAbove) j) * ((-1 : ℝ) ^ l.val * (-1) ^ l.val)) * hs2 l -
      (s (l.succAbove j) * rel (u ∘ l.succAbove) j) * h3
  have hall : ∀ p : ℝ → Prop, (∀ m, m ≠ l → p (Q l m)) ↔ ∀ j, p (Q l (l.succAbove j)) :=
    fun p => ⟨fun h j => h _ (Fin.succAbove_ne l j), fun h m hm => by
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hm; exact h j⟩
  have hne : ¬ ((∀ j, 0 < Q l (l.succAbove j)) ∧ ∀ j, Q l (l.succAbove j) < 0) :=
    fun h => lt_asymm (h.1 0) (h.2 0)
  simp only [signedIntersection, ext1, Function.comp_apply, hc]
  have a1 : (∀ m, m ≠ l → 0 < Q l m) ↔ ∀ j, 0 < Q l (l.succAbove j) := hall (fun x => 0 < x)
  have a2 : (∀ m, m ≠ l → Q l m < 0) ↔ ∀ j, Q l (l.succAbove j) < 0 := hall (fun x => x < 0)
  simp only [a1, a2]
  rcases neg_one_pow_eq_or (R := ℝ) l.val with e | e <;> rcases hs l with e' | e' <;> simp only [e, e', mul_one, one_mul,
    mul_neg, neg_neg, neg_mul, neg_pos, neg_lt_zero] <;> split_ifs <;>
    first | (exfalso; exact hne ⟨by assumption, by assumption⟩) | norm_num

lemma signedIntersection_ne_zero (s : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Vec d) (h : signedIntersection s u ≠ 0) :
    ∃ t : Fin (d + 1) → ℝ, (∀ l, 0 < s l * t l) ∧ ∑ l, t l • u l = 0 := by
  simp only [signedIntersection] at h
  split_ifs at h with h1 h2
  · exact ⟨rel u, h1, rel_sum u⟩
  · exact ⟨fun l => -rel u l, fun l => by simpa using h2 l, by
      simp [neg_smul, Finset.sum_neg_distrib, rel_sum]⟩
  · exact absurd rfl h

lemma abs_signedIntersection_le (s : Fin (d + 1) → ℝ) (u : Fin (d + 1) → Vec d) : |signedIntersection s u| ≤ 1 := by
  simp only [signedIntersection]; split_ifs <;> simp

lemma det'_map (L : Vec d →ₗ[ℝ] Vec d) (u : Fin d → Vec d) : det' (L ∘ u) = LinearMap.det L * det' u := by
  have : (Matrix.of fun i j => (L ∘ u) j i) = LinearMap.toMatrix' L * Matrix.of fun i j => u j i := by
    ext i j
    have := congrFun (LinearMap.toMatrix'_mulVec L (u j)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this.symm
  rw [det', this, Matrix.det_mul, LinearMap.det_toMatrix']; rfl

lemma signedIntersection_map (L : Vec d →ₗ[ℝ] Vec d) (hL : 0 < LinearMap.det L) (s : Fin (d + 1) → ℝ)
    (u : Fin (d + 1) → Vec d) : signedIntersection s (L ∘ u) = signedIntersection s u := by
  have h : ∀ l, s l * rel (L ∘ u) l = LinearMap.det L * (s l * rel u l) := by
    intro l
    simp only [rel, Function.comp_assoc, det'_map]
    ring
  simp only [signedIntersection, h, mul_pos_iff_of_pos_left hL, mul_neg_iff, hL, true_and, not_lt.2 hL.le, false_and, or_false]

lemma measurable_signedIntersection (s : Fin (d + 1) → ℝ) : Measurable (signedIntersection (d := d) s) := by
  have hc : ∀ l, Measurable fun u : Fin (d + 1) → Vec d => s l * rel u l := fun l =>
    (Continuous.measurable (by unfold rel det'; fun_prop))
  unfold signedIntersection
  refine Measurable.ite ?_ measurable_const (Measurable.ite ?_ measurable_const measurable_const)
  · simp only [Set.ofPred_forall]; exact MeasurableSet.iInter fun l => measurableSet_lt measurable_const (hc l)
  · simp only [Set.ofPred_forall]; exact MeasurableSet.iInter fun l => measurableSet_lt (hc l) measurable_const

end ArtinGaloisProofs.IntersectionSignPoincareDuality
