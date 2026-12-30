import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.AlmostInvariantElements.UltrametricPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DifferentialModules.GaussPoints
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.WeierstrassPreparation

set_option autoImplicit false

namespace AbsoluteGrothendieck.DifferentialModuleFamily
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.PadicPeriodAnalysis.R MvPowerSeries
noncomputable section

section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

def inv_c (t : T1 K) (n : ℕ) : K := coeff (Finsupp.single 0 n) (t : MvPowerSeries (Fin 1) K)

def inv_wd (t : T1 K) (s : ℕ) : Prop := hasWeierstrassDegree (t : MvPowerSeries (Fin 1) K) s

def inv_ev (Z : T1 K) (g : Polynomial K) : T1 K := g.eval₂ (cT K) Z

theorem inv_mem (t : T1 K) : (t : MvPowerSeries (Fin 1) K) ∈ polyradiusTateAlgebra K 1 (fun _ => (1 : ℝ)) := t.2

theorem inv_c_le (t : T1 K) (n : ℕ) : ‖inv_c t n‖ ≤ nT t := norm_coeff_le_polyradiusGaussNorm_one (inv_mem t) _

theorem tateNorm_nonneg (t : T1 K) : 0 ≤ nT t := polyradiusGaussNorm_nonneg _ _

theorem tateNorm_le_of_coeff_le {t : T1 K} {B : ℝ} (hB : 0 ≤ B) (h : ∀ n, ‖inv_c t n‖ ≤ B) : nT t ≤ B :=
  polyradiusGaussNorm_le_of_forall_le hB fun s => by
    rw [fin_one_prod_one_pow, mul_one, finsupp_fin_one_eq_single₃ s]; exact h _

theorem inv_c_add (a b : T1 K) (n : ℕ) : inv_c (a + b) n = inv_c a n + inv_c b n := by
  simp [inv_c]

theorem inv_c_sub (a b : T1 K) (n : ℕ) : inv_c (a - b) n = inv_c a n - inv_c b n := by
  simp [inv_c]

theorem inv_c_sum {ι : Type} (s : Finset ι) (f : ι → T1 K) (n : ℕ) :
    inv_c (∑ i ∈ s, f i) n = ∑ i ∈ s, inv_c (f i) n := by
  simp [inv_c, map_sum]

theorem tateCoeff_const_mul (c : K) (u : T1 K) (n : ℕ) : inv_c (cT K c * u) n = c * inv_c u n := by
  show coeff (Finsupp.single 0 n) (MvPowerSeries.C c * (u : MvPowerSeries (Fin 1) K)) = _
  rw [MvPowerSeries.coeff_C_mul]; rfl

theorem tateNorm_const (c : K) : nT (cT K c) = ‖c‖ := polyradiusGaussNorm_C _ c

theorem tateGaussNorm_one_eq_one : nT (1 : T1 K) = 1 := by
  have h := tateNorm_const (K := K) 1
  rwa [map_one, norm_one] at h

theorem tateGaussNorm_mul_eq_mul (a b : T1 K) : nT (a * b) = nT a * nT b :=
  polyradiusGaussNorm_mul (fun _ => one_pos) (inv_mem a) (inv_mem b)

theorem tateGaussNorm_add_le_max (a b : T1 K) : nT (a + b) ≤ max (nT a) (nT b) :=
  tateNorm_le_of_coeff_le (le_max_of_le_left (tateNorm_nonneg a)) fun n => by
    rw [inv_c_add]
    exact (inv_add_le _ _).trans (max_le_max (inv_c_le a n) (inv_c_le b n))

theorem tateGaussNorm_sub_le_max (a b : T1 K) : nT (a - b) ≤ max (nT a) (nT b) :=
  tateNorm_le_of_coeff_le (le_max_of_le_left (tateNorm_nonneg a)) fun n => by
    rw [inv_c_sub]
    exact (inv_sub_le _ _).trans (max_le_max (inv_c_le a n) (inv_c_le b n))

theorem tateGaussNorm_neg_eq (a : T1 K) : nT (-a) = nT a := by
  apply le_antisymm
  · exact tateNorm_le_of_coeff_le (tateNorm_nonneg a) fun n => by
      have := inv_c_sub 0 a n
      rw [zero_sub] at this
      rw [this, show inv_c (0 : T1 K) n = 0 by simp [inv_c], zero_sub, norm_neg]
      exact inv_c_le a n
  · exact tateNorm_le_of_coeff_le (tateNorm_nonneg _) fun n => by
      have := inv_c_sub 0 (-a) n
      rw [zero_sub, neg_neg] at this
      rw [this, show inv_c (0 : T1 K) n = 0 by simp [inv_c], zero_sub, norm_neg]
      exact inv_c_le _ n

theorem tateGaussNorm_pow_le_one {Z : T1 K} (hZ : nT Z ≤ 1) (k : ℕ) : nT (Z ^ k) ≤ 1 := by
  induction k with
  | zero => rw [pow_zero, tateGaussNorm_one_eq_one]
  | succ k ih =>
    rw [pow_succ, tateGaussNorm_mul_eq_mul]
    exact mul_le_one₀ ih (tateNorm_nonneg Z) hZ

theorem eq_zero_of_tateGaussNorm_eq_zero {t : T1 K} (h : nT t = 0) : t = 0 := by
  have := (polyradiusGaussNorm_eq_zero_iff (fun _ : Fin 1 => one_pos) (inv_mem t)).1 h
  exact Subtype.ext this

theorem inv_wd_iff (t : T1 K) (s : ℕ) : inv_wd t s ↔
    0 < nT t ∧ ‖inv_c t s‖ = nT t ∧ ∀ n, s < n → ‖inv_c t n‖ < nT t := by
  constructor
  · rintro ⟨h0, h1, h2⟩
    exact ⟨polyradiusGaussNorm_pos (fun _ => one_pos) (inv_mem t) h0, h1, fun n hn => h2 _ (by simpa using hn)⟩
  · rintro ⟨h0, h1, h2⟩
    refine ⟨fun h => ?_, h1, fun t' ht' => ?_⟩
    · have : nT t = 0 := by
        show polyradiusGaussNorm _ _ = 0
        rw [h]; exact polyradiusGaussNorm_one_zero
      linarith
    · rw [finsupp_fin_one_eq_single₃ t']; exact h2 _ ht'

theorem inv_wd_mul {a b : T1 K} {s s' : ℕ} (ha : inv_wd a s) (hb : inv_wd b s') :
    inv_wd (a * b) (s + s') :=
  hasWeierstrassDegree_mul (inv_mem a) (inv_mem b) ha hb

theorem inv_wd_unique {a : T1 K} {s s' : ℕ} (ha : inv_wd a s) (hb : inv_wd a s') : s = s' :=
  hasWeierstrassDegree_unique ha hb

theorem inv_wd_pow {Z : T1 K} {Q : ℕ} (hZ : inv_wd Z Q) (hZ1 : nT Z = 1) (k : ℕ) :
    inv_wd (Z ^ k) (Q * k) ∧ nT (Z ^ k) = 1 := by
  induction k with
  | zero =>
    refine ⟨?_, by rw [pow_zero, tateGaussNorm_one_eq_one]⟩
    rw [pow_zero, mul_zero]
    exact hasWeierstrassDegree_one
  | succ k ih =>
    rw [pow_succ, tateGaussNorm_mul_eq_mul, ih.2, hZ1, mul_one, mul_add_one]
    exact ⟨inv_wd_mul ih.1 hZ, rfl⟩

theorem inv_wd_perturb {a b : T1 K} {s : ℕ} (ha : inv_wd a s) (hab : nT (b - a) < nT a) :
    inv_wd b s ∧ nT b = nT a := by
  obtain ⟨h0, h1, h2⟩ := (inv_wd_iff a s).1 ha
  have hc : ∀ n, inv_c b n = inv_c a n + inv_c (b - a) n := fun n => by rw [inv_c_sub]; ring
  have hle : nT b ≤ nT a := by
    have : b = a + (b - a) := by ring
    rw [this]; exact (tateGaussNorm_add_le_max _ _).trans (max_le le_rfl hab.le)
  have hs : ‖inv_c b s‖ = nT a := by
    rw [hc, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm, h1]
    · exact max_eq_left ((inv_c_le _ _).trans hab.le)
    · rw [h1]; exact ne_of_gt (lt_of_le_of_lt (inv_c_le _ _) hab)
  have heq : nT b = nT a := le_antisymm hle (hs.symm.le.trans (inv_c_le b s))
  refine ⟨(inv_wd_iff b s).2 ⟨by rw [heq]; exact h0, by rw [heq]; exact hs, fun n hn => ?_⟩, heq⟩
  rw [heq, hc]
  exact lt_of_le_of_lt (inv_add_le _ _) (max_lt (h2 n hn) (lt_of_le_of_lt (inv_c_le _ _) hab))

theorem inv_ev_c (Z : T1 K) (g : Polynomial K) (n : ℕ) :
    inv_c (inv_ev Z g) n = ∑ k ∈ Finset.range (g.natDegree + 1), g.coeff k * inv_c (Z ^ k) n := by
  rw [inv_ev, Polynomial.eval₂_eq_sum_range, inv_c_sum]
  simp_rw [tateCoeff_const_mul]

theorem inv_ev_le {Z : T1 K} (hZ : nT Z ≤ 1) (g : Polynomial K) {B : ℝ} (hB : 0 ≤ B)
    (hg : ∀ k, ‖g.coeff k‖ ≤ B) : nT (inv_ev Z g) ≤ B :=
  tateNorm_le_of_coeff_le hB fun n => by
    rw [inv_ev_c]
    refine inv_sum_le _ _ hB fun k _ => ?_
    rw [norm_mul]
    calc _ ≤ B * 1 := mul_le_mul (hg k) ((inv_c_le _ _).trans (tateGaussNorm_pow_le_one hZ k))
          (norm_nonneg _) hB
      _ = B := mul_one B

theorem inv_top (g : Polynomial K) (hg : g ≠ 0) : ∃ (j : ℕ) (B : ℝ), 0 < B ∧ ‖g.coeff j‖ = B ∧
    (∀ k, ‖g.coeff k‖ ≤ B) ∧ ∀ k, j < k → ‖g.coeff k‖ < B := by
  classical
  set d := g.natDegree
  have hne : (Finset.range (d + 1)).Nonempty := ⟨0, by simp⟩
  set B := (Finset.range (d + 1)).sup' hne fun k => ‖g.coeff k‖
  have hBle : ∀ k, ‖g.coeff k‖ ≤ B := fun k => by
    by_cases hk : k ≤ d
    · exact Finset.le_sup' (fun k => ‖g.coeff k‖) (Finset.mem_range.2 (Nat.lt_succ_of_le hk))
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hk), norm_zero]
      exact (norm_nonneg _).trans (Finset.le_sup' (fun k => ‖g.coeff k‖)
        (Finset.mem_range.2 (Nat.succ_pos d)))
  have hBpos : 0 < B := lt_of_lt_of_le (norm_pos_iff.2 (Polynomial.leadingCoeff_ne_zero.2 hg))
    (hBle d)
  obtain ⟨k0, hk0, hk0B⟩ := Finset.exists_mem_eq_sup' hne fun k => ‖g.coeff k‖
  set T := (Finset.range (d + 1)).filter fun k => ‖g.coeff k‖ = B
  have hT : T.Nonempty := ⟨k0, Finset.mem_filter.2 ⟨hk0, hk0B.symm⟩⟩
  refine ⟨T.max' hT, B, hBpos, (Finset.mem_filter.1 (T.max'_mem hT)).2, hBle, fun k hk => ?_⟩
  refine lt_of_le_of_ne (hBle k) fun heq => ?_
  by_cases hkd : k ≤ d
  · have : k ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hkd), heq⟩
    exact absurd (T.le_max' k this) (not_le.2 hk)
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 hkd), norm_zero] at heq
    linarith

theorem inv_ev_wd {Z : T1 K} {Q : ℕ} (hZ : inv_wd Z Q) (hZ1 : nT Z = 1) (hQ : 1 ≤ Q)
    (g : Polynomial K) {j : ℕ} {B : ℝ} (hB : 0 < B) (hj : ‖g.coeff j‖ = B)
    (hle : ∀ k, ‖g.coeff k‖ ≤ B) (hlt : ∀ k, j < k → ‖g.coeff k‖ < B) :
    inv_wd (inv_ev Z g) (Q * j) ∧ nT (inv_ev Z g) = B := by
  classical
  have hP : ∀ k, ‖inv_c (Z ^ k) (Q * k)‖ = 1 ∧ (∀ n, ‖inv_c (Z ^ k) n‖ ≤ 1) ∧
      ∀ n, Q * k < n → ‖inv_c (Z ^ k) n‖ < 1 := fun k => by
    obtain ⟨h1, h2⟩ := inv_wd_pow hZ hZ1 k
    obtain ⟨_, h3, h4⟩ := (inv_wd_iff _ _).1 h1
    rw [h2] at h3 h4
    exact ⟨h3, fun n => (inv_c_le _ n).trans h2.le, h4⟩
  have hjd : j ≤ g.natDegree := by
    by_contra h
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.1 h), norm_zero] at hj
    linarith
  set S := Finset.range (g.natDegree + 1)
  have hjS : j ∈ S := Finset.mem_range.2 (Nat.lt_succ_of_le hjd)
  have hterm : ∀ k n, ‖g.coeff k * inv_c (Z ^ k) n‖ ≤ B := fun k n => by
    rw [norm_mul]
    calc _ ≤ B * 1 := mul_le_mul (hle k) ((hP k).2.1 n) (norm_nonneg _) hB.le
      _ = B := mul_one B
  have hsmall : ∀ k n, (j < k ∨ Q * k < n) → ‖g.coeff k * inv_c (Z ^ k) n‖ < B := fun k n h => by
    rw [norm_mul]
    rcases h with h | h
    · calc _ ≤ ‖g.coeff k‖ * 1 := mul_le_mul_of_nonneg_left ((hP k).2.1 n) (norm_nonneg _)
        _ < B := by rw [mul_one]; exact hlt k h
    · calc _ ≤ B * ‖inv_c (Z ^ k) n‖ := mul_le_mul_of_nonneg_right (hle k) (norm_nonneg _)
        _ < B * 1 := mul_lt_mul_of_pos_left ((hP k).2.2 n h) hB
        _ = B := mul_one B
  have hall : ∀ n, ‖inv_c (inv_ev Z g) n‖ ≤ B := fun n => by
    rw [inv_ev_c]; exact inv_sum_le _ _ hB.le fun k _ => hterm k n
  have hat : ‖inv_c (inv_ev Z g) (Q * j)‖ = B := by
    rw [inv_ev_c, ← Finset.add_sum_erase S _ hjS, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm]
    · rw [norm_mul, hj, (hP j).1, mul_one]
      refine max_eq_left (norm_finset_sum_lt_of_forall_lt _ _ hB fun k hk => hsmall k _ ?_).le
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with h | h
      · right; exact Nat.mul_lt_mul_of_pos_left h (by omega)
      · left; exact h
    · rw [norm_mul, hj, (hP j).1, mul_one]
      refine ne_of_gt (norm_finset_sum_lt_of_forall_lt _ _ hB fun k hk => hsmall k _ ?_)
      rcases lt_or_gt_of_ne (Finset.ne_of_mem_erase hk) with h | h
      · right; exact Nat.mul_lt_mul_of_pos_left h (by omega)
      · left; exact h
  have hnT : nT (inv_ev Z g) = B := le_antisymm (tateNorm_le_of_coeff_le hB.le hall) (hat.symm.le.trans (inv_c_le _ _))
  refine ⟨(inv_wd_iff _ _).2 ⟨by rw [hnT]; exact hB, by rw [hnT]; exact hat, fun n hn => ?_⟩, hnT⟩
  rw [hnT, inv_ev_c]
  refine norm_finset_sum_lt_of_forall_lt _ _ hB fun k _ => hsmall k n ?_
  by_cases hk : j < k
  · left; exact hk
  · right; exact lt_of_le_of_lt (Nat.mul_le_mul_left Q (not_lt.1 hk)) hn

end

end
end AbsoluteGrothendieck.DifferentialModuleFamily
