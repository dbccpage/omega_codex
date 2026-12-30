import Mathlib

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Siegel.Anticanonical
open AddMonoidAlgebra

section seminorm
variable {A ι : Type*} [CommRing A] {ν : RingSeminorm A} {x y : A} {M N : ℝ}

theorem seminorm_mul_le (hx : ν x ≤ M) (hy : ν y ≤ N) : ν (x * y) ≤ M * N :=
  (map_mul_le_mul ν x y).trans (mul_le_mul hx hy (apply_nonneg _ _) ((apply_nonneg _ _).trans hx))

theorem seminorm_pow_le (hx : ν x ≤ N) {k : ℕ} (hk : k ≠ 0) : ν (x ^ k) ≤ N ^ k :=
  (map_pow_le_pow ν x hk).trans (pow_le_pow_left₀ (apply_nonneg _ _) hx k)

variable (hν : IsNonarchimedean ν)
include hν

theorem seminorm_add_le (hx : ν x ≤ N) (hy : ν y ≤ N) : ν (x + y) ≤ N := (hν x y).trans (max_le hx hy)

theorem seminorm_sub_le (hx : ν x ≤ N) (hy : ν y ≤ N) : ν (x - y) ≤ N :=
  sub_eq_add_neg x y ▸ seminorm_add_le hν hx (by rwa [map_neg_eq_map])

theorem seminorm_sum_le {s : Finset ι} {f : ι → A} (hN : 0 ≤ N) (h : ∀ i ∈ s, ν (f i) ≤ N) :
    ν (∑ i ∈ s, f i) ≤ N :=
  Finset.sum_induction f (ν · ≤ N) (fun _ _ => seminorm_add_le hν) (by simpa) h

theorem seminorm_sum_pow_sub_le {p : ℕ} (hp : p.Prime) (k : ℕ) (s : Finset ι) {f : ι → A} (hN : 0 ≤ N)
    (h : ∀ i, ν (f i) ≤ N) : ν ((∑ i ∈ s, f i) ^ p ^ k - ∑ i ∈ s, f i ^ p ^ k) ≤ ν p * N ^ p ^ k := by
  induction s using Finset.cons_induction with
  | empty => simpa [zero_pow (pow_ne_zero k hp.ne_zero)] using by positivity
  | cons i s _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons, add_pow_prime_pow_eq' hp, add_sub_right_comm, add_sub_add_left_eq_sub]
    refine seminorm_add_le hν ih (seminorm_mul_le le_rfl (seminorm_sum_le hν (by positivity) fun l hl => ?_))
    obtain ⟨h0, hl⟩ := Finset.mem_Ioo.1 hl
    rw [mul_comm, ← pow_mul_pow_sub N hl.le]
    exact (hν.nmul_le (by simp)).trans (seminorm_mul_le (seminorm_pow_le (h i) h0.ne')
      (seminorm_pow_le (seminorm_sum_le hν hN fun i _ => h i) (by omega)))

end seminorm

variable {K J : Type*} [NormedField K] [Fintype J]

def ofFun (f : J → K) : AddMonoidAlgebra K J := .ofCoeff (Finsupp.equivFunOnFinite.symm f)

@[simp] theorem coeff_ofFun (f : J → K) (j : J) : (ofFun f).coeff j = f j := rfl

theorem coeff_mul_eq_sum [AddCommGroup J] (x y : AddMonoidAlgebra K J) (l : J) :
    (x * y).coeff l = ∑ j, x.coeff j * y.coeff (l - j) := by
  rw [coeff_mul_apply_left, Finsupp.sum_fintype _ _ (by simp)]
  simp only [neg_add_eq_sub]

def twist [AddCommGroup J] (χ : AddChar J K) : AddMonoidAlgebra K J →* AddMonoidAlgebra K J where
  toFun x := ofFun fun j => χ j * x.coeff j
  map_one' := by
    ext j
    by_cases h : j = 0 <;> simp [one_def, h]
  map_mul' x y := by
    ext l
    simp only [coeff_ofFun, coeff_mul_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_mul_mul_comm, ← χ.map_add_eq_mul, add_sub_cancel]

@[simp] theorem coeff_twist [AddCommGroup J] (χ : AddChar J K) (x : AddMonoidAlgebra K J) (j : J) :
    (twist χ x).coeff j = χ j * x.coeff j := rfl

variable [IsUltrametricDist K] {N : ℝ} {p : ℕ}

theorem norm_sum_le_of_le {f : J → K} (hN : 0 ≤ N) (h : ∀ j, ‖f j‖ ≤ N) : ‖∑ j, f j‖ ≤ N :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hN fun j _ => h j

theorem norm_sum_pow_sub_le (hp : p.Prime) (k : ℕ) {f : J → K} (hN : 0 ≤ N) (h : ∀ j, ‖f j‖ ≤ N) :
    ‖(∑ j, f j) ^ p ^ k - ∑ j, f j ^ p ^ k‖ ≤ ‖(p : K)‖ * N ^ p ^ k :=
  seminorm_sum_pow_sub_le (ν := normRingSeminorm K) IsUltrametricDist.norm_add_le_max hp k _ hN h

theorem norm_le_max_of_norm_sub_le {x y : K} (h : ‖x - y‖ ≤ N) : ‖x‖ ≤ max N ‖y‖ := by
  simpa only [sub_add_cancel] using (IsUltrametricDist.norm_add_le_max (x - y) y).trans (max_le_max_right _ h)

theorem norm_le_norm_sub_one (hp : p ≠ 0) {ζ : K} {k : ℕ} (h : ζ ^ p ^ k = 1) (h1 : ζ ≠ 1) :
    ‖(p : K)‖ ≤ ‖ζ - 1‖ := by
  induction k generalizing ζ with
  | zero => exact absurd (by simpa using h) h1
  | succ k ih =>
    have hζ : ‖ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero (k + 1) hp)).1
      (by rw [← norm_pow, h, norm_one])
    have hpow (i : ℕ) : ‖ζ ^ i - 1‖ ≤ ‖ζ - 1‖ := by
      rw [← geom_sum_mul, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (by simp [hζ]))
    by_cases hp1 : ζ ^ p = 1
    · simpa [geom_sum_eq h1, hp1] using IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
        (s := Finset.range p) (norm_nonneg _) fun i _ => hpow i
    · exact (ih (by rwa [← pow_mul, ← pow_succ']) hp1).trans (hpow p)

variable [AddCommGroup J]

def maxSeminorm : RingSeminorm (AddMonoidAlgebra K J) where
  toFun x := ‖⇑x.coeff‖
  map_zero' := by simp
  add_le' x y := by simpa using norm_add_le ⇑x.coeff ⇑y.coeff
  neg' x := by simp
  mul_le' x y := (pi_norm_le_iff_of_nonempty _).2 fun l => coeff_mul_eq_sum x y l ▸
    norm_sum_le_of_le (by positivity) fun j => norm_mul_le_of_le (norm_le_pi_norm _ _) (norm_le_pi_norm _ _)

abbrev maxNorm (x : AddMonoidAlgebra K J) : ℝ := maxSeminorm (K := K) (J := J) x

theorem maxNorm_le_iff {x : AddMonoidAlgebra K J} : maxNorm x ≤ N ↔ ∀ j, ‖x.coeff j‖ ≤ N :=
  pi_norm_le_iff_of_nonempty _

theorem norm_coeff_le (x : AddMonoidAlgebra K J) (j : J) : ‖x.coeff j‖ ≤ maxNorm x := maxNorm_le_iff.1 le_rfl j

theorem isNonarchimedean_maxNorm : IsNonarchimedean (maxSeminorm (K := K) (J := J)) := fun x y =>
  maxNorm_le_iff.2 fun j =>
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max (norm_coeff_le x j) (norm_coeff_le y j))

theorem maxNorm_smul (c : K) (x : AddMonoidAlgebra K J) : maxNorm (c • x) = ‖c‖ * maxNorm x :=
  norm_smul c ⇑x.coeff

@[simp] theorem maxNorm_single (j : J) (c : K) : maxSeminorm (K := K) (J := J) (single j c) = ‖c‖ := by
  classical
  exact (congrArg norm (Finsupp.single_eq_pi_single j c)).trans (Pi.norm_single (G := fun _ : J => K) c)

theorem maxNorm_twist_le (χ : AddChar J K) (x : AddMonoidAlgebra K J) : maxNorm (twist χ x) ≤ maxNorm x :=
  maxNorm_le_iff.2 fun j => by simpa [AddChar.norm_apply] using norm_coeff_le x j

variable (hp : p.Prime) (hJ : ∀ j : J, p ^ 2 • j = 0) {f : J → K} (hf : ∀ j, ‖f j‖ ≤ N)
include hp hJ hf

theorem maxNorm_pow_sub_le : maxNorm (ofFun f ^ p ^ 2 - single 0 ((∑ j, f j) ^ p ^ 2)) ≤ ‖(p : K)‖ * N ^ p ^ 2 := by
  classical
  have hN := (norm_nonneg _).trans (hf 0)
  have h := seminorm_sum_pow_sub_le isNonarchimedean_maxNorm hp 2 Finset.univ (f := fun j => single j (f j)) hN
    (by simpa)
  have h1 : ∑ j, single j (f j) = ofFun f := by ext j; simp [Finsupp.single_apply]
  have h2 : ∑ j, single j (f j) ^ p ^ 2 = single 0 (∑ j, f j ^ p ^ 2) := by ext j; simp [hJ, Finsupp.single_apply]
  rw [h1, h2, natCast_def, maxNorm_single] at h
  rw [← sub_sub_sub_cancel_right _ _ (single 0 (∑ j, f j ^ p ^ 2)), ← single_sub]
  exact seminorm_sub_le isNonarchimedean_maxNorm h ((maxNorm_single _ _).trans_le (norm_sum_pow_sub_le hp 2 hN hf))

theorem exists_inverse {κ : ℝ} (hN : 0 < N) (hκ : ‖(p : K)‖ * κ < 1) (haug : N ^ p ^ 2 ≤ κ * ‖∑ j, f j‖ ^ p ^ 2) :
    ∃ u, ofFun f * u = 1 ∧ maxNorm u ≤ κ / N := by
  have hq : 1 < p ^ 2 := Nat.one_lt_pow two_ne_zero hp.one_lt
  have hκ0 : 0 < κ := pos_of_mul_pos_left ((pow_pos hN _).trans_le haug) (by positivity)
  have below (x : AddMonoidAlgebra K J) : maxNorm x ≤ κ / N * maxNorm (ofFun f * x) := by
    rcases (show 0 ≤ maxNorm x from apply_nonneg _ _).eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    have eq : (∑ j, f j) ^ p ^ 2 • x =
        ofFun f ^ (p ^ 2 - 1) * (ofFun f * x) - (ofFun f ^ p ^ 2 - single 0 ((∑ j, f j) ^ p ^ 2)) * x := by
      rw [← mul_assoc, pow_sub_one_mul (by omega), ← sub_mul, sub_sub_cancel, Algebra.smul_def]
      rfl
    have h := seminorm_sub_le isNonarchimedean_maxNorm
      (le_max_of_le_left (seminorm_mul_le (y := ofFun f * x)
        (seminorm_pow_le (x := ofFun f) (k := p ^ 2 - 1) (maxNorm_le_iff.2 hf) (by omega)) le_rfl))
      (le_max_of_le_right (seminorm_mul_le (y := x) (maxNorm_pow_sub_le hp hJ hf) le_rfl))
    rw [← eq, ← maxNorm, maxNorm_smul, norm_pow] at h
    have h' := mul_le_mul_of_nonneg_right haug h0.le
    rcases le_max_iff.1 h with h | h <;> replace h := mul_le_mul_of_nonneg_left h hκ0.le
    · rw [div_mul_eq_mul_div, le_div_iff₀ hN]
      rw [← pow_sub_one_mul (n := p ^ 2) (by omega) N] at h'
      exact le_of_mul_le_mul_left (by linarith) (pow_pos hN (p ^ 2 - 1))
    · have := mul_lt_mul_of_pos_right hκ (mul_pos (pow_pos hN (p ^ 2)) h0)
      linarith
  obtain ⟨u, hu⟩ := (LinearMap.mulLeft K (ofFun f)).surjective_of_injective
    ((injective_iff_map_eq_zero _).2 fun x (hx : _ * x = 0) => by
      ext j
      simpa [hx] using (norm_coeff_le x j).trans (below x)) 1
  rw [LinearMap.mulLeft_apply] at hu
  exact ⟨u, hu, by simpa [hu, one_def] using below u⟩

theorem exists_inverse_pow {ρ : ℝ} (hN : 0 < N) (hρ : 1 ≤ ρ) (hκ : ‖(p : K)‖ * (ρ ^ p ^ 2) ^ p ^ 2 < 1)
    (haug : N ≤ ρ * ‖∑ j, f j‖) :
    ∃ u, ofFun (fun j => f j ^ p ^ 2) * u = 1 ∧ maxNorm u ≤ (ρ ^ p ^ 2) ^ p ^ 2 / N ^ p ^ 2 := by
  refine exists_inverse hp hJ (fun j => by grw [norm_pow, hf j]) (by positivity) hκ ?_
  rw [← mul_pow]
  gcongr
  have h : N ^ p ^ 2 ≤ ρ ^ p ^ 2 * ‖(∑ j, f j) ^ p ^ 2‖ := by rw [norm_pow, ← mul_pow]; gcongr
  rcases le_max_iff.1 (norm_le_max_of_norm_sub_le (norm_sum_pow_sub_le hp 2 hN.le hf)) with h' | h'
  · grw [h'] at h
    grw [← le_self_pow₀ (one_le_pow₀ (n := p ^ 2) hρ) (pow_ne_zero 2 hp.ne_zero)] at hκ
    have := mul_lt_mul_of_pos_right hκ (pow_pos hN (p ^ 2))
    linarith
  · grw [h, h']

end MainClauses.AnabelianReciprocity.Forms.Siegel.Anticanonical
