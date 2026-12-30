import Mathlib
set_option autoImplicit false
open Finset Filter Polynomial
noncomputable section
namespace ArtinGaloisProofs.NewtonPowerSumBound
set_option maxHeartbeats 800000
set_option linter.unusedSectionVars false

variable {K : Type} [NormedField K] [CharZero K]

def IsEventuallyNormBounded (l : Filter ℕ) (a : ℕ → K) : Prop := ∃ M : ℝ, ∀ᶠ n in l, ‖a n‖ ≤ M

lemma IsEventuallyNormBounded.add {l : Filter ℕ} {a b : ℕ → K} (ha : IsEventuallyNormBounded l a) (hb : IsEventuallyNormBounded l b) : IsEventuallyNormBounded l (fun n => a n + b n) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  exact ⟨A + B, (hA.and hB).mono fun n h => (norm_add_le _ _).trans (add_le_add h.1 h.2)⟩

lemma IsEventuallyNormBounded.mul {l : Filter ℕ} {a b : ℕ → K} (ha : IsEventuallyNormBounded l a) (hb : IsEventuallyNormBounded l b) : IsEventuallyNormBounded l (fun n => a n * b n) := by
  obtain ⟨A, hA⟩ := ha
  obtain ⟨B, hB⟩ := hb
  refine ⟨max A 0 * max B 0, (hA.and hB).mono fun n h => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (h.1.trans (le_max_left _ _)) (h.2.trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)

lemma IsEventuallyNormBounded.const (l : Filter ℕ) (c : K) : IsEventuallyNormBounded l (fun _ => c) := ⟨‖c‖, Eventually.of_forall fun _ => le_rfl⟩

lemma IsEventuallyNormBounded.congr {l : Filter ℕ} {a b : ℕ → K} (ha : IsEventuallyNormBounded l a) (h : ∀ n, a n = b n) : IsEventuallyNormBounded l b := by
  obtain ⟨A, hA⟩ := ha
  exact ⟨A, hA.mono fun n hn => by rw [← h n]; exact hn⟩

lemma IsEventuallyNormBounded.sum {l : Filter ℕ} {ι : Type} (s : Finset ι) (a : ι → ℕ → K) (h : ∀ i ∈ s, IsEventuallyNormBounded l (a i)) :
    IsEventuallyNormBounded l (fun n => ∑ i ∈ s, a i n) := by
  classical
  unfold IsEventuallyNormBounded at h
  choose! M hM using h
  refine ⟨∑ i ∈ s, M i, ?_⟩
  have : ∀ᶠ n in l, ∀ i ∈ s, ‖a i n‖ ≤ M i := (Filter.eventually_all_finset s).2 hM
  filter_upwards [this] with n hn
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum hn)

theorem esymm_bounded_of_psum_bounded {ι : Type} [Fintype ι] (l : Filter ℕ) (β : ℕ → ι → K)
    (hp : ∀ k, 1 ≤ k → IsEventuallyNormBounded l (fun n => ∑ i, β n i ^ k)) :
    ∀ k, IsEventuallyNormBounded l (fun n => MvPolynomial.eval (β n) (MvPolynomial.esymm ι K k)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact (IsEventuallyNormBounded.const l (1 : K)).congr fun n => by simp [MvPolynomial.esymm_zero]
  · have key : ∀ n, (k : K) * MvPolynomial.eval (β n) (MvPolynomial.esymm ι K k) = (-1) ^ (k + 1) *
        ∑ a ∈ antidiagonal k with a.1 < k, (-1) ^ a.1 * MvPolynomial.eval (β n) (MvPolynomial.esymm ι K a.1) *
          ∑ i, β n i ^ a.2 := by
      intro n
      have := congrArg (MvPolynomial.eval (β n)) (MvPolynomial.mul_esymm_eq_sum ι K k)
      simpa [MvPolynomial.psum, map_sum, map_mul, map_pow] using this
    have hk' : (k : K) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
    have hR : IsEventuallyNormBounded l (fun n => (-1) ^ (k + 1) * ∑ a ∈ antidiagonal k with a.1 < k,
        (-1) ^ a.1 * MvPolynomial.eval (β n) (MvPolynomial.esymm ι K a.1) * ∑ i, β n i ^ a.2) := by
      refine (IsEventuallyNormBounded.const l _).mul (IsEventuallyNormBounded.sum _ _ fun a ha => ?_)
      rw [mem_filter, HasAntidiagonal.mem_antidiagonal] at ha
      exact ((IsEventuallyNormBounded.const l _).mul (ih a.1 ha.2)).mul (hp a.2 (by omega))
    refine ((IsEventuallyNormBounded.const l ((k : K)⁻¹)).mul hR).congr fun n => ?_
    rw [← key n, ← mul_assoc, inv_mul_cancel₀ hk', one_mul]

theorem root_bdd {ι : Type} [Fintype ι] (l : Filter ℕ) (β : ℕ → ι → K)
    (he : ∀ k, IsEventuallyNormBounded l (fun n => MvPolynomial.eval (β n) (MvPolynomial.esymm ι K k))) (i : ι) :
    IsEventuallyNormBounded l (fun n => β n i) := by
  classical
  have h' : ∀ k ∈ range (Fintype.card ι + 1), ∃ M : ℝ,
      ∀ᶠ n in l, ‖MvPolynomial.eval (β n) (MvPolynomial.esymm ι K k)‖ ≤ M := fun k _ => he k
  choose! M hM using h'
  have hE0 : 0 ≤ ∑ k ∈ range (Fintype.card ι + 1), |M k| := Finset.sum_nonneg fun k _ => abs_nonneg (M k)
  refine ⟨(∑ k ∈ range (Fintype.card ι + 1), |M k|) + 1, ((eventually_all_finset _).2 hM).mono fun n hn => ?_⟩
  set E : ℝ := ∑ k ∈ range (Fintype.card ι + 1), |M k| with hEdef
  set s : Multiset K := univ.val.map (β n) with hs
  have hcard : Multiset.card s = Fintype.card ι := by simp [s]
  set P : K[X] := (s.map fun t => X - C t).prod with hPdef
  have hmon : P.Monic := monic_multiset_prod_of_monic _ _ fun t _ => monic_X_sub_C t
  have hdeg : P.natDegree = Fintype.card ι := by rw [hPdef, natDegree_multiset_prod_X_sub_C_eq_card, hcard]
  have hroot : P.IsRoot (β n i) := by
    have : β n i ∈ P.roots := by
      rw [hPdef, roots_multiset_prod_X_sub_C]
      exact Multiset.mem_map_of_mem _ (mem_univ_val i)
    exact isRoot_of_mem_roots this
  have hb := hroot.norm_lt_cauchyBound hmon.ne_zero
  have hsup : (range P.natDegree).sup (fun j => ‖P.coeff j‖₊) ≤ E.toNNReal := by
    refine Finset.sup_le fun j hj => ?_
    rw [mem_range, hdeg] at hj
    have hc := Multiset.prod_X_sub_C_coeff s (k := j) (by rw [hcard]; exact hj.le)
    rw [Real.le_toNNReal_iff_coe_le hE0, coe_nnnorm, hPdef, hc, hcard, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    have hes : s.esymm (Fintype.card ι - j) =
        MvPolynomial.eval (β n) (MvPolynomial.esymm ι K (Fintype.card ι - j)) := by
      rw [hs, ← MvPolynomial.aeval_esymm_eq_multiset_esymm ι K]
      rfl
    rw [hes]
    have hmem : Fintype.card ι - j ∈ range (Fintype.card ι + 1) := mem_range.2 (by omega)
    exact (hn _ hmem).trans ((le_abs_self _).trans (single_le_sum (fun k _ => abs_nonneg (M k)) hmem))
  have hcb : (cauchyBound P : ℝ) ≤ E + 1 := by
    unfold cauchyBound
    rw [hmon.leadingCoeff, nnnorm_one, div_one]
    push_cast
    have := NNReal.coe_le_coe.2 hsup
    rw [Real.coe_toNNReal _ hE0] at this
    linarith
  have h1 : (‖β n i‖₊ : ℝ) < cauchyBound P := by exact_mod_cast hb
  rw [coe_nnnorm] at h1
  linarith

theorem pow_sum_bdd {ι : Type} [Fintype ι] (l : Filter ℕ) (β : ℕ → ι → K)
    (hp : ∀ k, 1 ≤ k → IsEventuallyNormBounded l (fun n => ∑ i, β n i ^ k)) (i : ι) : IsEventuallyNormBounded l (fun n => β n i) :=
  root_bdd l β (esymm_bounded_of_psum_bounded l β hp) i

theorem prod_bdd {N : ℕ} (l : Filter ℕ) (W : Finset (Equiv.Perm (Fin N))) (hW : 1 ∈ W) (β : ℕ → Fin N → K)
    (m : Fin N → ℤ) (hS : ∀ k : ℕ, 1 ≤ k → IsEventuallyNormBounded l (fun n => ∑ s ∈ W, ∏ j, β n (s j) ^ (m j * (k : ℤ)))) :
    IsEventuallyNormBounded l (fun n => ∏ j, β n j ^ m j) := by
  have := pow_sum_bdd l (fun n (s : W) => ∏ j, β n ((s : Equiv.Perm (Fin N)) j) ^ m j) (fun k hk =>
    (hS k hk).congr fun n => by
      refine ((Finset.sum_coe_sort W (fun s => (∏ j, β n (s j) ^ m j) ^ k)).trans
        (Finset.sum_congr rfl fun s _ => ?_)).symm
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [zpow_mul, zpow_natCast]) ⟨1, hW⟩
  simpa using this

end ArtinGaloisProofs.NewtonPowerSumBound
