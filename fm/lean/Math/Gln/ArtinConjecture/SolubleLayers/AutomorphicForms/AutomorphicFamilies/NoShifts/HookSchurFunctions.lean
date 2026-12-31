import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SatakeIsomorphism.Alternants
noncomputable section
namespace ArtinSoluble.X.Fr.Shift
open MeasureTheory Filter Topology
open ArtinGalois.AutomorphicAnalyticInputs ArtinGaloisProofs.a12_satake
variable {r : ℕ} {t : Fin r → ℂ}

def hook (a j : ℕ) (i : Fin r) : ℤ := if i.1 = 0 then a else if i.1 ≤ j then 1 else 0

theorem hook_anti {a j : ℕ} (h : 1 ≤ a ∨ j = 0) : Antitone (hook (r := r) a j) := fun x y (l : x.1 ≤ y.1) => by
  simp only [hook]; split_ifs <;> omega

theorem sum_hook (a : ℕ) {j} (h : j < r) : ∑ i : Fin r, hook a j i = (a + j : ℕ) := by
  have (n : ℕ) : ∑ i : Fin (n + 1), hook a j i = (a + min n j : ℕ) := by
    induction n with
    | zero => simp [hook]
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]
      refine (congrArg (· + _) ih).trans ?_
      simp only [hook, Fin.val_last, Nat.add_one_ne_zero, if_false]; split_ifs <;> omega
  obtain _ | n := r
  · omega
  · rw [this]; omega

theorem alternant_single (m : ℕ) (j : Fin r) : weylNumeratorGL (fun i => if i = j then m + 1 else 0) t =
    if j.1 ≤ m then (-1) ^ j.1 * weylNumeratorGL (hook (m + 1 - j) j) t else 0 := by
  split_ifs with h
  · have := alternant_dotAction_perm (hook (m + 1 - j) j) j.cycleRange t
    simp only [Fin.sign_cycleRange, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one] at this
    rw [← this]; congr 1; ext i
    have : NeZero r := ⟨j.pos.ne'⟩
    have e : (i.1 < j ∧ (j.cycleRange i).1 = i + 1) ∨ (i.1 = j ∧ (j.cycleRange i).1 = 0) ∨ (j.1 < i ∧ (j.cycleRange i).1 = i) :=
      (lt_trichotomy i j).imp (fun h => ⟨h, Fin.coe_cycleRange_of_lt h⟩)
        (.imp (fun h => by simp [h]) fun h => ⟨h, by rw [Fin.cycleRange_of_gt h]⟩)
    simp only [hook, Fin.ext_iff]; split_ifs <;> omega
  · have ne : (⟨j - (m + 1), by omega⟩ : Fin r) ≠ j := fun e => by have : j.1 - (m + 1) = j := congrArg Fin.val e; omega
    exact alternant_eq_zero_of_shifted_eq _ ne (by simp only [ne, if_false, if_true]; omega) t

variable (ht : ∀ i, t i ≠ 0)
include ht

theorem alternant_add (a l : Fin r → ℤ) : weylNumeratorGL (a + l) t =
    ∑ σ : Equiv.Perm (Fin r), (∏ j, t (σ j) ^ a j) * (((σ.sign : ℤ) : ℂ) * ∏ j, t (σ j) ^ (l j + r - 1 - j.val)) := by
  rw [alternant_eq_sum_perm_columns]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_left_comm, ← Finset.prod_mul_distrib]
  simp only [← zpow_add₀ (ht _), Pi.add_apply, add_sub_assoc, add_assoc]

theorem powerSum_mul_alternant (m : ℕ) : (∑ i, t i ^ m) * weylNumeratorGL 0 t = ∑ j, weylNumeratorGL (fun i => if i = j then m else 0) t := by
  have this (a : Fin r → ℤ) := add_zero a ▸ alternant_add ht a 0
  rw [alternant_eq_sum_perm_columns, Finset.sum_congr rfl fun j _ => this _, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← Finset.sum_mul, ← Equiv.sum_comp σ]
  simp

theorem alternant_shift (l : Fin r → ℤ) : weylNumeratorGL (1 + l) t = (∏ i, t i) * weylNumeratorGL l t := by
  rw [alternant_add ht, alternant_eq_sum_perm_columns, Finset.mul_sum]; simp only [Pi.one_apply, zpow_one, Equiv.prod_comp]

theorem cancel {f g : (Fin r → ℂ) → ℂ} (hf : ContinuousAt f t) (hg : ContinuousAt g t)
    (h : ∀ t : Fin r → ℂ, (∀ i, t i ≠ 0) → f t * weylNumeratorGL 0 t = g t * weylNumeratorGL 0 t) : f t = g t := by
  let γ (e : ℂ) (i : Fin r) := t i + e * i.1
  have lim : Tendsto γ (𝓝[≠] 0) (𝓝 t) := (Continuous.tendsto' (by fun_prop) 0 t (by simp [γ])).mono_left nhdsWithin_le_nhds
  refine tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.comp lim) (hg.tendsto.comp lim) ?_
  filter_upwards [eventually_all.2 fun i => (tendsto_pi_nhds.1 lim i).eventually_ne (ht i), nhdsNE_le_cofinite (0 : ℂ)
    (Set.finite_range fun p : Fin r × Fin r => (t p.2 - t p.1) / (p.1.1 - p.2.1)).eventually_cofinite_notMem] with e a b
  refine mul_right_cancel₀ ?_ (h _ a)
  have : weylNumeratorGL 0 (γ e) = ((Matrix.vandermonde (γ e)).transpose.submatrix Fin.revPerm id).det := by
    unfold weylNumeratorGL; congr 1; ext i j
    refine Eq.trans (congrArg (γ e j ^ · : ℤ → ℂ) ?_) (zpow_natCast (γ e j) i.rev)
    simp only [Pi.zero_apply, Fin.val_rev]; omega
  rw [this, Matrix.det_permute, Matrix.det_transpose]
  refine mul_ne_zero (by simp) (Matrix.det_vandermonde_ne_zero_iff.2 fun i j (k : _ + _ = _ + _) => by_contra fun n => b ⟨(i, j), ?_⟩)
  exact (div_eq_iff (sub_ne_zero.2 (Nat.cast_injective.ne (Fin.val_ne_of_ne n)))).2 (by linear_combination -k)

def IsSchur (S : (Fin r → ℤ) → (Fin r → ℂ) → ℂ) : Prop :=
  ∀ l t, (∀ i, t i ≠ 0) → ContinuousAt (S l) t ∧ (Antitone l → S l t * weylNumeratorGL 0 t = weylNumeratorGL l t)

variable {S : (Fin r → ℤ) → (Fin r → ℂ) → ℂ} (h : IsSchur S)
include h

theorem IsSchur.zero : S 0 t = 1 :=
  cancel ht (h 0 t ht).1 continuousAt_const fun t ht => by rw [(h 0 t ht).2 antitone_const, one_mul]

theorem IsSchur.shift {l} (hl : Antitone l) : S (1 + l) t = (∏ i, t i) * S l t :=
  cancel ht (g := fun t => (∏ i, t i) * S l t) (h _ t ht).1 (.mul (by fun_prop) (h _ t ht).1) fun t ht => by
    rw [(h (1 + l) t ht).2 (hl.const_add 1), mul_assoc, (h l t ht).2 hl, alternant_shift ht]

theorem IsSchur.psum (m : ℕ) : ∑ i, t i ^ (m + 1) = ∑ j : Fin r, if j.1 ≤ m then (-1) ^ j.1 * S (hook (m + 1 - j) j) t else 0 := by
  refine cancel ht (f := fun t => ∑ i, t i ^ (m + 1)) (g := fun t => ∑ j : Fin r, if j.1 ≤ m then (-1) ^ j.1 * S (hook (m + 1 - j) j) t else 0)
    (Continuous.continuousAt (by fun_prop)) (tendsto_finset_sum _ fun j _ => ?_) fun t ht => ?_
  · split_ifs
    exacts [Tendsto.const_mul _ (h _ t ht).1, tendsto_const_nhds]
  rw [powerSum_mul_alternant ht, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => (alternant_single m j).trans ?_
  split_ifs
  · rw [mul_assoc, (h _ t ht).2 (hook_anti (by omega))]
  · simp

end ArtinSoluble.X.Fr.Shift
