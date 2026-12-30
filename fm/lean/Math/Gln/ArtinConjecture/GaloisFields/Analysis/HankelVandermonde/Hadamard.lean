import Gln.ArtinConjecture.GaloisFields.Analysis.HankelVandermonde.RatioLowerBound
set_option autoImplicit false
open Polynomial Matrix Filter Topology
open ArtinGalois.HankelTransformContinuation (pmul hankelDet SubExp)
noncomputable section
namespace ArtinGaloisProofs.HadamardHankelDeterminants

theorem pmul_ofFn (n : ℕ) (v : Fin (n + 1) → ℂ) (F : ℕ → ℂ) (i : ℕ) :
    pmul (ofFn (n + 2) (Fin.cons 1 (fun m => v m.rev))) F (i + (n + 1))
      = (∑ k : Fin (n + 1), F (i + k) * v k) + F (i + (n + 1)) := by
  rw [pmul, ← Finset.sum_subset (Finset.range_subset_range.2 (show n + 2 ≤ i + (n + 1) + 1 by omega))
    (fun x _ hx => by rw [ofFn_coeff_eq_zero_of_ge _ (not_lt.1 (Finset.mem_range.not.1 hx)), zero_mul]),
    Finset.sum_range, Fin.sum_univ_succ, add_comm]
  congr 1
  · rw [← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ofFn_coeff_eq_val_of_lt _ (Fin.is_lt _), Fin.eta, Fin.cons_succ, Fin.revPerm_apply, Fin.rev_rev]
    simp [mul_comm, show i + (n + 1) - (n - (k : ℕ) + 1) = i + (k : ℕ) by omega]
  · rw [ofFn_coeff_eq_val_of_lt _ (Fin.is_lt _)]
    simp

theorem step (n : ℕ) (γ : ℝ) (F : ℕ → ℂ) (hγ : 0 < γ) (hF : SubExp F)
    (hD : ∃ K, ∀ j : ℕ, ‖hankelDet (n + 2) F j‖ ≤ K * Real.exp (-γ * j))
    (hu : ¬ ∃ C, ∀ j : ℕ, ‖hankelDet (n + 1) F j‖ * Real.exp (γ / 5 * j) ≤ C) :
    ∃ p : ℂ[X], p.coeff 0 = 1 ∧ p.natDegree < n + 2 ∧
      ∃ K, ∀ j : ℕ, ‖pmul p F j‖ ≤ K * Real.exp (-(γ / 5 ^ (n + 2)) * j) := by
  obtain ⟨K, hK⟩ := hD
  obtain ⟨L, hL⟩ := sub_hankelDet hF n 2 (γ / 10) (by linarith)
  obtain ⟨J, hJ⟩ := ratio (a := fun i => ‖hankelDet (n + 1) F i‖) (K := K * L) hγ (fun i => norm_nonneg _) hu fun i => by
    have hK0 : 0 ≤ K * Real.exp (-γ * i) := (norm_nonneg _).trans (hK i)
    have h : ‖hankelDet (n + 2) F i * hankelDet n F (i + 2)‖ ≤ K * L * Real.exp (-(9 / 10) * γ * i) := by
      rw [norm_mul]
      refine (mul_le_mul (hK i) (hL i) (norm_nonneg _) hK0).trans (le_of_eq ?_)
      rw [mul_mul_mul_comm, ← Real.exp_add]; ring_nf
    by_cases hd : hankelDet (n + 1) F (i + 1) = 0
    · simp only [hd, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      linarith [(norm_nonneg _).trans h, mul_nonneg (norm_nonneg (hankelDet (n + 1) F i)) (norm_nonneg (hankelDet (n + 1) F (i + 2)))]
    · rw [← jacobi n F i hd] at h
      have := norm_sub_norm_le (hankelDet (n + 1) F (i + 1) ^ 2) (hankelDet (n + 1) F i * hankelDet (n + 1) F (i + 2))
      rw [norm_sub_rev, norm_pow, norm_mul] at this
      linarith
  have hne : ∀ i, J ≤ i → hankelDet (n + 1) F i ≠ 0 := fun i hi e =>
    (Real.exp_pos (-γ * i / 4)).not_ge (by simpa [e] using hJ i hi)
  choose L' hL' using fun k : Fin (n + 1) => sub_adj hF (n + 1) 1 k (Fin.last n) (γ / 20) (by linarith)
  set B := |K| * (∑ k, |L' k|) * Real.exp (γ / 4) with hB
  have diff : ∀ i, J ≤ i →
      ‖sol (n + 1) F i - sol (n + 1) F (i + 1)‖ ≤ B * Real.exp (-(9 / 20) * γ * i) := by
    intro i hi
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    have e := congrArg norm (sol_diff n F i (hne i hi) (hne (i + 1) (by omega)) k)
    rw [norm_mul, norm_mul, norm_mul] at e
    have h1 : Real.exp (-γ * i / 4) * Real.exp (-γ * (i + 1 : ℕ) / 4) ≤
        ‖hankelDet (n + 1) F i‖ * ‖hankelDet (n + 1) F (i + 1)‖ :=
      mul_le_mul (hJ i hi) (hJ (i + 1) (by omega)) (Real.exp_pos _).le (norm_nonneg _)
    have h2 : ‖adjugate (mat (n + 1) F (i + 1)) k (Fin.last n)‖ ≤ (∑ k, |L' k|) * Real.exp (γ / 20 * i) :=
      (hL' k i).trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans
        (Finset.single_le_sum (fun m _ => abs_nonneg (L' m)) (Finset.mem_univ k))) (Real.exp_pos _).le)
    refine le_of_mul_le_mul_left ?_ (mul_pos (Real.exp_pos (-γ * i / 4)) (Real.exp_pos (-γ * (i + 1 : ℕ) / 4)))
    calc _ ≤ ‖hankelDet (n + 1) F i‖ * ‖hankelDet (n + 1) F (i + 1)‖ * ‖(sol (n + 1) F i - sol (n + 1) F (i + 1)) k‖ :=
          mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
      _ = _ := e
      _ ≤ |K| * Real.exp (-γ * i) * ((∑ k, |L' k|) * Real.exp (γ / 20 * i)) :=
          mul_le_mul ((hK i).trans (mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le)) h2
            (norm_nonneg _) (by positivity)
      _ = |K| * (∑ k, |L' k|) * (Real.exp (-γ * i) * Real.exp (γ / 20 * i)) := by ring
      _ = |K| * (∑ k, |L' k|) * (Real.exp (-γ * i / 4) * Real.exp (-γ * (i + 1 : ℕ) / 4) *
            (Real.exp (γ / 4) * Real.exp (-(9 / 20) * γ * i))) := by
          simp only [← Real.exp_add]; push_cast; ring_nf
      _ = _ := by rw [hB]; ring
  set q := Real.exp (-(9 / 20) * γ) with hq
  set C₁ := B * Real.exp (-(9 / 20) * γ * J) with hC
  have hq1 : q < 1 := Real.exp_lt_one_iff.2 (by linarith)
  clear_value B C₁ q
  have hd : ∀ m, dist (sol (n + 1) F (J + m)) (sol (n + 1) F (J + (m + 1))) ≤ C₁ * q ^ m := by
    intro m
    rw [dist_eq_norm, ← Nat.add_assoc]
    refine (diff (J + m) (by omega)).trans (le_of_eq ?_)
    rw [hC, hq, mul_assoc B, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  obtain ⟨v, hv⟩ := cauchySeq_tendsto_of_complete
    (cauchySeq_of_le_geometric (f := fun m => sol (n + 1) F (J + m)) q C₁ hq1 hd)
  have hdist : ∀ i, J ≤ i → ‖v - sol (n + 1) F i‖ ≤ B / (1 - q) * Real.exp (-(9 / 20) * γ * i) := by
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [← dist_eq_norm, dist_comm]
    refine (dist_le_of_le_geometric_of_tendsto q C₁ hq1 hd hv m).trans (le_of_eq ?_)
    rw [hC, hq, mul_assoc, ← Real.exp_nat_mul, ← Real.exp_add]; push_cast; ring_nf
  choose G hG using fun k : Fin (n + 1) => sub_shift hF (k : ℕ) (γ / 20) (by linarith)
  have hdef : ∀ i, J ≤ i → ‖(∑ k : Fin (n + 1), F (i + k) * v k) + F (i + (n + 1))‖ ≤
      B / (1 - q) * (∑ k, G k) * Real.exp (-(2 / 5) * γ * i) := by
    intro i hi
    have e0 := congrFun (sol_spec (hne i hi)) 0
    simp only [Pi.add_apply, Pi.zero_apply, mulVec, dotProduct, mat, col, Matrix.of_apply, Fin.val_zero, add_zero] at e0
    have e : (∑ k : Fin (n + 1), F (i + k) * v k) + F (i + (n + 1))
        = ∑ k : Fin (n + 1), F (i + k) * (v - sol (n + 1) F i) k := by
      simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      linear_combination e0
    rw [e]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun k : Fin (n + 1) =>
      G k * Real.exp (γ / 20 * i) * (B / (1 - q) * Real.exp (-(9 / 20) * γ * i))) fun k _ => ?_).trans (le_of_eq ?_))
    · rw [norm_mul]
      exact mul_le_mul (hG k i) ((norm_le_pi_norm _ k).trans (hdist i hi)) (norm_nonneg _)
        ((norm_nonneg _).trans (hG k i))
    · rw [← Finset.sum_mul, ← Finset.sum_mul]
      have : Real.exp (γ / 20 * i) * Real.exp (-(9 / 20) * γ * i) = Real.exp (-(2 / 5) * γ * i) := by
        rw [← Real.exp_add]; ring_nf
      rw [← this]; ring
  set p := ofFn (n + 2) (Fin.cons (1 : ℂ) (fun m : Fin (n + 1) => v m.rev)) with hp
  refine ⟨p, ?_, ofFn_natDegree_lt (by omega) _, ?_⟩
  · rw [hp, ofFn_coeff_eq_val_of_lt _ (by omega)]; rfl
  set M := B / (1 - q) * (∑ k, G k)
  refine bound_all (J + (n + 1)) (K := M * Real.exp (2 / 5 * γ * (n + 1 : ℕ))) fun j hj => ?_
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left (n + 1) J).trans hj)
  rw [hp, pmul_ofFn]
  have h := hdef i (by omega)
  have hM : 0 ≤ M := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (Real.exp_pos _)
  refine h.trans ?_
  rw [mul_assoc M, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hM
  have h5 : γ / 5 ^ (n + 2) ≤ 2 / 5 * γ := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_le_pow_right₀ (show (1 : ℝ) ≤ 5 by norm_num) (show 2 ≤ n + 2 by omega)]
  have := mul_le_mul_of_nonneg_right h5 (Nat.cast_nonneg (α := ℝ) (i + (n + 1)))
  push_cast at this ⊢
  linarith

theorem main : ∀ (n : ℕ) (γ : ℝ) (F : ℕ → ℂ), 0 < γ → SubExp F →
    (∃ K, ∀ j : ℕ, ‖hankelDet (n + 1) F j‖ ≤ K * Real.exp (-γ * j)) →
    ∃ p : ℂ[X], p.coeff 0 = 1 ∧ p.natDegree < n + 1 ∧
      ∃ K, ∀ j : ℕ, ‖pmul p F j‖ ≤ K * Real.exp (-(γ / 5 ^ (n + 1)) * j) := by
  intro n
  induction n with
  | zero =>
    intro γ F hγ _ ⟨K, hK⟩
    refine ⟨1, by simp, by simp, K, fun j => ?_⟩
    have e : pmul 1 F j = hankelDet 1 F j := by
      simp [pmul, hankelDet, Polynomial.coeff_one]
    rw [e]
    refine (hK j).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
      (nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hK j)) (Real.exp_pos _)))
    have : (0 : ℝ) ≤ γ * j := by positivity
    norm_num; linarith
  | succ n ih =>
    intro γ F hγ hF hD
    by_cases hu : ∃ C, ∀ j : ℕ, ‖hankelDet (n + 1) F j‖ * Real.exp (γ / 5 * j) ≤ C
    · obtain ⟨C, hC⟩ := hu
      obtain ⟨p, h0, h1, K, hp⟩ := ih (γ / 5) F (by linarith) hF ⟨C, fun j => by
        refine le_of_mul_le_mul_right ((hC j).trans (le_of_eq ?_)) (Real.exp_pos (γ / 5 * j))
        rw [mul_assoc, ← Real.exp_add]; simp⟩
      exact ⟨p, h0, by omega, K, fun j => by rw [pow_succ', ← div_div]; exact hp j⟩
    · exact step n γ F hγ hF hD hu

end ArtinGaloisProofs.HadamardHankelDeterminants

theorem ArtinGalois.MeanValueTheory.hadamard_holds : ArtinGalois.MeanValueTheory.Hadamard := fun h γ F h1 hγ hF hD => by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' h1
  exact ArtinGaloisProofs.HadamardHankelDeterminants.main n γ F hγ hF hD
