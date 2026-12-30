import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AlgebraLatticeStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PolynomialLatticeBasis.GaussNorm

open Polynomial Filter Topology

namespace AbsoluteGrothendieck

section Aux

variable {F : Type} [NontriviallyNormedField F]

noncomputable def monicOfCoeffs (d : ℕ) (c : ℕ → F) : F[X] :=
  X ^ d + ∑ i ∈ Finset.range d, C (c i) * X ^ i

theorem coeff_sum_range_C_mul_X_pow (d : ℕ) (c : ℕ → F) (n : ℕ) :
    (∑ i ∈ Finset.range d, C (c i) * X ^ i).coeff n = if n < d then c n else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp [Finset.mem_range]

theorem low_degree (d : ℕ) (c : ℕ → F) :
    (∑ i ∈ Finset.range d, C (c i) * X ^ i).degree < (d : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sum_range_C_mul_X_pow, if_neg (not_lt.mpr hm)]

theorem monicOfCoeffs_monic₃ (d : ℕ) (c : ℕ → F) : (monicOfCoeffs d c).Monic :=
  monic_X_pow_add (low_degree d c)

theorem monicOfCoeffs_natDegree₂ (d : ℕ) (c : ℕ → F) : (monicOfCoeffs d c).natDegree = d := by
  unfold monicOfCoeffs
  rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  rw [degree_X_pow]
  exact low_degree d c

theorem monicOfCoeffs_coeff (d : ℕ) (c : ℕ → F) (n : ℕ) :
    (monicOfCoeffs d c).coeff n = if n < d then c n else if n = d then 1 else 0 := by
  unfold monicOfCoeffs
  rw [coeff_add, coeff_sum_range_C_mul_X_pow, coeff_X_pow]
  by_cases h1 : n < d
  · have h2 : n ≠ d := by omega
    simp [h1, h2]
  · simp [h1]

theorem coeff_of_monic_of_natDegree_le (G : F[X]) (d : ℕ) (hG : G.Monic) (hd : G.natDegree = d) (m : ℕ)
    (hm : d ≤ m) : G.coeff m = if m = d then 1 else 0 := by
  split_ifs with h
  · rw [h, ← hd]
    exact hG.coeff_natDegree
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem sub_degree_lt (G G' : F[X]) (d : ℕ) (hG : G.Monic) (hd : G.natDegree = d)
    (hG' : G'.Monic) (hd' : G'.natDegree = d) : (G - G').degree < (d : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  intro m hm
  rw [coeff_sub, coeff_of_monic_of_natDegree_le G d hG hd m hm, coeff_of_monic_of_natDegree_le G' d hG' hd' m hm, sub_self]

noncomputable def henselModIteration (Q g₀ : F[X]) : ℕ → F[X]
  | 0 => g₀
  | k + 1 => henselModIteration Q g₀ k + Q %ₘ henselModIteration Q g₀ k

theorem henselModIteration_succ (Q g₀ : F[X]) (k : ℕ) :
    henselModIteration Q g₀ (k + 1) = henselModIteration Q g₀ k + Q %ₘ henselModIteration Q g₀ k := rfl

end Aux

section Ultra

variable {F : Type} [NontriviallyNormedField F] [IsUltrametricDist F]

theorem div_near_one (Q H g₀ G : F[X]) (d : ℕ) (hH : H = Q - g₀)
    (hg₀ : g₀.Monic) (hg₀d : g₀.natDegree = d) (hG : G.Monic) (hGd : G.natDegree = d)
    (hG1 : abGaussP G ≤ 1) : abGaussP (Q /ₘ G - 1) ≤ abGaussP H := by
  have hdeg : G.degree = d := by rw [degree_eq_natDegree hG.ne_zero, hGd]
  have h1 : g₀ - G + H %ₘ G + G * (1 + H /ₘ G) = Q := by
    have := modByMonic_add_div H G
    linear_combination this + hH
  have h2 : (g₀ - G + H %ₘ G).degree < G.degree := by
    refine lt_of_le_of_lt (degree_add_le _ _) (max_lt ?_ ?_)
    · rw [hdeg]
      exact sub_degree_lt g₀ G d hg₀ hg₀d hG hGd
    · exact degree_modByMonic_lt H hG
  have key := div_modByMonic_unique (1 + H /ₘ G) (g₀ - G + H %ₘ G) hG ⟨h1, h2⟩
  rw [key.1, add_sub_cancel_left]
  exact (divByMonic_le H G hG hG1).1

theorem gaussNorm_modByMonic_iteration_step (Q H g₀ G : F[X]) (d : ℕ) (hH : H = Q - g₀) (hQ : abGaussP Q ≤ 1)
    (hg₀ : g₀.Monic) (hg₀d : g₀.natDegree = d) (hG : G.Monic) (hGd : G.natDegree = d)
    (hG1 : abGaussP G ≤ 1) :
    (G + Q %ₘ G).Monic ∧ (G + Q %ₘ G).natDegree = d ∧ abGaussP (G + Q %ₘ G) ≤ 1 ∧
      abGaussP (Q %ₘ (G + Q %ₘ G)) ≤ abGaussP (Q %ₘ G) * abGaussP H := by
  have hlt : (Q %ₘ G).degree < G.degree := degree_modByMonic_lt Q hG
  have hM : (G + Q %ₘ G).Monic := hG.add_of_left hlt
  have hN : (G + Q %ₘ G).natDegree = d := by rw [natDegree_add_eq_left_of_degree_lt hlt, hGd]
  have hr1 : abGaussP (Q %ₘ G) ≤ 1 := le_trans (divByMonic_le Q G hG hG1).2 hQ
  have hN1 : abGaussP (G + Q %ₘ G) ≤ 1 := le_trans (gaussP_add_le _ _) (max_le hG1 hr1)
  refine ⟨hM, hN, hN1, ?_⟩
  have hid : Q = (G + Q %ₘ G) * (Q /ₘ G) + -(Q %ₘ G * (Q /ₘ G - 1)) := by
    have := modByMonic_add_div Q G
    linear_combination -this
  have e := congrArg (fun p => p %ₘ (G + Q %ₘ G)) hid
  rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hM).2 (dvd_mul_right (G + Q %ₘ G) (Q /ₘ G)),
    zero_add] at e
  rw [e]
  refine le_trans (divByMonic_le _ _ hM hN1).2 ?_
  rw [gaussP_neg, gaussP_mul]
  exact mul_le_mul_of_nonneg_left (div_near_one Q H g₀ G d hH hg₀ hg₀d hG hGd hG1)
    (by positivity)

theorem henselModIteration_spec (Q H g₀ : F[X]) (d : ℕ) (hH : H = Q - g₀) (hQ : abGaussP Q ≤ 1)
    (hg₀ : g₀.Monic) (hg₀d : g₀.natDegree = d) (hg₀1 : abGaussP g₀ ≤ 1) (k : ℕ) :
    (henselModIteration Q g₀ k).Monic ∧ (henselModIteration Q g₀ k).natDegree = d ∧
      abGaussP (henselModIteration Q g₀ k) ≤ 1 ∧ abGaussP (Q %ₘ henselModIteration Q g₀ k) ≤ abGaussP H ^ k := by
  induction k with
  | zero =>
    refine ⟨hg₀, hg₀d, hg₀1, ?_⟩
    rw [pow_zero]
    exact le_trans (divByMonic_le Q g₀ hg₀ hg₀1).2 hQ
  | succ k ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    obtain ⟨s1, s2, s3, s4⟩ := gaussNorm_modByMonic_iteration_step Q H g₀ _ d hH hQ hg₀ hg₀d h1 h2 h3
    rw [henselModIteration_succ]
    refine ⟨s1, s2, s3, ?_⟩
    rw [pow_succ]
    exact le_trans s4 (mul_le_mul_of_nonneg_right h4 (by positivity))

variable [CompleteSpace F]

theorem exists_monic_integral_factor (Q : F[X]) (d : ℕ) (hQ : abGaussP Q ≤ 1) (hd1 : Q.coeff d = 1)
    (hlt : ∀ i, d < i → ‖Q.coeff i‖₊ < 1) :
    ∃ ρ : F[X], ρ.Monic ∧ ρ.natDegree = d ∧ abGaussP ρ ≤ 1 ∧ ρ ∣ Q := by
  obtain ⟨g₀, hg₀def⟩ : ∃ g₀, g₀ = monicOfCoeffs d Q.coeff := ⟨_, rfl⟩
  obtain ⟨H, hH⟩ : ∃ H, H = Q - g₀ := ⟨_, rfl⟩
  have hg₀ : g₀.Monic := hg₀def ▸ monicOfCoeffs_monic₃ d _
  have hg₀d : g₀.natDegree = d := hg₀def ▸ monicOfCoeffs_natDegree₂ d _
  have hHc : ∀ i, H.coeff i = if d < i then Q.coeff i else 0 := by
    intro i
    rw [hH, coeff_sub, hg₀def, monicOfCoeffs_coeff]
    by_cases h1 : i < d
    · have h3 : ¬ d < i := by omega
      simp [h1, h3]
    · by_cases h2 : i = d
      · simp [h2, hd1]
      · have h3 : d < i := by omega
        simp [h1, h2, h3]
  have heps : abGaussP H < 1 := by
    obtain ⟨j, hj⟩ := exists_coeff_eq_gaussP H
    rw [← hj, hHc j]
    split_ifs with h
    · exact hlt j h
    · simp
  have hg₀1 : abGaussP g₀ ≤ 1 := by
    have e : g₀ = Q - H := by rw [hH]; ring
    rw [e]
    exact le_trans (gaussP_sub_le _ _) (max_le hQ heps.le)
  have hspec := henselModIteration_spec Q H g₀ d hH hQ hg₀ hg₀d hg₀1
  have hcauchy : ∀ i, CauchySeq (fun k => (henselModIteration Q g₀ k).coeff i) := by
    intro i
    refine cauchySeq_of_le_geometric (abGaussP H : ℝ) 1 (by exact_mod_cast heps) ?_
    intro k
    have hx : ∀ a b : F, a - (a + b) = -b := fun a b => by abel
    rw [henselModIteration_succ, coeff_add, dist_eq_norm, hx, norm_neg, one_mul]
    have h5 : ‖(Q %ₘ henselModIteration Q g₀ k).coeff i‖₊ ≤ abGaussP H ^ k :=
      le_trans (coeff_le_gaussP _ i) (hspec k).2.2.2
    exact_mod_cast h5
  choose c hc using fun i => cauchySeq_tendsto_of_complete (hcauchy i)
  obtain ⟨gl, hgl⟩ : ∃ gl, gl = monicOfCoeffs d c := ⟨_, rfl⟩
  have hglM : gl.Monic := hgl ▸ monicOfCoeffs_monic₃ d c
  have hgld : gl.natDegree = d := hgl ▸ monicOfCoeffs_natDegree₂ d c
  have hgl1 : abGaussP gl ≤ 1 := by
    rw [gaussP_le_iff]
    intro i
    rw [hgl, monicOfCoeffs_coeff]
    split_ifs
    · exact le_of_tendsto' (hc i).nnnorm
        (fun k => le_trans (coeff_le_gaussP _ i) (hspec k).2.2.1)
    · simp
    · simp
  refine ⟨gl, hglM, hgld, hgl1, ?_⟩
  rw [← modByMonic_eq_zero_iff_dvd hglM, ← gaussP_eq_zero_iff]
  by_contra hne
  obtain ⟨N, hN⟩ : ∃ N, N = abGaussP (Q %ₘ gl) := ⟨_, rfl⟩
  have hpos : 0 < N := by rw [hN]; exact pos_iff_ne_zero.mpr hne
  have hposR : (0 : ℝ) < N := by exact_mod_cast hpos
  have hev : ∀ᶠ k in atTop, ∀ i ∈ Finset.range d,
      (henselModIteration Q g₀ k).coeff i ∈ Metric.ball (c i) N := by
    rw [eventually_all_finset]
    intro i _
    exact (hc i).eventually (Metric.ball_mem_nhds (c i) hposR)
  obtain ⟨k₀, hk₀⟩ := NNReal.exists_pow_lt_of_lt_one hpos heps
  obtain ⟨k, hk1, hk2⟩ := (hev.and (eventually_ge_atTop k₀)).exists
  obtain ⟨m1, m2, m3, m4⟩ := hspec k
  have hdiff : abGaussP (gl - henselModIteration Q g₀ k) < N := by
    obtain ⟨j, hj⟩ := exists_coeff_eq_gaussP (gl - henselModIteration Q g₀ k)
    rw [← hj, coeff_sub]
    by_cases hjd : j < d
    · rw [hgl, monicOfCoeffs_coeff, if_pos hjd]
      have h6 := hk1 j (Finset.mem_range.2 hjd)
      rw [Metric.mem_ball, dist_comm, dist_eq_norm] at h6
      exact_mod_cast h6
    · rw [coeff_of_monic_of_natDegree_le gl d hglM hgld j (by omega),
        coeff_of_monic_of_natDegree_le _ d m1 m2 j (by omega), sub_self, nnnorm_zero]
      exact hpos
  have hid : Q = gl * (Q /ₘ henselModIteration Q g₀ k) +
      (Q %ₘ henselModIteration Q g₀ k - (gl - henselModIteration Q g₀ k) * (Q /ₘ henselModIteration Q g₀ k)) := by
    have := modByMonic_add_div Q (henselModIteration Q g₀ k)
    linear_combination -this
  have e := congrArg (fun p => p %ₘ gl) hid
  rw [add_modByMonic, (modByMonic_eq_zero_iff_dvd hglM).2
    (dvd_mul_right gl (Q /ₘ henselModIteration Q g₀ k)), zero_add] at e
  have hq1 : abGaussP (Q /ₘ henselModIteration Q g₀ k) ≤ 1 :=
    le_trans (divByMonic_le Q _ m1 m3).1 hQ
  have hbound : N ≤ max (abGaussP H ^ k) (abGaussP (gl - henselModIteration Q g₀ k)) := by
    rw [hN, e]
    refine le_trans (divByMonic_le _ gl hglM hgl1).2 ?_
    refine le_trans (gaussP_sub_le _ _) (max_le_max m4 ?_)
    rw [gaussP_mul]
    calc _ ≤ abGaussP (gl - henselModIteration Q g₀ k) * 1 := mul_le_mul_of_nonneg_left hq1 (by positivity)
      _ = _ := mul_one _
  have hsmall : max (abGaussP H ^ k) (abGaussP (gl - henselModIteration Q g₀ k)) < N :=
    max_lt (lt_of_le_of_lt (pow_le_pow_of_le_one (by positivity) heps.le hk2) hk₀) hdiff
  exact lt_irrefl _ (lt_of_le_of_lt hbound hsmall)

theorem hensel_exists_monic_dvd_gaussNorm_le_one (P : F[X]) (hP : P ≠ 0) (hd : 0 < gaussReducedDegree P) :
    ∃ ρ : F[X], ρ.Monic ∧ 0 < ρ.natDegree ∧ abGaussP ρ ≤ 1 ∧ ρ ∣ P := by
  obtain ⟨hs1, hs2⟩ := gaussReducedDegree_spec P hP
  obtain ⟨d, hdd⟩ : ∃ d, d = gaussReducedDegree P := ⟨_, rfl⟩
  rw [← hdd] at hs1 hs2 hd
  obtain ⟨a, ha⟩ : ∃ a, a = P.coeff d := ⟨_, rfl⟩
  rw [← ha] at hs1
  have hPn : abGaussP P ≠ 0 := fun h => hP ((gaussP_eq_zero_iff P).1 h)
  have ha0 : a ≠ 0 := by
    intro h
    apply hPn
    rw [← hs1, h, nnnorm_zero]
  have han : ‖a‖₊ ≠ 0 := nnnorm_ne_zero_iff.2 ha0
  have c1 : abGaussP (C a⁻¹ * P) ≤ 1 := by
    refine le_of_eq ?_
    rw [gaussP_C_mul, nnnorm_inv, ← hs1, inv_mul_cancel₀ han]
  have c2 : (C a⁻¹ * P).coeff d = 1 := by
    rw [coeff_C_mul, ← ha, inv_mul_cancel₀ ha0]
  have c3 : ∀ i, d < i → ‖(C a⁻¹ * P).coeff i‖₊ < 1 := by
    intro i hi
    rw [coeff_C_mul, nnnorm_mul, nnnorm_inv]
    have h7 := hs2 i hi
    rw [← hs1] at h7
    calc ‖a‖₊⁻¹ * ‖P.coeff i‖₊ < ‖a‖₊⁻¹ * ‖a‖₊ :=
          mul_lt_mul_of_pos_left h7 (inv_pos.2 (pos_iff_ne_zero.2 han))
      _ = 1 := inv_mul_cancel₀ han
  obtain ⟨ρ, h1, h2, h3, h4⟩ := exists_monic_integral_factor (C a⁻¹ * P) d c1 c2 c3
  refine ⟨ρ, h1, by rw [h2]; exact hd, h3, ?_⟩
  have e : P = C a * (C a⁻¹ * P) := by
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ ha0, C_1, one_mul]
  rw [e]
  exact dvd_mul_of_dvd_right h4 _

end Ultra

end AbsoluteGrothendieck
