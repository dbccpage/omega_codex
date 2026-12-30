module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Summable
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.Shift

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private lemma thetaTerm_add_div (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) {M : ℕ}
    (b : Fin g → Fin M) (x : Fin g → ℝ) :
    thetaTerm τ (fun j => z j + ((b j : ℕ) : ℂ) / M) x =
      exp (2 * Real.pi * I * ∑ j, (x j : ℂ) * ((b j : ℕ) : ℂ) / M) * thetaTerm τ z x := by
  unfold thetaTerm
  rw [← exp_add]
  congr 1
  have h : ((fun j => (x j : ℂ)) ⬝ᵥ fun j => z j + ((b j : ℕ) : ℂ) / M) =
      ((fun j => (x j : ℂ)) ⬝ᵥ z) + ∑ j, (x j : ℂ) * ((b j : ℕ) : ℂ) / M := by
    simp only [dotProduct, mul_add, Finset.sum_add_distrib, mul_div_assoc]
  rw [h]
  ring

private lemma sum_exp_mul_div {M : ℕ} (hM : 0 < M) (n : ℤ) :
    ∑ t : Fin M, exp (2 * Real.pi * I * ((n : ℂ) * ((t : ℕ) : ℂ) / M)) =
      if (M : ℤ) ∣ n then (M : ℂ) else 0 := by
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have key : ∀ t : ℕ, exp (2 * Real.pi * I * ((n : ℂ) * (t : ℂ) / M)) =
      exp (2 * Real.pi * I * n / M) ^ t := by
    intro t
    rw [← exp_nat_mul]
    congr 1
    ring
  simp only [key]
  rw [Fin.sum_univ_eq_sum_range (fun t => exp (2 * Real.pi * I * n / M) ^ t)]
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    have h1 : exp (2 * Real.pi * I * (((M : ℤ) * q : ℤ) : ℂ) / M) = 1 := by
      push_cast
      rw [mul_div_assoc, mul_div_cancel_left₀ _ hM', mul_comm]
      exact exp_int_mul_two_pi_mul_I q
    rw [h1]
    simp
  · have h1 : exp (2 * Real.pi * I * n / M) ≠ 1 := by
      intro h1
      rw [exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      rw [div_eq_iff hM'] at hm
      have h2 : (n : ℂ) = ((M * m : ℤ) : ℂ) := by
        push_cast
        exact mul_left_cancel₀ two_pi_I_ne_zero (hm.trans (by ring))
      exact h ⟨m, by exact_mod_cast h2⟩
    have h2 : exp (2 * Real.pi * I * n / M) ^ M = 1 := by
      rw [← exp_nat_mul, show (M : ℂ) * (2 * Real.pi * I * n / M) = n * (2 * Real.pi * I) by
        field_simp]
      exact exp_int_mul_two_pi_mul_I n
    rw [geom_sum_eq h1, h2]
    simp

private lemma sum_exp_dotProduct {M : ℕ} (hM : 0 < M) (n : Fin g → ℤ) :
    ∑ b : Fin g → Fin M, exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * ((b j : ℕ) : ℂ) / M) =
      if ∀ j, (M : ℤ) ∣ n j then (M : ℂ) ^ g else 0 := by
  classical
  have h : ∀ b : Fin g → Fin M, exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * ((b j : ℕ) : ℂ) / M) =
      ∏ j, exp (2 * Real.pi * I * ((n j : ℂ) * ((b j : ℕ) : ℂ) / M)) := by
    intro b
    rw [Finset.mul_sum, exp_sum]
  simp only [h]
  rw [← Fintype.prod_sum
    (fun j (t : Fin M) => exp (2 * Real.pi * I * ((n j : ℂ) * ((t : ℕ) : ℂ) / M)))]
  simp only [sum_exp_mul_div hM, Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

theorem classMoment_eq_sum (s : Multiset (Fin g)) {M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel τ) (u : Fin g → ℝ) (z : Fin g → ℂ) :
    classMoment s M τ u z = ((M : ℂ) ^ g)⁻¹ * ∑ b : Fin g → Fin M,
      exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / M)) *
        thetaMoment s τ u fun j => z j + ((b j : ℕ) : ℂ) / M := by
  classical
  have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  set F : (Fin g → ℤ) → ℂ := fun n =>
    monomialWeight s (fun j => n j + u j) * thetaTerm τ z fun j => n j + u j with hF
  have hterm : ∀ (b : Fin g → Fin M) (n : Fin g → ℤ),
      exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / M)) *
        (monomialWeight s (fun j => n j + u j) *
          thetaTerm τ (fun j => z j + ((b j : ℕ) : ℂ) / M) fun j => n j + u j) =
      exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * ((b j : ℕ) : ℂ) / M) * F n := by
    intro b n
    have he : exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / M)) *
        exp (2 * Real.pi * I * ∑ j, (((n j + u j : ℝ)) : ℂ) * ((b j : ℕ) : ℂ) / M) =
        exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * ((b j : ℕ) : ℂ) / M) := by
      rw [← exp_add]
      congr 1
      push_cast
      simp only [add_mul, add_div, Finset.sum_add_distrib]
      ring
    rw [thetaTerm_add_div, hF]
    linear_combination (monomialWeight s (fun j => n j + u j) * thetaTerm τ z fun j => n j + u j) * he
  have hsum : ∀ b : Fin g → Fin M, Summable fun n : Fin g → ℤ =>
      exp (-(2 * Real.pi * I * ∑ j, (u j : ℂ) * ((b j : ℕ) : ℂ) / M)) *
        (monomialWeight s (fun j => n j + u j) *
          thetaTerm τ (fun j => z j + ((b j : ℕ) : ℂ) / M) fun j => n j + u j) :=
    fun b => (summable_norm_thetaMoment s hτ u _).of_norm.mul_left _
  have hchar : ∀ n : Fin g → ℤ, (∑ b : Fin g → Fin M,
      exp (2 * Real.pi * I * ∑ j, (n j : ℂ) * ((b j : ℕ) : ℂ) / M)) * F n =
      (M : ℂ) ^ g * (if ∀ j, (M : ℤ) ∣ n j then F n else 0) := by
    intro n
    rw [sum_exp_dotProduct hM n]
    split_ifs <;> simp
  have hinj : Function.Injective fun (k : Fin g → ℤ) (j : Fin g) => (M : ℤ) * k j := by
    intro k k' h
    funext j
    exact mul_left_cancel₀ hMz (congrFun h j)
  have hsupp : Function.support (fun n : Fin g → ℤ => if ∀ j, (M : ℤ) ∣ n j then F n else 0) ⊆
      Set.range fun (k : Fin g → ℤ) (j : Fin g) => (M : ℤ) * k j := by
    intro n hn
    by_cases h : ∀ j, (M : ℤ) ∣ n j
    · choose q hq using h
      exact ⟨q, funext fun j => (hq j).symm⟩
    · exact (hn (by simp [h])).elim
  calc classMoment s M τ u z = ∑' k : Fin g → ℤ, F fun j => (M : ℤ) * k j := by
        unfold classMoment
        refine tsum_congr fun k => ?_
        have hk : (fun j => (((M : ℤ) * k j : ℤ) : ℝ) + u j) = fun j => u j + M * k j := by
          funext j
          push_cast
          ring
        rw [hF]
        dsimp only
        rw [hk]
    _ = ∑' n : Fin g → ℤ, if ∀ j, (M : ℤ) ∣ n j then F n else 0 := by
        refine Eq.trans (tsum_congr fun k => ?_) (hinj.tsum_eq hsupp)
        simp
    _ = _ := by
        symm
        unfold thetaMoment
        simp_rw [← tsum_mul_left]
        rw [← Summable.tsum_finsetSum fun b _ => hsum b]
        simp_rw [hterm, ← Finset.sum_mul, hchar]
        rw [tsum_mul_left, inv_mul_cancel_left₀ (pow_ne_zero _ hM')]

theorem exists_classMoment_eq_sum_levelMoment {M : ℕ} (hM : 0 < M) (v : Fin g → ℤ) :
    ∃ l : Characteristic g M → ℂ, ∑ c, ‖l c‖ ≤ 1 ∧
      ∀ (s : Multiset (Fin g)) (τ : Matrix (Fin g) (Fin g) ℂ), Siegel τ → ∀ z : Fin g → ℂ,
        classMoment s M τ (fun j => (v j : ℝ) / M) z = ∑ c, l c * levelMoment s M τ z c := by
  classical
  have hMz : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMpos : (0 : ℤ) < M := by exact_mod_cast hM
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  let a : Fin g → Fin M := fun j => ⟨(v j % M).toNat, by
    have := Int.emod_nonneg (v j) hMz
    have := Int.emod_lt_of_pos (v j) hMpos
    omega⟩
  have ha : ∀ j, (v j : ℝ) / M = ((a j : ℕ) : ℝ) / M + ((v j / M : ℤ) : ℝ) := by
    intro j
    have h1 : ((a j : ℕ) : ℤ) = v j % M := Int.toNat_of_nonneg (Int.emod_nonneg _ hMz)
    have h2 : ((a j : ℕ) : ℝ) = ((v j % M : ℤ) : ℝ) := by rw [← h1, Int.cast_natCast]
    have h3 : (v j : ℝ) = ((a j : ℕ) : ℝ) + M * ((v j / M : ℤ) : ℝ) := by
      have h4 := congrArg (Int.cast : ℤ → ℝ) (Int.emod_add_mul_ediv (v j) M)
      push_cast at h4
      rw [h2]
      linarith
    rw [h3, add_div, mul_div_cancel_left₀ _ hMr]
  have hnorm : ∀ b : Fin g → Fin M,
      ‖exp (-(2 * Real.pi * I * ∑ j, (((v j : ℝ) / M : ℝ) : ℂ) * ((b j : ℕ) : ℂ) / M))‖ = 1 := by
    intro b
    have h : -(2 * Real.pi * I * ∑ j, (((v j : ℝ) / M : ℝ) : ℂ) * ((b j : ℕ) : ℂ) / M) =
        ((-(2 * Real.pi * ∑ j, (v j : ℝ) / M * ((b j : ℕ) : ℝ) / M) : ℝ) : ℂ) * I := by
      push_cast
      ring
    rw [h, norm_exp_ofReal_mul_I]
  let l : Characteristic g M → ℂ := fun c => if c.1 = a then
    ((M : ℂ) ^ g)⁻¹ * exp (-(2 * Real.pi * I * ∑ j, (((v j : ℝ) / M : ℝ) : ℂ) * ((c.2 j : ℕ) : ℂ) / M))
    else 0
  refine ⟨l, ?_, ?_⟩
  · have hl : ∀ c, ‖l c‖ = if c.1 = a then ((M : ℝ) ^ g)⁻¹ else 0 := by
      intro c
      simp only [l]
      split_ifs
      · rw [norm_mul, hnorm, mul_one, norm_inv, norm_pow, Complex.norm_natCast]
      · simp
    refine le_of_eq ?_
    rw [Fintype.sum_prod_type, Finset.sum_eq_single a (fun x _ hx => by simp [hl, hx]) (by simp)]
    simp [hl, hMr]
  · intro s τ hτ z
    have hlevel : ∀ b : Fin g → Fin M, thetaMoment s τ (fun j => (v j : ℝ) / M)
        (fun j => z j + ((b j : ℕ) : ℂ) / M) = levelMoment s M τ z (a, b) := by
      intro b
      unfold levelMoment
      simp_rw [ha]
      exact thetaMoment_add_int s τ _ (fun j => v j / M) _
    rw [classMoment_eq_sum s hM hτ, Fintype.sum_prod_type,
      Finset.sum_eq_single (f := fun x => ∑ y, l (x, y) * levelMoment s M τ z (x, y)) a
        (fun x _ hx => Finset.sum_eq_zero fun y _ => by simp [l, hx]) (by simp),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← hlevel b]
    simp only [l, ↓reduceIte]
    ring

end AbcNumberFields.ThetaHeights
