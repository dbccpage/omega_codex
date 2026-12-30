import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.PieriRecursion
import Gln.AnabelianGeometry.Foundations.PadicGroups.GeneralLinear.IntegralMatrixReduction
noncomputable section
open Classical Matrix
namespace PadicSections.G.FunctionFieldLanglands.Lo
variable {K : Type} [Field K] {O : ValuationSubring K} {π : Kˣ} {Om : Type} [Field Om] {ψ : AddChar K Om} {k : ℕ}

private theorem swp (a : Fin k → ℤ) (σ : Equiv.Perm (Fin k)) : submatrixPermGL (pw π a) σ σ = pw π (a ∘ σ) :=
  Units.ext (submatrix_diagonal_equiv (fun i => (π : K) ^ a i) σ)
theorem spherical_vanishing_holds : LineStabilizerInvariantVanishing := by
  intro K _ O π Om _ ψ k F Φ e R he T L B
  have := F.1
  have := Fintype.ofFinite (κ O)
  have := F.2.2.2.1
  have sw : ∀ g x (σ : Equiv.Perm (Fin (k + 1))), Φ (g * submatrixPermGL 1 σ 1 * x) = Φ (g * submatrixPermGL x σ σ) := fun g x σ => by
    rw [← R _ _ (submatrixPermGL_one_mem_Kg 1 σ), ← submatrixPermGL_one_mul_mul x]; simp only [mul_assoc]
  have Z : ∀ a, Φ (pw π a) = 0 := by
    refine eq_zero_of_pieri_recursion (fun a => Φ (pw π a)) e he (fun a i l i0 l0 => ?_) (fun b j => ?_) B
    · have := sw 1 (pw π a) (Equiv.swap i l)
      rw [one_mul, one_mul, swp, L _ _ (submatrixPermGL_one_mem_Kg _ _) fun x x0 => ?_] at this
      · exact this.symm
      · rw [submatrixPermGL_val_apply, Units.val_one, one_apply_ne]
        · exact isDivisibleByUniformizerPow_zero_left _
        · rw [Equiv.swap_apply_def]; split_ifs <;> assumption
    let α : Fin (k + 1) → ℤ := fun i => -(2 * b i + if i = 0 then 1 else 0)
    let σ := Tuple.sort α
    have mo : ∀ r c, σ⁻¹ r < σ⁻¹ c → α r ≤ α c := fun r c q => by simpa [σ] using Tuple.monotone_sort α q.le
    refine ⟨fun I => Fintype.card (pieriInversionPairs (I.map σ.symm.toEmbedding) → κ O), fun I => Fintype.card_ne_zero, ?_⟩
    simp only
    rw [← R (pw π b) _ (submatrixPermGL_one_mem_Kg σ⁻¹ 1), ← T, pieri_sum F j Φ R]
    refine Finset.sum_equiv σ.symm.finsetCongr (fun I => by simp) fun I _ => ?_
    rw [Finset.sum_congr rfl (g := fun _ => Φ (pw π (b + pieriA_i I))) fun f _ => ?_, Finset.sum_const, nsmul_eq_mul]
    · rfl
    rw [sw, ← submatrixPermGL_mul _ _ _ σ⁻¹, swp, show pieriA_i (σ.symm.finsetCongr I) ∘ ⇑σ⁻¹ = pieriA_i I by ext; simp [Equiv.Perm.inv_def, pieriA_i]]
    have uk : submatrixPermGL (pieriA_n f) σ⁻¹ σ⁻¹ ∈ IntegralGeneralLinearSubgroup O (k + 1) := by
      rw [← submatrixPermGL_one_mul_mul]; exact mul_mem (mul_mem (submatrixPermGL_one_mem_Kg _ _) (pieriUnipotent_mem_integralGeneralLinearSubgroup f)) (submatrixPermGL_one_mem_Kg _ _)
    have u0 : ∀ r c, r ≠ c → (submatrixPermGL (pieriA_n f) σ⁻¹ σ⁻¹).val r c = 0 ∨ α r ≤ α c := fun r c q =>
      (le_or_gt _ _).imp (fun l => (pieriUnipotent_upperUnitriangular f _ _ l).trans (if_neg (σ⁻¹.injective.ne q))) (mo r c)
    generalize submatrixPermGL (pieriA_n f) σ⁻¹ σ⁻¹ = u at uk u0
    have d : ∀ r c (n : ℤ), (r = c → n ≤ 0) → (α r ≤ α c → n ≤ b r - b c) → IsDivisibleByUniformizerPow O π ((pw π b * u * pw π (-b)).val r c) n := fun r c n p q => by
      rw [uniformizerDiagonal_mul_mul_apply]
      have := isDivisibleByUniformizerPow_mul (isDivisibleByUniformizerPow_zpow_self (b r + (-b) c)) ((isDivisibleByUniformizerPow_zero_iff_mem (π := π)).2 (int_of_mem_Kg uk r c)) (add_zero _).symm
      by_cases w : r = c
      · exact isDivisibleByUniformizerPow_mono F this (by simpa [w] using p w)
      rcases u0 r c w with z | z
      · rw [z, mul_zero]; exact isDivisibleByUniformizerPow_zero_left _
      · exact isDivisibleByUniformizerPow_mono F this (q z)
    rw [← L (pw π (b + pieriA_i I)) (pw π b * u * pw π (-b)) (mem_Kg_of_int_of_valuation_det (fun r c => isDivisibleByUniformizerPow_zero_iff_mem.1 (d r c 0 (fun _ => le_rfl) fun q => ?_))
      (by rw [← diagonalZpow_inv, Units.val_mul, Units.val_mul, det_units_conj, valuation_det_eq_one_of_mem_maximalCompact uk])) fun r r0 => d r 0 1 (absurd · r0) fun q => ?_,
      diagonalZpow_add, ← diagonalZpow_inv]
    · congr 1; group
    · simp only [α] at q
      split_ifs at q <;> omega
    · simp only [α, if_neg r0, if_true] at q
      omega
  funext g
  obtain ⟨a, h, hh, h', hh', an, rfl⟩ := (iwasawa_holds K O π Om ψ (k + 1) F g).2
  rw [R _ _ hh', Pi.zero_apply]
  have hi := inv_mem hh
  by_cases q : ∀ r, IsDivisibleByUniformizerPow O π (h⁻¹.val r 0) 1
  · rw [← L _ _ hi fun r _ => q r, inv_mul_cancel_left, Z]
  obtain ⟨j, hj, mn⟩ := Finset.exists_min_image (Finset.univ.filter fun r => ¬ IsDivisibleByUniformizerPow O π (h⁻¹.val r 0) 1) id
    ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, (not_forall.1 q).choose_spec⟩⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hj mn
  obtain ⟨j0, j1⟩ := isDivisibleByUniformizerPow_inv_of_not F hj
  rw [sub_self, isDivisibleByUniformizerPow_zero_iff_mem] at j1
  let y : Fin (k + 1) → K := fun r => if j < r then -(h⁻¹.val r 0 * (h⁻¹.val j 0)⁻¹) else 0
  let u := oneAddSqZeroUnit (vecMulVec y (Pi.single j 1)) (vecMulVec_mul_self_eq_zero (by simp [y]))
  have uk : u ∈ IntegralGeneralLinearSubgroup O (k + 1) := oneAddSqZeroUnit_mem_maximalCompact _ _ fun r c => by
    simp only [vecMulVec_apply, Pi.single_apply, y, mul_ite, mul_one, mul_zero]
    split_ifs
    exacts [neg_mem (mul_mem (int_of_mem_Kg hi _ _) j1), zero_mem _, zero_mem _]
  have ck : (pw π a)⁻¹ * u * pw π a ∈ IntegralGeneralLinearSubgroup O (k + 1) := mem_Kg_of_int_of_valuation_det ((integral_uniformizerDiagonal_inv_mul_mul_iff _ _ _).2 fun r c => by
    rcases le_or_gt c r with l | l
    · exact isDivisibleByUniformizerPow_mono F (isDivisibleByUniformizerPow_zero_iff_mem.2 (int_of_mem_Kg uk r c)) (sub_nonpos.2 (an l))
    · convert isDivisibleByUniformizerPow_zero_left (O := O) (π := π) _
      simp only [u, oneAddSqZeroUnit_val, Matrix.add_apply, one_apply_ne l.ne, vecMulVec_apply, Pi.single_apply, y, mul_ite, mul_one, mul_zero, zero_add]
      split_ifs <;> first | rfl | omega)
    (by rw [Units.val_mul, Units.val_mul, det_units_conj', valuation_det_eq_one_of_mem_maximalCompact uk])
  rw [← L _ _ (mul_mem (submatrixPermGL_one_mem_Kg (Equiv.swap 0 j) 1) (mul_mem uk hi)) fun r r0 => ?_, ← R _ _ (inv_mem ck), ← Z (a ∘ Equiv.swap 0 j), ← swp,
    ← one_mul (submatrixPermGL (pw π a) _ _), ← sw]
  · congr 1; group
  · rw [show submatrixPermGL 1 (Equiv.swap 0 j) 1 * (u * h⁻¹) = _ from submatrixPermGL_mul 1 (u * h⁻¹) _ 1 1, one_mul, submatrixPermGL_val_apply]
    have : Equiv.swap 0 j r ≠ j := by rwa [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_right]
    generalize Equiv.swap 0 j r = x at this
    rw [Units.val_mul, oneAddSqZeroUnit_val, add_mul, one_mul, vecMulVec_mul, Matrix.add_apply, vecMulVec_apply, single_one_vecMul, row_apply]
    simp only [y, Equiv.Perm.coe_one, id]
    split_ifs with w
    · rw [neg_mul, inv_mul_cancel_right₀ j0, add_neg_cancel]; exact isDivisibleByUniformizerPow_zero_left _
    · rw [zero_mul, add_zero]
      exact by_contra fun t => w ((mn x t).lt_of_ne' this)
end PadicSections.G.FunctionFieldLanglands.Lo
