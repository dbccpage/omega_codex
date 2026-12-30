module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaSeries.RiemannMatrix

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

private def hadamardFour : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, 1, 1, 1; 1, 1, -1, -1; 1, -1, 1, -1; 1, -1, -1, 1]

private lemma riemannMatrix_eq_half (i k : Fin 4) :
    riemannMatrix i k = (hadamardFour i k : ℝ) / 2 := by
  fin_cases i <;> fin_cases k <;> norm_num [riemannMatrix, hadamardFour]

private lemma sum_riemannMatrix_mul (v : Fin 4 → ℤ) (i : Fin 4) :
    ∑ k, riemannMatrix i k * (v k : ℝ) = ((∑ k, hadamardFour i k * v k : ℤ) : ℝ) / 2 := by
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [riemannMatrix_eq_half]
  ring

private def columnParity (n : Fin 4 → Fin g → ℤ) (j : Fin g) : Fin 2 :=
  ⟨((∑ k, n k j) % 2).toNat, by omega⟩

private lemma columnParity_coe (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    ((columnParity n j : ℕ) : ℤ) = (∑ k, n k j) % 2 := by
  show (((∑ k, n k j) % 2).toNat : ℤ) = _
  omega

private def evenColumns : Set (Fin 4 → Fin g → ℤ) :=
  {m | ∀ j, Even (∑ i, m i j)}

private def riemannLower (n : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun i j => (∑ k, hadamardFour i k * n k j - (∑ k, n k j) % 2) / 2

private def riemannLift (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ) : Fin 4 → Fin g → ℤ :=
  fun k j => (∑ l, hadamardFour k l * m l j) / 2 + if k = 0 then ((α j : ℕ) : ℤ) else 0

private lemma hadamardFour_mul_riemannLift (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, hadamardFour i k * riemannLift α m k j = 2 * m i j + ((α j : ℕ) : ℤ) := by
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  fin_cases i <;> simp [riemannLift, hadamardFour, Fin.sum_univ_four] <;> omega

private lemma columnParity_riemannLift (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) : columnParity (riemannLift α m) = α := by
  funext j
  have h := Int.even_iff.mp (hm j)
  rw [Fin.sum_univ_four] at h
  have ha := (α j).isLt
  have hs : (∑ k, riemannLift α m k j) % 2 = ((α j : ℕ) : ℤ) := by
    simp [riemannLift, hadamardFour, Fin.sum_univ_four]
    omega
  apply Fin.ext
  show ((∑ k, riemannLift α m k j) % 2).toNat = (α j : ℕ)
  omega

private lemma two_mul_riemannLower (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    2 * riemannLower n i j + (∑ k, n k j) % 2 = ∑ k, hadamardFour i k * n k j := by
  fin_cases i <;> simp [riemannLower, hadamardFour, Fin.sum_univ_four] <;> omega

private lemma even_sum_riemannLower (n : Fin 4 → Fin g → ℤ) (j : Fin g) :
    Even (∑ i, riemannLower n i j) := by
  rw [Int.even_iff]
  simp [riemannLower, hadamardFour, Fin.sum_univ_four]
  omega

private lemma eq_of_hadamardFour_mul (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, hadamardFour i k * n k j = ∑ k, hadamardFour i k * n' k j) : n = n' := by
  funext k j
  have h0 := h 0 j
  have h1 := h 1 j
  have h2 := h 2 j
  have h3 := h 3 j
  simp [hadamardFour, Fin.sum_univ_four] at h0 h1 h2 h3
  fin_cases k <;> simp <;> omega

private lemma riemannMatrix_mul_riemannLift (α : Fin g → Fin 2) (m : Fin 4 → Fin g → ℤ)
    (hm : ∀ j, Even (∑ i, m i j)) (i : Fin 4) (j : Fin g) :
    ∑ k, riemannMatrix i k * (riemannLift α m k j : ℝ) = (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  have h := sum_riemannMatrix_mul (fun k => riemannLift α m k j) i
  rw [h, hadamardFour_mul_riemannLift α m hm]
  push_cast
  ring

private lemma riemannMatrix_mul_eq (n : Fin 4 → Fin g → ℤ) (i : Fin 4) (j : Fin g) :
    ∑ k, riemannMatrix i k * (n k j : ℝ) =
      (riemannLower n i j : ℝ) + ((columnParity n j : ℕ) : ℝ) / 2 := by
  have h := sum_riemannMatrix_mul (fun k => n k j) i
  rw [h, ← two_mul_riemannLower n i j,
    show ((columnParity n j : ℕ) : ℝ) = (((∑ k, n k j) % 2 : ℤ) : ℝ) by
      rw [← columnParity_coe]; norm_cast]
  push_cast
  ring

private lemma eq_of_riemannMatrix_mul (n n' : Fin 4 → Fin g → ℤ)
    (h : ∀ i j, ∑ k, riemannMatrix i k * (n k j : ℝ) = ∑ k, riemannMatrix i k * (n' k j : ℝ)) :
    n = n' := by
  refine eq_of_hadamardFour_mul n n' fun i j => ?_
  have e := h i j
  have hn := sum_riemannMatrix_mul (fun k => n k j) i
  have hn' := sum_riemannMatrix_mul (fun k => n' k j) i
  rw [hn, hn'] at e
  exact_mod_cast (div_left_inj' two_ne_zero).mp e

private lemma sum_neg_one_zpow_eq (s : Fin g → ℤ) :
    ∑ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      if ∀ j, Even (s j) then (2 : ℂ) ^ g else 0 := by
  have hsplit : ∀ β : Fin g → Fin 2, (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * s j) =
      ∏ j, (-1 : ℂ) ^ (((β j : ℕ) : ℤ) * s j) := by
    intro β
    induction (Finset.univ : Finset (Fin g)) using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ (by norm_num), ih]
  have hprod := Finset.prod_univ_sum (fun _ : Fin g => (Finset.univ : Finset (Fin 2)))
    (fun j b => (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j))
  rw [Fintype.piFinset_univ] at hprod
  simp_rw [hsplit]
  rw [← hprod]
  have hterm : ∀ j, ∑ b : Fin 2, (-1 : ℂ) ^ (((b : ℕ) : ℤ) * s j) =
      if Even (s j) then 2 else 0 := by
    intro j
    rw [Fin.sum_univ_two]
    rcases Int.even_or_odd (s j) with hj | hj
    · simp [hj, hj.neg_one_zpow, one_add_one_eq_two]
    · simp [hj.neg_one_zpow, Int.not_even_iff_odd.mpr hj]
  simp_rw [hterm]
  split_ifs with h
  · simp [h]
  · simp only [not_forall] at h
    obtain ⟨j, hj⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

private lemma inv_two_pow_mul_sum_tsum (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ((2 : ℂ) ^ g)⁻¹ * ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
          F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) =
      ∑' m : Fin 4 → Fin g → ℤ, evenColumns.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m := by
  classical
  have hs : ∀ β : Fin g → Fin 2, Summable fun m : Fin 4 → Fin g → ℤ =>
      (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) *
        F (fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) := by
    intro β
    refine Summable.of_norm ?_
    simpa [norm_mul] using summable_norm_iff.mpr hF
  rw [← Summable.tsum_finsetSum fun β _ => hs β, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  rw [← Finset.sum_mul, sum_neg_one_zpow_eq (fun j => ∑ i, m i j), Set.indicator_apply]
  simp only [evenColumns, Set.mem_ofPred_eq]
  by_cases hm : ∀ j, Even (∑ i, m i j)
  · simp only [hm, implies_true, ↓reduceIte]
    rw [inv_mul_cancel_left₀ (pow_ne_zero _ two_ne_zero)]
  · simp [hm]

private lemma hasSum_ite_columnParity (F : (Fin 4 → Fin g → ℝ) → ℂ) (α : Fin g → Fin 2)
    (hF : Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    HasSum (fun n : Fin 4 → Fin g → ℤ => if columnParity n = α then
        F (fun i j => ∑ k, riemannMatrix i k * (n k j : ℝ)) else 0)
      (∑' m : Fin 4 → Fin g → ℤ, evenColumns.indicator
        (fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) m) := by
  have h1 := (hF.indicator evenColumns).hasSum
  rw [← hasSum_subtype_iff_indicator] at h1
  have hinj : Function.Injective fun m : evenColumns => riemannLift α m.1 := by
    intro m m' h
    apply Subtype.ext
    funext i j
    have e := riemannMatrix_mul_riemannLift α m.1 m.2 i j
    rw [show riemannLift α m.1 = riemannLift α m'.1 from h,
      riemannMatrix_mul_riemannLift α m'.1 m'.2 i j] at e
    exact_mod_cast (add_right_cancel e).symm
  refine (hinj.hasSum_iff ?_).mp ?_
  · intro n hn
    rw [ite_eq_right_iff]
    rintro rfl
    refine absurd ?_ hn
    refine ⟨⟨riemannLower n, even_sum_riemannLower n⟩, ?_⟩
    refine eq_of_riemannMatrix_mul _ _ fun i j => ?_
    rw [riemannMatrix_mul_riemannLift _ _ (even_sum_riemannLower n), riemannMatrix_mul_eq]
  · convert h1 using 1
    funext m
    simp only [Function.comp_apply]
    simp only [columnParity_riemannLift α m.1 m.2, ↓reduceIte]
    congr 1
    funext i j
    exact riemannMatrix_mul_riemannLift α m.1 m.2 i j

theorem tsum_riemannMatrix (F : (Fin 4 → Fin g → ℝ) → ℂ)
    (hF : ∀ α : Fin g → Fin 2,
      Summable fun m : Fin 4 → Fin g → ℤ => F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2) :
    ∑' n : Fin 4 → Fin g → ℤ, F (fun i j => ∑ k, riemannMatrix i k * n k j) =
      ((2 : ℂ) ^ g)⁻¹ * ∑ α : Fin g → Fin 2, ∑ β : Fin g → Fin 2, ∑' m : Fin 4 → Fin g → ℤ,
        (-1 : ℂ) ^ (∑ j, ((β j : ℕ) : ℤ) * ∑ i, m i j) * F fun i j => (m i j : ℝ) + ((α j : ℕ) : ℝ) / 2 := by
  classical
  have hL := hasSum_sum fun α (_ : α ∈ Finset.univ) => hasSum_ite_columnParity F α (hF α)
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at hL
  rw [hL.tsum_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => (inv_two_pow_mul_sum_tsum F α (hF α)).symm

end AbcNumberFields.ThetaHeights
