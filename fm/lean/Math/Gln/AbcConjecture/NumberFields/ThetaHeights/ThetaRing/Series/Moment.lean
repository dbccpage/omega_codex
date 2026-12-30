module
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Series.Product
public import Gln.AbcConjecture.NumberFields.ThetaHeights.ThetaRing.Moments

@[expose] public section

noncomputable section

namespace AbcNumberFields.ThetaHeights

open Matrix Complex

variable {g : ℕ}

open AbcNumberFields.Preliminaries₃

private theorem levelRoot_mem_levelField (M : ℕ) : levelRoot M ∈ levelField M :=
  (IntermediateField.mem_toSubfield _ _).2 (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))

private def scaledIndex (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def momentExponent (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) (p : SiegelIndex g) : ℤ :=
  scaledIndex M c n p.1.1 * scaledIndex M c n p.1.2

private def momentCoeff (s : Multiset (Fin g)) (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) : ℂ :=
  monomialWeight s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    levelRoot M ^ (8 * ∑ j, scaledIndex M c n j * ((c.2 j : ℕ) : ℤ))

private theorem scaledIndex_cast {M : ℕ} (hM : 0 < M) (c : Characteristic g M) (n : Fin g → ℤ) (j : Fin g) :
    (scaledIndex M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [scaledIndex]
  push_cast
  field_simp

private theorem momentCoeff_mem {M : ℕ} (s : Multiset (Fin g)) (c : Characteristic g M) (n : Fin g → ℤ) :
    momentCoeff s M c n ∈ levelField M := by
  refine mul_mem ?_ (zpow_mem (levelRoot_mem_levelField M) _)
  induction s using Multiset.induction_on with
  | empty =>
    simp only [monomialWeight, Multiset.map_zero, Multiset.prod_zero]
    exact one_mem _
  | cons j s ih =>
    rw [monomialWeight_cons]
    refine mul_mem ?_ ih
    have h : (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) = (((n j : ℚ) + ((c.1 j : ℕ) : ℚ) / M : ℚ) : ℂ) := by
      push_cast
      ring
    rw [h]
    exact SubfieldClass.ratCast_mem _ _

private theorem isAdmissibleExponent_momentExponent (M : ℕ) (c : Characteristic g M) (n : Fin g → ℤ) :
    IsAdmissibleExponent (momentExponent M c n) := by
  intro p
  simp only [momentExponent, diagIndex, abs_mul]
  have h := two_mul_le_add_sq |scaledIndex M c n p.1.1| |scaledIndex M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem finite_momentExponent {M : ℕ} (hM : 0 < M) (c : Characteristic g M) (B : ℕ) :
    {n : Fin g → ℤ | exponentTrace (momentExponent M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : exponentTrace (momentExponent M c n) ≤ B := hn
  simp only [exponentTrace, momentExponent, diagIndex] at hn
  have hj : ∀ j, scaledIndex M c n j * scaledIndex M c n j ≤ B := fun j =>
    (Finset.single_le_sum (f := fun i => scaledIndex M c n i * scaledIndex M c n i)
      (fun i _ => mul_self_nonneg _) (Finset.mem_univ j)).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (scaledIndex M c n j)
    have h2 := Int.le_self_sq (-scaledIndex M c n j)
    simp only [scaledIndex] at h h1 h2
    rcases le_or_gt 0 (n j) with hn0 | hn0
    · nlinarith [mul_le_mul_of_nonneg_right hM1 hn0]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 hn0.le]

private theorem momentCoeff_mul_seriesTerm {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : Characteristic g M)
    (n : Fin g → ℤ) (x : BaseIndex g → ℂ) :
    momentCoeff s M c n * seriesTerm M 0 (momentExponent M c n) x =
      monomialWeight s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        thetaTerm (baseMatrix x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := scaledIndex_cast hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (momentExponent M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [momentExponent, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, scaledIndex M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [momentCoeff, seriesTerm, thetaTerm, baseMatrix, dotProduct_siegelMatrix_mulVec, pow_zero, one_mul,
    Complex.exp_add, levelRoot, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

theorem isThetaSeries_nullMoment {M : ℕ} (hM : 0 < M) (s : Multiset (Fin g)) (c : Characteristic g M) :
    IsThetaSeries (levelField M) M (nullMoment s M c) := by
  refine ⟨Fin g → ℤ, fun _ => 0, momentExponent M c, momentCoeff s M c, momentCoeff_mem s c,
    isAdmissibleExponent_momentExponent M c, fun D B => ?_, fun x => ?_⟩
  · simp only [zero_le, true_and]
    exact finite_momentExponent hM c B
  · have hs := summable_norm_thetaMoment s (τ := baseMatrix x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
      (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
    simp only [momentCoeff_mul_seriesTerm hM]
    exact ⟨hs.of_norm.hasSum, hs⟩

theorem isThetaSeries_of_mem_momentAlgebra {M : ℕ} (hM : 0 < M) {F : BaseRing g} (hF : F ∈ momentAlgebra g M) :
    IsThetaSeries (levelField M) M F := by
  unfold momentAlgebra at hF
  induction hF using Algebra.adjoin_induction with
  | mem F hF =>
    rcases hF with rfl | rfl | ⟨p, rfl⟩
    · exact isThetaSeries_algebraMap M (levelRoot_mem_levelField M)
    · exact isThetaSeries_baseScale _ M
    · exact isThetaSeries_nullMoment hM p.1 p.2
  | algebraMap r =>
    have h : algebraMap ℚ (BaseRing g) r = algebraMap ℂ (BaseRing g) (r : ℂ) := by
      rw [← eq_ratCast (algebraMap ℚ ℂ) r, ← RingHom.comp_apply,
        RingHom.ext_rat (algebraMap ℚ (BaseRing g)) ((algebraMap ℂ (BaseRing g)).comp (algebraMap ℚ ℂ))]
    rw [h]
    exact isThetaSeries_algebraMap M (SubfieldClass.ratCast_mem _ r)
  | add F G _ _ hF hG => exact hF.add hG
  | mul F G _ _ hF hG => exact hF.mul hG

end AbcNumberFields.ThetaHeights
