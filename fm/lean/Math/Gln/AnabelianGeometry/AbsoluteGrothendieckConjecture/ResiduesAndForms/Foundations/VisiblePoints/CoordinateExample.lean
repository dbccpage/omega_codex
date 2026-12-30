import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.VisiblePoints.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Example

open MvPolynomial

noncomputable section

namespace AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K]

section general

variable {H : Type} [Field H] {n : ℕ} (D : Fin n → Derivation ℤ H H) (v : Fin n → H)

def isDifferentialProportional (z : H) : Prop := ∀ l k, D l z * v k = D k z * v l

theorem isDifferentialProportional_div {a b : H} (ha : isDifferentialProportional D v a) (hb : isDifferentialProportional D v b) (hb0 : b ≠ 0) :
    isDifferentialProportional D v (a / b) := by
  intro l k
  simp only [Derivation.leibniz_div, smul_eq_mul]
  have h1 := ha l k
  have h2 := hb l k
  field_simp
  linear_combination b * h1 - a * h2

end general

theorem wt_prop_u (HH : Type) [Field HH] [Algebra (GaussCompletion K 1) HH]
    (D' : Fin (1 + 1) → Derivation ℤ HH HH)
    (hD' : ∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K 1 j f)) (j : Fin (1 + 1)) :
    isDifferentialProportional D' (fun j => algebraMap _ HH (threePointHyperplaneVector K j)) (algebraMap _ HH (threePointHyperplaneVector K j)) := by
  intro l k
  rw [hD', hD', ← map_mul, ← map_mul, pderiv_threePointHyperplaneVector_mul_symm]

theorem wt_prop_div (HH : Type) [Field HH] [Algebra (GaussCompletion K 1) HH]
    (D' : Fin (1 + 1) → Derivation ℤ HH HH)
    (hD' : ∀ j f, D' j (algebraMap _ HH f) = algebraMap _ HH (gaussCompletionPderiv K 1 j f))
    (j k l n : Fin (1 + 1)) :
    D' l (algebraMap _ HH (threePointHyperplaneVector K j) / algebraMap _ HH (threePointHyperplaneVector K n)) *
        algebraMap _ HH (threePointHyperplaneVector K k) =
      D' k (algebraMap _ HH (threePointHyperplaneVector K j) / algebraMap _ HH (threePointHyperplaneVector K n)) *
        algebraMap _ HH (threePointHyperplaneVector K l) :=
  isDifferentialProportional_div D' _ (wt_prop_u HH D' hD' j) (wt_prop_u HH D' hD' n)
    ((map_ne_zero _).mpr (threePointHyperplaneVector_ne n)) l k

theorem wt_θv (HH : Type) [Field HH] [Algebra (GaussCompletion K 1) HH] :
    ∑ j, extensionVar K 1 HH j * algebraMap _ HH (threePointHyperplaneVector K j) = 0 := by
  simp only [extensionVar, ← map_mul, ← map_sum, sum_var_mul_threePointHyperplaneVector, map_zero]

theorem wt_closedS (j k l : Fin (1 + 1)) :
    gaussCompletionPderiv K 1 l (threePointMomentSum K j k) = gaussCompletionPderiv K 1 k (threePointMomentSum K j l) := by
  rw [← partialDerivationBase_apply, ← partialDerivationBase_apply, threePointMomentSum, threePointMomentSum,
    deriv_moment_sum_eq_neg (partialDerivationBase K 1) (gaussCompletionConst K 1) (gaussCompletionVar K 1) partialDerivationBase_κ partialDerivationBase_th _ ℓ_ne,
    deriv_moment_sum_eq_neg (partialDerivationBase K 1) (gaussCompletionConst K 1) (gaussCompletionVar K 1) partialDerivationBase_κ partialDerivationBase_th _ ℓ_ne]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show threeExamplePoints K c l * threeExamplePoints K c j * threeExamplePoints K c k =
    threeExamplePoints K c k * threeExamplePoints K c j * threeExamplePoints K c l by ring]

theorem exists_formCoeffData_ne_zero (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K 1) HH] [FiniteDimensional (GaussCompletion K 1) HH]
    [IsGalois (GaussCompletion K 1) HH] :
    ∃ (D' : Fin (1 + 1) → Derivation ℤ HH HH) (m : Unit → K)
      (E : Unit → Fin (1 + 1) → Fin (1 + 1) → HH) (yv : Unit → Fin (1 + 1) → HH) (ρ : Unit → HH)
      (x : Fin 3 → Fin (1 + 1) → K),
      formCoeffData K 1 HH D' m E yv ρ x ∧ (∃ j k, E () j k ≠ 0) ∧ m () ≠ 0 := by
  choose D' hD' using fun j => partialsExtendToGalois_var (K := K) (d := 1) HH j
  refine ⟨D', fun _ => 1, fun _ j k => algebraMap _ HH (threePointMomentSum K j k),
    fun _ j => algebraMap _ HH (threePointHyperplaneVector K j), fun _ => algebraMap _ HH (threePointMomentSum K 0 0),
    threeExamplePoints K, ⟨hD', ?_, ?_, threeExamplePoints_ne, ?_⟩, ⟨0, 0, (map_ne_zero _).mpr threePointMomentSum_ne_zero⟩, one_ne_zero⟩
  · intro _
    refine Or.inr ⟨(map_ne_zero _).mpr threePointMomentSum_ne_zero, ?_, ?_, wt_θv HH, ?_, ?_⟩
    · intro j k
      rw [← map_mul, ← map_mul, threePointMomentSum_eq]
    · intro j
      exact (map_ne_zero _).mpr (threePointHyperplaneVector_ne j)
    · intro j k l
      rw [hD', hD', wt_closedS]
    · intro j k l
      exact wt_prop_div HH D' hD' j k l 0
  · intro σ
    exact ⟨Equiv.refl _, fun _ => ⟨rfl, fun j k => σ.commutes _⟩⟩
  · intro j k
    rw [Fintype.sum_unique, map_one, one_mul]
    rfl

theorem formCoeffDataNonzeroExample_check : formCoeffDataNonzeroExample = type_of% @exists_formCoeffData_ne_zero := rfl

theorem exists_formCoeffData_opposite_forms (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (hK : isDiscretelyValuedNorm K) (HH : Type) [Field HH]
    [Algebra (GaussCompletion K 1) HH] [FiniteDimensional (GaussCompletion K 1) HH]
    [IsGalois (GaussCompletion K 1) HH] :
    ∃ (D' : Fin (1 + 1) → Derivation ℤ HH HH) (m : Fin 2 → K)
      (E : Fin 2 → Fin (1 + 1) → Fin (1 + 1) → HH) (yv : Fin 2 → Fin (1 + 1) → HH)
      (ρ : Fin 2 → HH) (x : Fin 0 → Fin (1 + 1) → K),
      formCoeffData K 1 HH D' m E yv ρ x ∧ (∃ j k, E 0 j k ≠ 0) ∧ (∀ j k, E 1 j k = - E 0 j k) ∧
      ∀ i, m i ≠ 0 := by
  choose D' hD' using fun j => partialsExtendToGalois_var (K := K) (d := 1) HH j
  refine ⟨D', fun _ => 1,
    fun i j k => if i = 0 then algebraMap _ HH (threePointMomentSum K j k) else - algebraMap _ HH (threePointMomentSum K j k),
    fun _ j => algebraMap _ HH (threePointHyperplaneVector K j),
    fun i => if i = 0 then algebraMap _ HH (threePointMomentSum K 0 0) else - algebraMap _ HH (threePointMomentSum K 0 0),
    Fin.elim0, ⟨hD', ?_, ?_, fun c => Fin.elim0 c, ?_⟩, ⟨0, 0, ?_⟩, ?_, fun _ => one_ne_zero⟩
  · intro i
    have hm : algebraMap _ HH (threePointMomentSum K 0 0) ≠ 0 := (map_ne_zero _).mpr threePointMomentSum_ne_zero
    have hS : ∀ j k, algebraMap _ HH (threePointMomentSum K j k) = algebraMap _ HH (threePointMomentSum K 0 0) *
        algebraMap _ HH (threePointHyperplaneVector K j) * algebraMap _ HH (threePointHyperplaneVector K k) := fun j k => by
      rw [← map_mul, ← map_mul, threePointMomentSum_eq]
    refine Or.inr ⟨?_, ?_, ?_, wt_θv HH, ?_, ?_⟩
    · fin_cases i
      · simpa using hm
      · simpa using hm
    · intro j k
      fin_cases i
      · simpa using hS j k
      · simp only [Fin.mk_one, one_ne_zero, if_false, hS j k]
        ring
    · intro j
      exact (map_ne_zero _).mpr (threePointHyperplaneVector_ne j)
    · intro j k l
      fin_cases i
      · simp only [Fin.zero_eta, if_true]
        rw [hD', hD', wt_closedS]
      · simp only [Fin.mk_one, one_ne_zero, if_false]
        rw [map_neg, map_neg, hD', hD', wt_closedS]
    · intro j k l
      exact wt_prop_div HH D' hD' j k l 0
  · intro σ
    refine ⟨Equiv.refl _, fun i => ⟨rfl, fun j k => ?_⟩⟩
    by_cases hi : i = 0 <;> simp [hi]
  · intro j k
    simp [Fin.sum_univ_two]
  · simpa using threePointMomentSum_ne_zero (K := K)
  · intro j k
    simp

theorem oppositeFormsExample_check : oppositeFormsExample = type_of% @exists_formCoeffData_opposite_forms := rfl

end AbsoluteGrothendieck.ResiduesAndForms.C.VisiblePoints₂
