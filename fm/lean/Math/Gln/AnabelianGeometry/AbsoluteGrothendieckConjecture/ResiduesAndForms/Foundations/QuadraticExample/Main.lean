import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.QuadraticExample.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.QuadraticExample.Closedness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ResiduesAndForms.Foundations.QuadraticExample.Irrationality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveAndResidues.Example

namespace AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample

noncomputable section

open Polynomial

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K]

instance charZeroGaussCompletionTwo : CharZero (GaussCompletion K 2) :=
  charZero_of_injective_ringHom (gaussCompletionConst K 2).injective

theorem ne_of_D (j : Fin (2 + 1)) (z : GaussCompletion K 2) (h : partialDerivationBase K 2 j z ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact h (map_zero _)

theorem gaussCompletionVar_two_ne_zero (i : Fin (2 + 1)) : gaussCompletionVar K 2 i ≠ 0 :=
  ne_of_D i _ (by rw [partialDerivationBase_th, if_pos rfl]; exact one_ne_zero)

theorem gaussCompletion_quadratic_natCast_ne_zero (n : ℕ) :
    gaussCompletionVar K 2 0 + gaussCompletionVar K 2 1 * (n : GaussCompletion K 2) + gaussCompletionVar K 2 2 * (n : GaussCompletion K 2) ^ 2
      ≠ 0 :=
  ne_of_D 0 _ (by
    simp [Derivation.leibniz, Derivation.leibniz_pow, partialDerivationBase_th, Derivation.map_natCast])

theorem gaussCompletionVar_discriminant_ne_zero :
    gaussCompletionVar K 2 1 ^ 2 - 4 * gaussCompletionVar K 2 0 * gaussCompletionVar K 2 2 ≠ 0 := by
  have h2 := gaussCompletionVar_two_ne_zero (K := K) 2
  refine ne_of_D 0 _ ?_
  simp [Derivation.leibniz, Derivation.leibniz_pow, partialDerivationBase_th, h2]

def fourConicPoints (K : Type) [Field K] : Fin 4 → Fin (2 + 1) → K :=
  fun c j => (![-1, 3, -3, 1] : Fin 4 → K) c * (![1, 2, 3, 4] : Fin 4 → K) c ^ (j : ℕ)

theorem residue_theorem_quadratic_denominator_sum {E : Type*} [Field E] (r s T2 : E) (hT2 : T2 ≠ 0) (hrs : r - s ≠ 0)
    (hr : quarticOneToFour r ≠ 0) (hs : quarticOneToFour s ≠ 0) (m : ℕ) (hm : m ≤ 4) :
    multiplierFun (-(T2 * (r + s))) T2 r * r ^ m + multiplierFun (-(T2 * (r + s))) T2 s * s ^ m =
      ∑ c : Fin 4, (![-1, 3, -3, 1] : Fin 4 → E) c * (![1, 2, 3, 4] : Fin 4 → E) c ^ m /
        (T2 * ((![1, 2, 3, 4] : Fin 4 → E) c - r) * ((![1, 2, 3, 4] : Fin 4 → E) c - s)) := by
  rw [Fin.sum_univ_four]
  exact residue_theorem_quadratic_denominator r s T2 hT2 hrs hr hs m hm

section IrrationalPointsData

variable (HH : Type) [Field HH] [Algebra (GaussCompletion K 2) HH]

def visibleConicPoints (r s : HH) : Fin 2 → Fin (2 + 1) → HH := fun y j => (![r, s] : Fin 2 → HH) y ^ (j : ℕ)

def visiblePointMultipliers (r s : HH) : Fin 2 → HH := fun y =>
  multiplierFun (extensionVar K 2 HH 1) (extensionVar K 2 HH 2) ((![r, s] : Fin 2 → HH) y)

theorem four_point_sum_eq_partial_fractions (r s : HH) (hT0 : extensionVar K 2 HH 0 = extensionVar K 2 HH 2 * r * s)
    (hT1 : extensionVar K 2 HH 1 = -(extensionVar K 2 HH 2 * (r + s))) (j k : Fin (2 + 1)) :
    algebraMap (GaussCompletion K 2) HH (∑ c, gaussCompletionConst K 2 (fourConicPoints K c j * fourConicPoints K c k) /
      ∑ l, gaussCompletionConst K 2 (fourConicPoints K c l) * gaussCompletionVar K 2 l) =
    ∑ c : Fin 4, (![-1, 3, -3, 1] : Fin 4 → HH) c * (![1, 2, 3, 4] : Fin 4 → HH) c ^ ((j : ℕ) + k) /
        (extensionVar K 2 HH 2 * ((![1, 2, 3, 4] : Fin 4 → HH) c - r) *
          ((![1, 2, 3, 4] : Fin 4 → HH) c - s)) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hφa : ∀ c, algebraMap (GaussCompletion K 2) HH (gaussCompletionConst K 2 ((![-1, 3, -3, 1] : Fin 4 → K) c)) =
      (![-1, 3, -3, 1] : Fin 4 → HH) c := by
    intro c; fin_cases c <;> simp <;> rw [map_ofNat, map_ofNat]
  have hφt : ∀ c, algebraMap (GaussCompletion K 2) HH (gaussCompletionConst K 2 ((![1, 2, 3, 4] : Fin 4 → K) c)) =
      (![1, 2, 3, 4] : Fin 4 → HH) c := by
    intro c; fin_cases c <;> simp <;> rw [map_ofNat, map_ofNat]
  have ha : (![-1, 3, -3, 1] : Fin 4 → HH) c ≠ 0 := by
    have : CharZero HH := charZero_of_injective_ringHom (algebraMap (GaussCompletion K 2) HH).injective
    fin_cases c <;> simp
  rw [map_div₀, map_sum, Fin.sum_univ_three]
  simp only [fourConicPoints, map_mul, map_pow, hφa, hφt]
  rw [← extensionVar, ← extensionVar, ← extensionVar, hT0, hT1]
  generalize (![-1, 3, -3, 1] : Fin 4 → HH) c = a at ha ⊢
  generalize (![1, 2, 3, 4] : Fin 4 → HH) c = t
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, mul_one]
  rw [show a * t ^ (j : ℕ) * (a * t ^ (k : ℕ)) = a * (a * t ^ ((j : ℕ) + k)) by ring,
    show a * (extensionVar K 2 HH 2 * r * s) + a * t * -(extensionVar K 2 HH 2 * (r + s)) +
      a * t ^ 2 * extensionVar K 2 HH 2 =
      a * (extensionVar K 2 HH 2 * (t - r) * (t - s)) by ring, mul_div_mul_left _ _ ha]

end IrrationalPointsData

section IrrationalPointsExistence

variable (HH : Type) [Field HH] [Algebra (GaussCompletion K 2) HH]

theorem generic_quadratic_coeff_ne_zero (i : Fin (2 + 1)) : extensionVar K 2 HH i ≠ 0 :=
  (_root_.map_ne_zero _).mpr (gaussCompletionVar_two_ne_zero i)

theorem generic_quadratic_root_ne_natCast (z : HH)
    (hz : extensionVar K 2 HH 0 + extensionVar K 2 HH 1 * z + extensionVar K 2 HH 2 * z ^ 2 = 0) (n : ℕ) :
    z ≠ n := by
  rintro rfl
  apply gaussCompletion_quadratic_natCast_ne_zero (K := K) n
  apply (algebraMap (GaussCompletion K 2) HH).injective
  simp only [extensionVar] at hz
  simpa using hz

theorem quarticOneToFour_ne (z : HH)
    (hz : extensionVar K 2 HH 0 + extensionVar K 2 HH 1 * z + extensionVar K 2 HH 2 * z ^ 2 = 0) :
    quarticOneToFour z ≠ 0 := by
  have h1 := generic_quadratic_root_ne_natCast HH z hz 1
  have h2 := generic_quadratic_root_ne_natCast HH z hz 2
  have h3 := generic_quadratic_root_ne_natCast HH z hz 3
  have h4 := generic_quadratic_root_ne_natCast HH z hz 4
  simp only [Nat.cast_one, Nat.cast_ofNat] at h1 h2 h3 h4
  unfold quarticOneToFour
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h2))
    (sub_ne_zero.mpr h3)) (sub_ne_zero.mpr h4)

theorem generic_quadratic_root_ne_zero (z : HH)
    (hz : extensionVar K 2 HH 0 + extensionVar K 2 HH 1 * z + extensionVar K 2 HH 2 * z ^ 2 = 0) : z ≠ 0 := by
  simpa using generic_quadratic_root_ne_natCast HH z hz 0

theorem quadratic_root_not_mem_range_ratFunc (z : HH)
    (hz : extensionVar K 2 HH 0 + extensionVar K 2 HH 1 * z + extensionVar K 2 HH 2 * z ^ 2 = 0) :
    z ∉ Set.range fun f : MvRationalFunctionField K 2 => algebraMap (GaussCompletion K 2) HH (toGaussCompletion K 2 f) := by
  rintro ⟨f, rfl⟩
  apply generic_quadratic_no_root_fractionRing f
  apply (toGaussCompletion K 2).injective
  apply (algebraMap (GaussCompletion K 2) HH).injective
  simp only [extensionVar, gaussCompletionVar] at hz
  simpa using hz

theorem visibleConicPoints_hypotheses (D' : Fin (2 + 1) → Derivation ℤ HH HH)
    (hD' : ∀ j f, D' j (algebraMap (GaussCompletion K 2) HH f) =
      algebraMap (GaussCompletion K 2) HH (gaussCompletionPderiv K 2 j f)) (r s : HH)
    (hr : extensionVar K 2 HH 0 + extensionVar K 2 HH 1 * r + extensionVar K 2 HH 2 * r ^ 2 = 0)
    (hT1 : extensionVar K 2 HH 1 = -(extensionVar K 2 HH 2 * (r + s))) :
    isHyperplaneMomentData K 2 HH D' (visibleConicPoints HH r s) (visiblePointMultipliers (K := K) HH r s) (fourConicPoints K) ∧
      ∀ y, visibleConicPoints HH r s y 1 ∉
        Set.range fun f : MvRationalFunctionField K 2 => algebraMap (GaussCompletion K 2) HH (toGaussCompletion K 2 f) := by
  set T := extensionVar K 2 HH with hTdef
  have hT2 : T 2 ≠ 0 := generic_quadratic_coeff_ne_zero HH 2
  have hT0 : T 0 = T 2 * r * s := by linear_combination hr - r * hT1
  have hs : T 0 + T 1 * s + T 2 * s ^ 2 = 0 := by rw [hT0, hT1]; ring
  have hdisc : quadraticDeriv (T 1) (T 2) r ^ 2 =
      algebraMap (GaussCompletion K 2) HH (gaussCompletionVar K 2 1 ^ 2 - 4 * gaussCompletionVar K 2 0 * gaussCompletionVar K 2 2) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat]
    unfold quadraticDeriv
    rw [← extensionVar, ← extensionVar, ← extensionVar]
    linear_combination (4 * T 2) * hr
  have hgr : quadraticDeriv (T 1) (T 2) r ≠ 0 := by
    intro h
    apply gaussCompletionVar_discriminant_ne_zero (K := K)
    apply (algebraMap (GaussCompletion K 2) HH).injective
    rw [← hdisc, h, map_zero]
    ring
  have hgs : quadraticDeriv (T 1) (T 2) s ≠ 0 := by
    have : quadraticDeriv (T 1) (T 2) s = -quadraticDeriv (T 1) (T 2) r := by
      unfold quadraticDeriv; linear_combination 2 * hT1
    rw [this]; exact neg_ne_zero.mpr hgr
  have hrs : r - s ≠ 0 := by
    intro h
    apply hgr
    unfold quadraticDeriv
    rw [hT1]
    linear_combination (T 2) * h
  have hDT : ∀ j l, D' j (T l) = if l = j then 1 else 0 := by
    intro j l
    rw [hTdef, extensionVar, hD', gaussCompletionPderiv_th]
    split_ifs <;> simp
  have hroot : ∀ y, T 0 + T 1 * (![r, s] : Fin 2 → HH) y + T 2 * (![r, s] : Fin 2 → HH) y ^ 2 = 0 := by
    intro y; fin_cases y
    · exact hr
    · exact hs
  have hg : ∀ y, quadraticDeriv (T 1) (T 2) ((![r, s] : Fin 2 → HH) y) ≠ 0 := by
    intro y; fin_cases y
    · exact hgr
    · exact hgs
  have hP : ∀ y, quarticOneToFour ((![r, s] : Fin 2 → HH) y) ≠ 0 := fun y => quarticOneToFour_ne HH _ (hroot y)
  have hz : ∀ y, (![r, s] : Fin 2 → HH) y ≠ 0 := fun y => generic_quadratic_root_ne_zero HH _ (hroot y)
  have hcz : CharZero HH := charZero_of_injective_ringHom (algebraMap (GaussCompletion K 2) HH).injective
  refine ⟨⟨hD', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  ·
    intro a b h
    have h1 := congrFun h 1
    simp only [visibleConicPoints, Fin.val_one, pow_one] at h1
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd (sub_eq_zero.mpr h1) hrs
    · exact absurd (sub_eq_zero.mpr h1.symm) hrs
    · rfl
  · intro y; simp [visibleConicPoints]
  · intro y j; exact pow_ne_zero _ (hz y)
  · intro y
    unfold visiblePointMultipliers multiplierFun
    exact div_ne_zero (neg_ne_zero.mpr (by norm_num)) (mul_ne_zero (hP y) (hg y))
  ·
    intro σ
    have hσT : ∀ l, σ (T l) = T l := fun l => σ.commutes _
    have hσMf : ∀ z, σ (multiplierFun (T 1) (T 2) z) = multiplierFun (T 1) (T 2) (σ z) := by
      intro z
      simp only [multiplierFun, quarticOneToFour, quadraticDeriv, map_div₀, map_mul, map_sub, map_neg, map_add,
        map_ofNat, map_one, hσT]
    have hσr : T 0 + T 1 * σ r + T 2 * σ r ^ 2 = 0 := by
      have := congrArg σ hr
      simpa only [map_add, map_mul, map_pow, hσT, map_zero] using this
    have hσsum : σ r + σ s = r + s := by
      have := congrArg σ hT1
      simp only [map_neg, map_mul, map_add, hσT] at this
      have h2 : T 2 * ((σ r + σ s) - (r + s)) = 0 := by linear_combination this - hT1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hT2)
    have hcases : (σ r - r) * (σ r - s) = 0 := by
      have : T 2 * ((σ r - r) * (σ r - s)) = 0 := by
        rw [hT0, hT1] at hσr; linear_combination hσr
      exact (mul_eq_zero.mp this).resolve_left hT2
    have key : ∀ π : Equiv.Perm (Fin 2),
        (∀ y, σ ((![r, s] : Fin 2 → HH) y) = (![r, s] : Fin 2 → HH) (π y)) →
        ∃ π : Equiv.Perm (Fin 2), ∀ y, (∀ j, σ (visibleConicPoints HH r s y j) = visibleConicPoints HH r s (π y) j) ∧
          σ (visiblePointMultipliers (K := K) HH r s y) = visiblePointMultipliers (K := K) HH r s (π y) := by
      intro π hπ
      refine ⟨π, fun y => ⟨fun j => ?_, ?_⟩⟩
      · simp only [visibleConicPoints, map_pow, hπ]
      · simp only [visiblePointMultipliers, ← hTdef, hσMf, hπ]
    rcases mul_eq_zero.mp hcases with h | h
    · have e1 : σ r = r := sub_eq_zero.mp h
      have e2 : σ s = s := by linear_combination hσsum - e1
      refine key (Equiv.refl _) fun y => ?_
      fin_cases y
      · simpa using e1
      · simpa using e2
    · have e1 : σ r = s := sub_eq_zero.mp h
      have e2 : σ s = r := by linear_combination hσsum - e1
      refine key (Equiv.swap 0 1) fun y => ?_
      fin_cases y
      · simpa using e1
      · simpa using e2
  · intro y i k
    exact derivation_multiplierFun_mul_pow_symm D' T hDT _ (hroot y) (hg y) (hP y) i k
  · intro y i j k
    exact derivation_root_pow_mul_pow_symm D' T hDT _ (hroot y) (hg y) i j k
  · intro c j
    fin_cases c <;> fin_cases j <;> simp [fourConicPoints]
  ·
    intro j k
    rw [four_point_sum_eq_partial_fractions HH r s hT0 hT1 j k, Fin.sum_univ_two, ← residue_theorem_quadratic_denominator_sum r s (T 2) hT2 hrs
      (hP 0) (hP 1) ((j : ℕ) + k) (by omega)]
    simp only [visiblePointMultipliers, visibleConicPoints, ← hTdef, hT1, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_add]
    ring
  · intro y
    fin_cases y
    · simpa [visibleConicPoints, Fin.sum_univ_three, ← hTdef] using hr
    · simpa [visibleConicPoints, Fin.sum_univ_three, ← hTdef] using hs
  · intro y; fin_cases y
    · simpa [visibleConicPoints] using quadratic_root_not_mem_range_ratFunc HH r hr
    · simpa [visibleConicPoints] using quadratic_root_not_mem_range_ratFunc HH s hs

end IrrationalPointsExistence

theorem irrationalVisiblePointsWitness_thm : existsIrrationalVisiblePoints := by
  intro K _ _ _ _ _
  let q : (GaussCompletion K 2)[X] :=
    C (gaussCompletionVar K 2 2) * X ^ 2 + C (gaussCompletionVar K 2 1) * X + C (gaussCompletionVar K 2 0)
  have hdeg : (q.map (algebraMap (GaussCompletion K 2) q.SplittingField)).degree ≠ 0 := by
    rw [degree_map, degree_quadratic (gaussCompletionVar_two_ne_zero 2)]
    decide
  have hr := eval_rootOfSplits (SplittingField.splits q) hdeg
  set r := rootOfSplits (SplittingField.splits q) hdeg
  have : IsGalois (GaussCompletion K 2) q.SplittingField := ⟨⟩
  choose D' hD' using fun j => partialsExtendToGalois_var (K := K) (d := 2) q.SplittingField j
  have hr' : extensionVar K 2 q.SplittingField 0 + extensionVar K 2 q.SplittingField 1 * r +
      extensionVar K 2 q.SplittingField 2 * r ^ 2 = 0 := by
    simp only [q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_C, map_X,
      eval_add, eval_mul, eval_pow, eval_C, eval_X] at hr
    simp only [extensionVar]
    linear_combination hr
  have hT2 := generic_quadratic_coeff_ne_zero (K := K) q.SplittingField 2
  have hT1 : extensionVar K 2 q.SplittingField 1 = -(extensionVar K 2 q.SplittingField 2 *
      (r + (-(extensionVar K 2 q.SplittingField 1 / extensionVar K 2 q.SplittingField 2) - r))) := by
    field_simp
    ring
  exact ⟨q.SplittingField, inferInstance, inferInstance, inferInstance, inferInstance, D', _, _,
    fourConicPoints K, visibleConicPoints_hypotheses q.SplittingField D' hD' r _ hr' hT1⟩

end

end AbsoluteGrothendieck.ResiduesAndForms.C.QuadraticExample
