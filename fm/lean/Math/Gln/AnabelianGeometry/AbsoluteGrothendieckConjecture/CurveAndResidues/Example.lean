import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CurveResiduesStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.MomentData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussCompletionMoments.DerivationExtension

open MvPolynomial

noncomputable section

section GenericHyperplaneConjugate

variable {H : Type*} [Field H]

def derivationOfLeibnizRule (D : H → H) (hadd : ∀ x y, D (x + y) = D x + D y)
    (hmul : ∀ x y, D (x * y) = x * D y + y * D x) : Derivation ℤ H H where
  toFun := D
  map_add' := hadd
  map_smul' n x := by
    have h := (AddMonoidHom.mk' D hadd).map_zsmul n x
    simp only [AddMonoidHom.mk'_apply, zsmul_eq_mul] at h
    simp only [Algebra.smul_def, eq_intCast]
    exact h
  map_one_eq_zero' := by
    have h := hmul 1 1
    simp only [one_mul, mul_one] at h
    linear_combination (-1 : H) * h
  leibniz' x y := by
    simpa [smul_eq_mul] using hmul x y

variable {k : Type*} [Field k] {n : ℕ} (D : Fin n → Derivation ℤ H H) (κ : k →+* H)
  (t : Fin n → H) (hκ : ∀ j c, D j (κ c) = 0) (ht : ∀ j i, D j (t i) = if i = j then 1 else 0)
include hκ ht

theorem derivation_linear_form (j : Fin n) (w : Fin n → k) : D j (∑ l, κ (w l) * t l) = κ (w j) := by
  rw [map_sum]
  simp only [Derivation.leibniz, smul_eq_mul, ht, hκ, mul_zero, add_zero, mul_ite,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, if_true]

omit hκ ht in
theorem ne_zero_of_derivation_ne_zero (j : Fin n) (z : H) (h : D j z ≠ 0) : z ≠ 0 := by
  rintro rfl
  exact h (map_zero _)

theorem g_lin_ne (w : Fin n → k) (j : Fin n) (hw : w j ≠ 0) :
    (∑ l, κ (w l) * t l) ≠ 0 := by
  refine ne_zero_of_derivation_ne_zero D j _ ?_
  rw [derivation_linear_form D κ t hκ ht]
  exact (map_ne_zero _).mpr hw

theorem deriv_moment_sum_eq_neg {Γ : Type} [Fintype Γ] (x : Γ → Fin n → k)
    (hx : ∀ c, (∑ l, κ (x c l) * t l) ≠ 0) (i j m : Fin n) :
    D i (∑ c, κ (x c j * x c m) / ∑ l, κ (x c l) * t l) =
      -∑ c, κ (x c i * x c j * x c m) / (∑ l, κ (x c l) * t l) ^ 2 := by
  rw [map_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Derivation.leibniz_div, hκ, derivation_linear_form D κ t hκ ht]
  have := hx c
  simp only [smul_eq_mul, map_mul]
  field_simp
  ring

end GenericHyperplaneConjugate

section ThreePointExample

variable {H : Type*} [Field H] (D : Fin (1 + 1) → Derivation ℤ H H) (t : Fin (1 + 1) → H)
  (ht : ∀ j i, D j (t i) = if i = j then 1 else 0)
include ht

theorem g_prop (h1 : t 1 ≠ 0) (i j m : Fin (1 + 1)) :
    D i ((![1, -(t 0 / t 1)] : Fin (1 + 1) → H) j) * (![1, -(t 0 / t 1)] : Fin (1 + 1) → H) m =
      D m ((![1, -(t 0 / t 1)] : Fin (1 + 1) → H) j) *
        (![1, -(t 0 / t 1)] : Fin (1 + 1) → H) i := by
  have e0 : D 0 (-(t 0 / t 1)) = -(t 1)⁻¹ := by
    rw [map_neg, Derivation.leibniz_div, ht, ht, if_pos rfl, if_neg (by decide)]
    simp only [smul_eq_mul, mul_zero, sub_zero, mul_one]
    field_simp
  have e1 : D 1 (-(t 0 / t 1)) = t 0 / t 1 ^ 2 := by
    rw [map_neg, Derivation.leibniz_div, ht, ht, if_pos rfl, if_neg (by decide)]
    simp only [smul_eq_mul, mul_zero, zero_sub, mul_one, mul_neg, neg_neg]
    field_simp
  fin_cases j
  · simp
  · fin_cases i <;> fin_cases m
    · rfl
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, e0, e1]
      field_simp
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.head_cons, e0, e1]
      field_simp
    · rfl

end ThreePointExample

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharZero K]

def partialDerivationBase (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (d : ℕ)
    (j : Fin (d + 1)) :=
  derivationOfLeibnizRule (H := GaussCompletion K d) (gaussCompletionPderiv K d j) (gaussCompletionPderiv_add j) (gaussCompletionPderiv_mul j)

theorem partialDerivationBase_apply {d : ℕ} (j : Fin (d + 1)) (z : GaussCompletion K d) :
    partialDerivationBase K d j z = gaussCompletionPderiv K d j z := rfl

theorem partialDerivationBase_th {d : ℕ} (j i : Fin (d + 1)) :
    partialDerivationBase K d j (gaussCompletionVar K d i) = if i = j then 1 else 0 := gaussCompletionPderiv_th j i

theorem partialDerivationBase_κ {d : ℕ} (j : Fin (d + 1)) (c : K) : partialDerivationBase K d j (gaussCompletionConst K d c) = 0 :=
  gaussCompletionPderiv_κ j c

def threeExamplePoints (K : Type) [NontriviallyNormedField K] : Fin 3 → Fin (1 + 1) → K :=
  fun c j => if c = 0 then 1 else if c = 1 then (if j = 0 then 1 else -2)
    else (if j = 0 then -2 else 1)

theorem threeExamplePoints_zero_zero : threeExamplePoints K 0 0 = 1 := rfl
theorem threeExamplePoints_zero_one : threeExamplePoints K 0 1 = 1 := rfl
theorem threeExamplePoints_one_zero : threeExamplePoints K 1 0 = 1 := rfl
theorem threeExamplePoints_one_one : threeExamplePoints K 1 1 = -2 := rfl
theorem threeExamplePoints_two_zero : threeExamplePoints K 2 0 = -2 := rfl
theorem threeExamplePoints_two_one : threeExamplePoints K 2 1 = 1 := rfl

theorem threeExamplePoints_ne (c : Fin 3) (j : Fin (1 + 1)) : threeExamplePoints K c j ≠ 0 := by
  fin_cases c <;> fin_cases j <;> simp [threeExamplePoints]

def threePointMomentSum (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] (j k : Fin (1 + 1)) :
    GaussCompletion K 1 :=
  ∑ c, gaussCompletionConst K 1 (threeExamplePoints K c j * threeExamplePoints K c k) /
    ∑ l, gaussCompletionConst K 1 (threeExamplePoints K c l) * gaussCompletionVar K 1 l

def threePointHyperplaneVector (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :
    Fin (1 + 1) → GaussCompletion K 1 :=
  ![1, -(gaussCompletionVar K 1 0 / gaussCompletionVar K 1 1)]

theorem gaussCompletionVar_ne_zero (j : Fin (1 + 1)) : gaussCompletionVar K 1 j ≠ 0 := by
  refine ne_zero_of_derivation_ne_zero (partialDerivationBase K 1) j _ ?_
  rw [partialDerivationBase_th, if_pos rfl]
  exact one_ne_zero

theorem ℓ_ne (c : Fin 3) :
    (∑ l, gaussCompletionConst K 1 (threeExamplePoints K c l) * gaussCompletionVar K 1 l) ≠ 0 :=
  g_lin_ne (partialDerivationBase K 1) (gaussCompletionConst K 1) (gaussCompletionVar K 1) partialDerivationBase_κ partialDerivationBase_th _ 0 (threeExamplePoints_ne c 0)

theorem linear_form_threeExamplePoints_zero : (∑ l, gaussCompletionConst K 1 (threeExamplePoints K 0 l) * gaussCompletionVar K 1 l) =
    gaussCompletionVar K 1 0 + gaussCompletionVar K 1 1 := by
  rw [Fin.sum_univ_two, threeExamplePoints_zero_zero, threeExamplePoints_zero_one, map_one, one_mul, one_mul]

theorem linear_form_threeExamplePoints_one : (∑ l, gaussCompletionConst K 1 (threeExamplePoints K 1 l) * gaussCompletionVar K 1 l) =
    gaussCompletionVar K 1 0 - 2 * gaussCompletionVar K 1 1 := by
  rw [Fin.sum_univ_two, threeExamplePoints_one_zero, threeExamplePoints_one_one, map_one, map_neg, map_ofNat]
  ring

theorem linear_form_threeExamplePoints_two : (∑ l, gaussCompletionConst K 1 (threeExamplePoints K 2 l) * gaussCompletionVar K 1 l) =
    -2 * gaussCompletionVar K 1 0 + gaussCompletionVar K 1 1 := by
  rw [Fin.sum_univ_two, threeExamplePoints_two_zero, threeExamplePoints_two_one, map_one, map_neg, map_ofNat]
  ring

theorem threePointMomentSum_expl (j k : Fin (1 + 1)) : threePointMomentSum K j k =
    gaussCompletionConst K 1 (threeExamplePoints K 0 j * threeExamplePoints K 0 k) / (gaussCompletionVar K 1 0 + gaussCompletionVar K 1 1) +
    gaussCompletionConst K 1 (threeExamplePoints K 1 j * threeExamplePoints K 1 k) / (gaussCompletionVar K 1 0 - 2 * gaussCompletionVar K 1 1) +
    gaussCompletionConst K 1 (threeExamplePoints K 2 j * threeExamplePoints K 2 k) / (-2 * gaussCompletionVar K 1 0 + gaussCompletionVar K 1 1) := by
  rw [threePointMomentSum, Fin.sum_univ_three, linear_form_threeExamplePoints_zero, linear_form_threeExamplePoints_one, linear_form_threeExamplePoints_two]

theorem threePointMomentSum_eq (j k : Fin (1 + 1)) :
    threePointMomentSum K 0 0 * threePointHyperplaneVector K j * threePointHyperplaneVector K k = threePointMomentSum K j k := by
  have h0 := ℓ_ne (K := K) 0
  have h1 := ℓ_ne (K := K) 1
  have h2 := ℓ_ne (K := K) 2
  have ht := gaussCompletionVar_ne_zero (K := K) 1
  rw [linear_form_threeExamplePoints_zero] at h0
  rw [linear_form_threeExamplePoints_one] at h1
  rw [linear_form_threeExamplePoints_two] at h2
  have h1' : gaussCompletionVar K 1 0 - gaussCompletionVar K 1 1 * 2 ≠ 0 := by rwa [mul_comm] at h1
  have h2' : -(gaussCompletionVar K 1 0 * 2) + gaussCompletionVar K 1 1 ≠ 0 := by
    rw [show -(gaussCompletionVar K 1 0 * 2) + gaussCompletionVar K 1 1 = -2 * gaussCompletionVar K 1 0 + gaussCompletionVar K 1 1 by ring]
    exact h2
  rw [threePointMomentSum_expl, threePointMomentSum_expl]
  fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, threePointHyperplaneVector, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, threeExamplePoints_zero_zero, threeExamplePoints_zero_one, threeExamplePoints_one_zero, threeExamplePoints_one_one, threeExamplePoints_two_zero, threeExamplePoints_two_one,
      map_mul, map_one, map_neg, map_ofNat, mul_one, one_mul] <;>
    field_simp <;> ring

theorem threePointMomentSum_ne_zero : threePointMomentSum K 0 0 ≠ 0 := by
  have : CharZero (GaussCompletion K 1) :=
    (RingHom.charZero_iff (gaussCompletionConst K 1).injective).mp inferInstance
  have h0 := ℓ_ne (K := K) 0
  have h1 := ℓ_ne (K := K) 1
  have h2 := ℓ_ne (K := K) 2
  have ht := gaussCompletionVar_ne_zero (K := K) 1
  rw [linear_form_threeExamplePoints_zero] at h0
  rw [linear_form_threeExamplePoints_one] at h1
  rw [linear_form_threeExamplePoints_two] at h2
  have h1' : gaussCompletionVar K 1 0 - gaussCompletionVar K 1 1 * 2 ≠ 0 := by rwa [mul_comm] at h1
  have h2' : -(gaussCompletionVar K 1 0 * 2) + gaussCompletionVar K 1 1 ≠ 0 := by
    rw [show -(gaussCompletionVar K 1 0 * 2) + gaussCompletionVar K 1 1 = -2 * gaussCompletionVar K 1 0 + gaussCompletionVar K 1 1 by ring]
    exact h2
  have e : threePointMomentSum K 0 0 * ((gaussCompletionVar K 1 0 + gaussCompletionVar K 1 1) *
      (gaussCompletionVar K 1 0 - 2 * gaussCompletionVar K 1 1) * (-2 * gaussCompletionVar K 1 0 + gaussCompletionVar K 1 1)) =
      -9 * gaussCompletionVar K 1 1 ^ 2 := by
    rw [threePointMomentSum_expl]
    simp only [threeExamplePoints_zero_zero, threeExamplePoints_one_zero, threeExamplePoints_two_zero, map_mul, map_one, map_neg, map_ofNat]
    field_simp
    ring
  intro hm
  rw [hm, zero_mul] at e
  have h9 : (9 : GaussCompletion K 1) * gaussCompletionVar K 1 1 ^ 2 = 0 := by linear_combination e
  rcases mul_eq_zero.mp h9 with h9 | h9
  · exact (by norm_num : (9 : GaussCompletion K 1) ≠ 0) h9
  · exact ht (pow_eq_zero_iff two_ne_zero |>.mp h9)

theorem threePointHyperplaneVector_ne (j : Fin (1 + 1)) : threePointHyperplaneVector K j ≠ 0 := by
  fin_cases j
  · exact one_ne_zero
  · show -(gaussCompletionVar K 1 0 / gaussCompletionVar K 1 1) ≠ 0
    exact neg_ne_zero.mpr (div_ne_zero (gaussCompletionVar_ne_zero 0) (gaussCompletionVar_ne_zero 1))

theorem threePointMomentSum_mul_vector_closed (i k : Fin (1 + 1)) :
    gaussCompletionPderiv K 1 i (threePointMomentSum K 0 0 * threePointHyperplaneVector K k) = gaussCompletionPderiv K 1 k (threePointMomentSum K 0 0 * threePointHyperplaneVector K i) := by
  have hv0 : threePointHyperplaneVector K 0 = 1 := rfl
  have e : ∀ k, threePointMomentSum K 0 0 * threePointHyperplaneVector K k = threePointMomentSum K 0 k := fun k => by
    rw [← threePointMomentSum_eq 0 k, hv0, mul_one]
  rw [e, e, ← partialDerivationBase_apply, ← partialDerivationBase_apply, threePointMomentSum, threePointMomentSum,
    deriv_moment_sum_eq_neg (partialDerivationBase K 1) (gaussCompletionConst K 1) (gaussCompletionVar K 1) partialDerivationBase_κ partialDerivationBase_th _ ℓ_ne,
    deriv_moment_sum_eq_neg (partialDerivationBase K 1) (gaussCompletionConst K 1) (gaussCompletionVar K 1) partialDerivationBase_κ partialDerivationBase_th _ ℓ_ne]
  congr 1
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [show threeExamplePoints K c i * threeExamplePoints K c 0 * threeExamplePoints K c k =
    threeExamplePoints K c k * threeExamplePoints K c 0 * threeExamplePoints K c i by ring]

theorem pderiv_threePointHyperplaneVector_mul_symm (i j k : Fin (1 + 1)) :
    gaussCompletionPderiv K 1 i (threePointHyperplaneVector K j) * threePointHyperplaneVector K k = gaussCompletionPderiv K 1 k (threePointHyperplaneVector K j) * threePointHyperplaneVector K i :=
  g_prop (partialDerivationBase K 1) (gaussCompletionVar K 1) partialDerivationBase_th (gaussCompletionVar_ne_zero 1) i j k

theorem sum_var_mul_threePointHyperplaneVector : ∑ j, gaussCompletionVar K 1 j * threePointHyperplaneVector K j = 0 := by
  have ht := gaussCompletionVar_ne_zero (K := K) 1
  rw [Fin.sum_univ_two]
  show gaussCompletionVar K 1 0 * 1 + gaussCompletionVar K 1 1 * -(gaussCompletionVar K 1 0 / gaussCompletionVar K 1 1) = 0
  field_simp
  ring

theorem exists_visible_point_example (hK : isDiscretelyValuedNorm K) (HH : Type) [Field HH] [Algebra (GaussCompletion K 1) HH]
    [FiniteDimensional (GaussCompletion K 1) HH] [IsGalois (GaussCompletion K 1) HH] :
    ∃ (D' : Fin (1 + 1) → Derivation ℤ HH HH) (u : Unit → Fin (1 + 1) → HH) (M : Unit → HH)
      (x : Fin 3 → Fin (1 + 1) → K), isHyperplaneMomentData K 1 HH D' u M x := by
  choose D' hD' using fun j => partialsExtendToGalois_var (K := K) (d := 1) HH j
  refine ⟨D', fun _ j => algebraMap _ HH (threePointHyperplaneVector K j), fun _ => algebraMap _ HH (threePointMomentSum K 0 0),
    threeExamplePoints K, hD', fun _ _ _ => Subsingleton.elim _ _, ?_, ?_, ?_, ?_, ?_, ?_, threeExamplePoints_ne, ?_, ?_⟩
  · intro _
    show algebraMap _ HH (1 : GaussCompletion K 1) = 1
    exact map_one _
  · intro _ j
    exact (map_ne_zero _).mpr (threePointHyperplaneVector_ne j)
  · intro _
    exact (map_ne_zero _).mpr threePointMomentSum_ne_zero
  · intro σ
    exact ⟨Equiv.refl _, fun _ => ⟨fun j => σ.commutes _, σ.commutes _⟩⟩
  · intro _ i k
    rw [← map_mul, ← map_mul, hD', hD', threePointMomentSum_mul_vector_closed]
  · intro _ i j k
    rw [hD', hD', ← map_mul, ← map_mul, pderiv_threePointHyperplaneVector_mul_symm]
  · intro j k
    rw [Fintype.sum_unique, ← map_mul, ← map_mul, threePointMomentSum_eq]
    rfl
  · intro _
    simp only [extensionVar, ← map_mul, ← map_sum, sum_var_mul_threePointHyperplaneVector, map_zero]

end
