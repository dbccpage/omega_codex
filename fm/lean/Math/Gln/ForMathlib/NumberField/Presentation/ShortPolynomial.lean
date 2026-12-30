import Gln.ForMathlib.CommutativeAlgebra.WeightedNorm
import Gln.ForMathlib.NumberField.Approximation.IntegralScaling
import Gln.ForMathlib.NumberField.House.Ball
import Gln.ForMathlib.Compatibility02.LemmasPart03
later_mathlib

open NumberField Module Finset MvPolynomial Pointwise

noncomputable section

namespace WittVanishing

variable {F : Type} [Field F] [NumberField F]

variable (F) in
structure BoundsDegreeDiscr (X : ℝ) : Prop where
  field_le : Real.exp (2 * logDegreeRootDiscr F) ≤ X

namespace BoundsDegreeDiscr

variable {X : ℝ} (h : BoundsDegreeDiscr F X)
include h

theorem mono {Y : ℝ} (le : X ≤ Y) : BoundsDegreeDiscr F Y := ⟨h.field_le.trans le⟩

theorem seven_mul_le : 7 * finrank ℚ F ≤ X :=
  calc (7 * finrank ℚ F : ℝ) ≤ Real.exp 6 * Real.exp (Real.log (finrank ℚ F)) := by
        grw [← Real.add_one_le_exp 6, ← Real.le_exp_log]
        norm_num
    _ ≤ X := by
        grw [← Real.exp_add, ← h.field_le, Real.exp_le_exp]
        linarith [logDegreeRootDiscr.eq_def F, logRootDiscr_nonneg F,
          Real.log_natCast_nonneg (finrank ℚ F)]

theorem seven_le : 7 ≤ X := by
  grw [← h.seven_mul_le, ← Nat.one_le_cast.2 finrank_pos, mul_one]

theorem two_le : 2 ≤ X := by linarith [h.seven_le]

theorem one_le : 1 ≤ X := by linarith [h.seven_le]

theorem coveringConstant_le : Real.exp (logDegreeRootDiscr F) ≤ X :=
  h.field_le.trans' (Real.exp_le_exp.2 (by linarith [one_le_logDegreeRootDiscr F]))

theorem two_mul_finrank_le : 2 * finrank ℚ F ≤ X := by linarith [h.seven_mul_le, h.one_le]

theorem finrank_le : finrank ℚ F ≤ X := by linarith [h.two_mul_finrank_le, h.one_le]

theorem exists_basis_isIntegral_house_le :
    ∃ b : Basis (Fin (finrank ℚ F)) ℚ F, ∀ j, IsIntegral ℤ (b j) ∧ house (b j) ≤ X :=
  (exists_basis_house_le F).imp fun _ hb j => (hb j).imp_right h.coveringConstant_le.trans'

end BoundsDegreeDiscr

structure BoundsHouses (S : Finset (𝓞 F)) (Y : ℝ) : Prop extends BoundsDegreeDiscr F Y where
  house_le : ∀ x ∈ S, house (x : F) ≤ Y
  card_lt : #S + 1 ≤ Y

variable (F) in
abbrev IntegerVarPolynomial : Type := MvPolynomial (𝓞 F) F

instance : Algebra (𝓞 F) (IntegerVarPolynomial F) := AddMonoidAlgebra.algebra

namespace IntegerVarPolynomial

variable {A : Type} [CommRing A] [Algebra A F] {S S' : Finset (𝓞 F)} {Y Y' : ℝ} {j k k' : ℕ}
  {P Q : IntegerVarPolynomial F} {m : 𝓞 F →₀ ℕ} {x : 𝓞 F}

section

omit [NumberField F]

def value : IntegerVarPolynomial F →ₐ[F] F := aeval (↑)

@[simp] theorem value_X (x : 𝓞 F) : value (X x : IntegerVarPolynomial F) = x := aeval_X ..

@[simp] theorem value_C (z : F) : value (C z : IntegerVarPolynomial F) = z := aeval_C ..

def conjValue (σ τ : F →+* ℂ) : IntegerVarPolynomial F →+* ℂ := eval₂Hom τ fun x => σ x

theorem conjValue_self (σ : F →+* ℂ) (P : IntegerVarPolynomial F) : conjValue σ σ P = σ (value P) :=
  (eval₂_comp σ _ P).symm

theorem smul_def (x : 𝓞 F) (P : IntegerVarPolynomial F) :
    x • P = C (x : F) * P := Algebra.smul_def x P

open Classical in
def exponents (S : Finset (𝓞 F)) (k : ℕ) : Finset (𝓞 F →₀ ℕ) :=
  k • insert 0 (S.image (Finsupp.single · 1))

theorem mem_exponents_zero : m ∈ exponents S 0 ↔ m = 0 := by
  classical
  rw [exponents, zero_nsmul, Finset.mem_zero]

theorem mem_exponents_succ : m ∈ exponents S (k + 1) ↔
    m ∈ exponents S k ∨ ∃ m' ∈ exponents S k, ∃ x ∈ S, m = m' + .single x 1 := by
  classical
  simp [exponents, succ_nsmul, Finset.mem_add, and_or_left, exists_or, eq_comm (a := m)]

theorem support_subset_and_degree_le (hm : m ∈ exponents S k) : m.support ⊆ S ∧ m.degree ≤ k := by
  classical
  induction k generalizing m with
  | zero => simp [mem_exponents_zero.1 hm]
  | succ k ih =>
    obtain lower | ⟨m, lower, x, hx, rfl⟩ := mem_exponents_succ.1 hm
    · exact (ih lower).imp_right Nat.le_succ_of_le
    · exact ⟨Finsupp.support_add.trans
        (by simp [insert_subset_iff, ih lower, hx]), by simp [ih lower]⟩

variable (A) in
def ofDegreeLE (S : Finset (𝓞 F)) (k : ℕ) : Submodule A (IntegerVarPolynomial F) :=
  .span A ((monomial · 1) '' exponents S k)

theorem monomial_mem_ofDegreeLE (hm : m ∈ exponents S k) : monomial m 1 ∈ ofDegreeLE A S k :=
  Submodule.subset_span ⟨m, hm, rfl⟩

theorem mem_ofDegreeLE : P ∈ ofDegreeLE A S k ↔
    P.support ⊆ exponents S k ∧ ∀ m, ∃ z : A, algebraMap A F z = P.coeff m := by
  refine ⟨fun hP => ?_, fun ⟨subset, coeff_mem⟩ => ?_⟩
  ·
    have support : P ∈ restrictSupport F (exponents S k) := by
      rw [restrictSupport_eq_span]
      exact Submodule.span_subset_span A F _ hP
    have coeffs : ofDegreeLE A S k ≤ coeffsIn _ 1 := Submodule.span_le.2 <|
      Set.image_subset_iff.2 fun _ _ => monomial_mem_coeffsIn.2 (Submodule.one_le.1 le_rfl)
    exact ⟨support, fun m => Submodule.mem_one.1 (coeffs hP m)⟩
  · choose z hz using coeff_mem
    rw [P.as_sum]
    refine sum_mem fun m hm => ?_
    (unfold MvPolynomial.coeff at *; (rw [← hz, Algebra.algebraMap_eq_smul_one, ← smul_monomial]))
    exact Submodule.smul_mem _ (z m) (monomial_mem_ofDegreeLE (subset hm))

theorem ofDegreeLE_mono (hk : k ≤ k') (hS : S ⊆ S' := by rfl) :
    ofDegreeLE A S k ≤ ofDegreeLE A S' k' := by
  classical
  exact Submodule.span_mono <| Set.image_mono <|
    coe_subset.2 (nsmul_subset_nsmul (by gcongr) (mem_insert_self 0 _) hk)

theorem mem_ofDegreeLE_of_tower (B : Type) [CommRing B] [Algebra A B] [Algebra B F]
    [IsScalarTower A B F] (hP : P ∈ ofDegreeLE A S k) : P ∈ ofDegreeLE B S k :=
  Submodule.span_subset_span A B _ hP

theorem ofDegreeLE_add : ofDegreeLE A S (j + k) = ofDegreeLE A S j * ofDegreeLE A S k := by
  classical
  simp only [ofDegreeLE, Submodule.span_mul_span, exponents, add_nsmul, Finset.coe_add]
  exact congrArg _ (Set.image_image2_distrib (by simp))

instance : SetLike.GradedMonoid (ofDegreeLE A S) where
  one_mem := monomial_mem_ofDegreeLE (mem_exponents_zero.2 rfl)
  mul_mem _ _ _ _ hP hQ := ofDegreeLE_add.ge (Submodule.mul_mem_mul hP hQ)

theorem one_mem_ofDegreeLE : 1 ∈ ofDegreeLE A S k :=
  ofDegreeLE_mono k.zero_le subset_rfl (SetLike.one_mem_graded _)

theorem C_mem_ofDegreeLE (z : F) : C z ∈ ofDegreeLE F S k :=
  C_eq_smul_one (a := z) ▸ Submodule.smul_mem _ z one_mem_ofDegreeLE

theorem X_mem_ofDegreeLE (hx : x ∈ S) : X x ∈ ofDegreeLE A S 1 := monomial_mem_ofDegreeLE <|
  mem_exponents_succ.2 (.inr ⟨0, mem_exponents_zero.2 rfl, x, hx, (zero_add _).symm⟩)

theorem value_mem (hP : P ∈ ofDegreeLE A S k) {R : Subring F} (hA : ∀ z, algebraMap A F z ∈ R)
    (hS : ∀ x ∈ S, ↑x ∈ R) : value P ∈ R := by
  obtain ⟨subset, coeffs⟩ := mem_ofDegreeLE.1 hP
  choose z hz using coeffs
  rw [value, aeval_def, CompatibilityTheory.MvPolynomial.eval₂_eq]
  exact sum_mem fun m hm => mul_mem (hz m ▸ hA _) <| prod_mem fun x hx =>
    pow_mem (hS x ((support_subset_and_degree_le (subset hm)).1 hx)) _

theorem exists_coe_eq_value (hP : P ∈ ofDegreeLE (𝓞 F) S k) : ∃ x : 𝓞 F, x = value P :=
  value_mem hP (R := (algebraMap (𝓞 F) F).range) (by simp) (by simp)

end

theorem card_exponents_le (h : BoundsHouses S Y) (k : ℕ) : #(exponents S k) ≤ Y ^ k := by
  classical
  have card_le : #(exponents S k) ≤ (#S + 1) ^ k := by
    grw [exponents, card_nsmul_le, card_insert_le, card_image_le]
  grw [← h.card_lt]
  exact mod_cast card_le

def houseWeight (m : 𝓞 F →₀ ℕ) : ℝ := Real.exp (m.sum fun x e => e * logHouse x)

theorem one_le_houseWeight (m : 𝓞 F →₀ ℕ) : 1 ≤ houseWeight m :=
  Real.one_le_exp (sum_nonneg fun x _ ↦ mul_nonneg (Nat.cast_nonneg _) (logHouse_nonneg x))

theorem houseWeight_add (m m' : 𝓞 F →₀ ℕ) :
    houseWeight (m + m') = houseWeight m * houseWeight m' := by
  simp [houseWeight, Finsupp.sum_add_index', add_mul, Real.exp_add]

def houseNorm : RingSeminorm (IntegerVarPolynomial F) :=
  let _ := SeminormedRing.induced F _ (canonicalEmbedding F)
  (normRingSeminorm F).weighted houseWeight (fun m ↦ zero_le_one.trans (one_le_houseWeight m))
    fun m m' ↦ (houseWeight_add m m').le

theorem norm_apply (P : IntegerVarPolynomial F) :
    houseNorm P = ∑ m ∈ P.support, house (P.coeff m) * houseWeight m := rfl

theorem norm_monomial (m : 𝓞 F →₀ ℕ) (z : F) :
    houseNorm (monomial m z) = house z * houseWeight m := by
  unfold houseNorm
  exact RingSeminorm.weighted_single ..

theorem houseNorm_C (z : F) : houseNorm (C z) = house z := by
  simpa [houseWeight] using norm_monomial 0 z

theorem houseNorm_smul_le (z : A) (P : IntegerVarPolynomial F) :
    houseNorm (z • P) ≤ house (algebraMap A F z) * houseNorm P := by
  grw [Algebra.smul_def, map_mul_le_mul, MvPolynomial.algebraMap_apply, houseNorm_C]

theorem norm_conjValue_le (σ τ : F →+* ℂ) (P : IntegerVarPolynomial F) :
    ‖conjValue σ τ P‖ ≤ houseNorm P := by
  rw [conjValue, coe_eval₂Hom, eval₂_eq, norm_apply]
  refine norm_sum_le_of_le _ fun m _ => norm_mul_le_of_le (norm_embedding_le_house ..) ?_
  rw [norm_prod, houseWeight, Finsupp.sum, Real.exp_sum]
  gcongr with x
  grw [norm_pow, Real.exp_nat_mul, (norm_embedding_le_house _ σ).trans (house_le_exp_logHouse x)]

variable (A) in
structure IsShort (S : Finset (𝓞 F)) (Y : ℝ) (k : ℕ) (P : IntegerVarPolynomial F) : Prop where
  mem : P ∈ ofDegreeLE A S k
  norm_le : houseNorm P ≤ Y ^ k

theorem isShort_one : IsShort A S Y 0 1 :=
  ⟨one_mem_ofDegreeLE, by simpa [house] using (houseNorm_C (1 : F)).le⟩

theorem isShort_X (hY : 1 ≤ Y) (hx : x ∈ S) (house_le : house (x : F) ≤ Y) :
    IsShort A S Y 1 (X x) :=
  ⟨X_mem_ofDegreeLE hx,
    by simpa [X, norm_monomial, houseWeight, exp_logHouse, hY, house] using house_le⟩

namespace IsShort

theorem mono (h : IsShort A S Y k P) (hY : 1 ≤ Y) (hk : k ≤ k' := by omega) (hS : S ⊆ S' := by rfl)
    (le : Y ≤ Y' := by rfl) : IsShort A S' Y' k' P :=
  ⟨ofDegreeLE_mono hk hS h.mem, by grw [h.norm_le, pow_le_pow_right₀ hY hk, le]⟩

theorem pow_nonneg (h : IsShort A S Y k P) : 0 ≤ Y ^ k := (apply_nonneg ..).trans h.norm_le

theorem mul (h : IsShort A S Y k P) (h' : IsShort A S Y k' Q) : IsShort A S Y (k + k') (P * Q) :=
  have := h.pow_nonneg
  ⟨SetLike.mul_mem_graded h.mem h'.mem, by grw [map_mul_le_mul, h.norm_le, h'.norm_le, pow_add]⟩

theorem smul (h : IsShort A S Y k P) {z : A} (hz : house (algebraMap A F z) ≤ Y ^ j) :
    IsShort A S Y (j + k) (z • P) :=
  have := (house_nonneg _).trans hz
  ⟨ofDegreeLE_mono (by omega) subset_rfl (Submodule.smul_mem _ z h.mem),
    by grw [houseNorm_smul_le, hz, h.norm_le, pow_add]⟩

theorem sum {α : Type*} {I : Finset α} {p : α → IntegerVarPolynomial F} (hY : 0 ≤ Y)
    (card_le : #I ≤ Y ^ j)
    (h : ∀ i ∈ I, IsShort A S Y k (p i)) : IsShort A S Y (j + k) (∑ i ∈ I, p i) where
  mem := ofDegreeLE_mono (by omega) subset_rfl (sum_mem fun i hi => (h i hi).mem)
  norm_le := by
    grw [GeneralLemmas.map_sum_le_sum, sum_le_card_nsmul _ _ _ fun i hi => (h i hi).norm_le, nsmul_eq_mul,
      card_le, pow_add]

theorem sub (hY : 2 ≤ Y) (h : IsShort A S Y k P) (h' : IsShort A S Y k Q) :
    IsShort A S Y (k + 1) (P - Q) :=
  ⟨ofDegreeLE_mono k.le_succ subset_rfl (sub_mem h.mem h'.mem),
    by grw [map_sub_le_add, h.norm_le, h'.norm_le, ← mul_two, pow_succ, hY]⟩

theorem prod {α : Type*} {I : Finset α} {p : α → IntegerVarPolynomial F}
    (h : ∀ i ∈ I, IsShort A S Y k (p i)) :
    IsShort A S Y (#I * k) (∏ i ∈ I, p i) := by
  induction I using Finset.cons_induction with
  | empty => simpa using isShort_one
  | cons i I hi ih =>
    rw [forall_mem_cons] at h
    simpa [add_mul, add_comm] using h.1.mul (ih h.2)

theorem pow (h : IsShort A S Y k P) (j : ℕ) : IsShort A S Y (j * k) (P ^ j) := by
  simpa using prod (I := range j) fun _ _ => h

theorem house_value_le (h : IsShort A S Y k P) : house (value P) ≤ Y ^ k :=
  house_le_iff_forall_embedding.2 fun σ => by grw [← conjValue_self, norm_conjValue_le, h.norm_le]

end IsShort

theorem isShort_C {z : A} (hz : house (algebraMap A F z) ≤ Y ^ k) :
    IsShort A S Y k (C (algebraMap A F z)) := by
  simpa [Algebra.smul_def] using isShort_one.smul hz

theorem isShort_map_monomial (hY : 1 ≤ Y) {φ : IntegerVarPolynomial F →ₐ[F] IntegerVarPolynomial F}
    (hφ : ∀ x ∈ S, IsShort A S Y j (φ (X x))) (hm : m ∈ exponents S k) :
    IsShort A S Y (k * j) (φ (monomial m 1)) := by
  induction k generalizing m with
  | zero => simpa [mem_exponents_zero.1 hm] using isShort_one
  | succ k ih =>
    rw [add_one_mul]
    obtain hm | ⟨m, lower, x, hx, rfl⟩ := mem_exponents_succ.1 hm
    · exact (ih hm).mono hY
    · simpa [monomial_add_single] using (ih lower).mul (hφ x hx)

theorem isShort_monomial (h : BoundsHouses S Y) (hm : m ∈ exponents S k) :
    IsShort A S Y k (monomial m 1) := by
  simpa using isShort_map_monomial h.one_le (φ := .id F _)
    (fun x hx => isShort_X h.one_le hx (h.house_le x hx)) hm

theorem isShort_sum_zsmul (h : BoundsDegreeDiscr F Y)
    {p : Fin (2 * finrank ℚ F) → IntegerVarPolynomial F}
    (hp : ∀ i, IsShort A S Y k (p i)) {c : _ → ℤ} (hc : ∀ i, |(c i : ℝ)| ≤ Y ^ j) :
    IsShort A S Y (1 + (j + k)) (∑ i, c i • p i) :=
  .sum (by linarith [h.one_le]) (by simpa using h.two_mul_finrank_le) fun i _ =>
    Int.cast_smul_eq_zsmul A (c i) (p i) ▸ (hp i).smul (by simpa using hc i)

attribute [local instance] Matrix.seminormedAddCommGroup in
theorem exists_value_sum_zsmul_eq_zero (h : BoundsDegreeDiscr F Y)
    {p : Fin (2 * finrank ℚ F) → IntegerVarPolynomial F} (hp : ∀ i, IsShort ℤ S Y k (p i)) :
    ∃ c : _ → ℤ, c ≠ 0 ∧ (∀ i, |(c i : ℝ)| ≤ Y ^ (k + 3)) ∧ value (∑ i, c i • p i) = 0 := by
  have one_le := h.one_le
  have pos : 0 < finrank ℚ F := finrank_pos
  obtain ⟨b, hb⟩ := h.exists_basis_isIntegral_house_le
  choose a ha using fun i => exists_coe_eq_value (mem_ofDegreeLE_of_tower (𝓞 F) (hp i).mem)
  let M : Matrix _ _ ℤ := .of fun j i => Algebra.trace ℤ (𝓞 F) (a i * ⟨b j, (hb j).1⟩)
  have M_eq (j i) : (M j i : ℚ) = Algebra.trace ℚ F (value (p i) * b j) := by
    rw [← ha]
    exact Algebra.coe_trace_int _
  have M_le : ‖M‖ ≤ Y ^ (k + 2) := (Matrix.norm_le_iff (by positivity)).2 fun j i =>
    calc |(M j i : ℝ)| ≤ finrank ℚ F * house (value (p i) * b j) := by
          rw [← Rat.cast_intCast, M_eq]
          exact abs_trace_le_finrank_mul_house _
      _ ≤ Y * (Y ^ k * Y) := by
          have house_nonneg := house_nonneg (b j)
          grw [house_mul_le, (hp i).house_value_le, (hb j).2, h.finrank_le]
      _ = Y ^ (k + 2) := by ring
  obtain ⟨c, hc, relation, norm_le⟩ :=
    Int.Matrix.exists_ne_zero_int_vec_norm_le M (by simpa [two_mul]) (by simpa)
  refine ⟨c, hc, fun i => ?_, b.traceDual.forall_coord_eq_zero_iff.1 fun j => ?_⟩
  · calc |(c i : ℝ)| ≤ ‖c‖ := norm_le_pi_norm c i
      _ ≤ 2 * finrank ℚ F * max 1 ‖M‖ := by simpa [two_mul, pos.ne'] using norm_le
      _ ≤ Y * Y ^ (k + 2) := by grw [h.two_mul_finrank_le, max_le (one_le_pow₀ one_le) M_le]
      _ = Y ^ (k + 3) := by ring
  · calc b.traceDual.coord j (value (∑ i, c i • p i)) = ∑ i, (M j i : ℚ) * c i := by
          simp [M_eq, mul_comm _ (c _ : ℚ), ← zsmul_eq_mul]
      _ = 0 := mod_cast congrFun relation j

end IntegerVarPolynomial

end WittVanishing
