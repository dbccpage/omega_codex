import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.EigensectionDeterminant.DerivationUniqueness
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.HolomorphicValues.ConvergentSolution

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
open AbsoluteGrothendieck.L0 PowerSeries Filter Topology
noncomputable section

section Alg
variable {CC : Type} [Field CC] [CharZero CC]

def coeffwiseMap (D : CC → CC) (f : PowerSeries CC) : PowerSeries CC := PowerSeries.mk fun n => D (coeff n f)

def coeffsInSubfield₂ (L : Subfield CC) (f : PowerSeries CC) : Prop := ∀ n, coeff n f ∈ L

def isSubfieldDerivation (L : Subfield CC) (D : CC → CC) : Prop :=
  (∀ a ∈ L, D a ∈ L) ∧ (∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b) ∧
    ∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a

variable {L : Subfield CC} {D : CC → CC}

theorem subfieldDerivation_zero (hD : isSubfieldDerivation L D) : D 0 = 0 := by
  have h := hD.2.1 0 L.zero_mem 0 L.zero_mem
  rw [add_zero] at h
  linear_combination -h

theorem subfieldDerivation_one (hD : isSubfieldDerivation L D) : D 1 = 0 := by
  have h := hD.2.2 1 L.one_mem 1 L.one_mem
  rw [mul_one, one_mul] at h
  linear_combination -h

theorem subfieldDerivation_natCast (hD : isSubfieldDerivation L D) (n : ℕ) : D n = 0 := by
  induction n with
  | zero => simpa using subfieldDerivation_zero hD
  | succ n ih =>
    push_cast
    rw [hD.2.1 _ (natCast_mem L n) _ L.one_mem, ih, subfieldDerivation_one hD, add_zero]

theorem subfieldDerivation_inv (hD : isSubfieldDerivation L D) {a : CC} (ha : a ∈ L) (h0 : a ≠ 0) : D a⁻¹ = -(D a / a ^ 2) := by
  have h := hD.2.2 a ha a⁻¹ (L.inv_mem ha)
  rw [mul_inv_cancel₀ h0, subfieldDerivation_one hD] at h
  calc D a⁻¹ = a⁻¹ * (a * D a⁻¹) := by rw [← mul_assoc, inv_mul_cancel₀ h0, one_mul]
    _ = a⁻¹ * (-(a⁻¹ * D a)) := by rw [show a * D a⁻¹ = -(a⁻¹ * D a) by linear_combination -h]
    _ = -(D a / a ^ 2) := by rw [div_eq_mul_inv, pow_two, mul_inv]; ring

theorem subfieldDerivation_inv_natCast (hD : isSubfieldDerivation L D) (n : ℕ) : D (n : CC)⁻¹ = 0 := by
  rcases Nat.eq_zero_or_pos n with h | h
  · rw [h, Nat.cast_zero, inv_zero, subfieldDerivation_zero hD]
  · rw [subfieldDerivation_inv hD (natCast_mem L n) (by exact_mod_cast h.ne'), subfieldDerivation_natCast hD, zero_div, neg_zero]

theorem isSubfieldDerivation_map_sum (hD : isSubfieldDerivation L D) {ι : Type} (s : Finset ι) (u : ι → CC) (hu : ∀ i ∈ s, u i ∈ L) :
    D (∑ i ∈ s, u i) = ∑ i ∈ s, D (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subfieldDerivation_zero hD
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      hD.2.1 _ (hu a (Finset.mem_insert_self a s)) _
        (L.sum_mem fun i hi => hu i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

theorem coeffsInSubfield₂_add {f g : PowerSeries CC} (hf : coeffsInSubfield₂ L f) (hg : coeffsInSubfield₂ L g) : coeffsInSubfield₂ L (f + g) :=
  fun n => by rw [map_add]; exact L.add_mem (hf n) (hg n)

theorem coeffsInSubfield₂_mul {f g : PowerSeries CC} (hf : coeffsInSubfield₂ L f) (hg : coeffsInSubfield₂ L g) : coeffsInSubfield₂ L (f * g) :=
  fun n => by rw [coeff_mul]; exact L.sum_mem fun q _ => L.mul_mem (hf _) (hg _)

theorem coeffsInSubfield₂_C {a : CC} (ha : a ∈ L) : coeffsInSubfield₂ L (C a) := fun n => by
  rw [coeff_C]; split_ifs
  · exact ha
  · exact L.zero_mem

theorem coeffsInSubfield₂_X : coeffsInSubfield₂ L (X : PowerSeries CC) := fun n => by
  rw [coeff_X]; split_ifs
  · exact L.one_mem
  · exact L.zero_mem

theorem coeffsInSubfield_coeffwiseMap (hD : isSubfieldDerivation L D) {f : PowerSeries CC} (hf : coeffsInSubfield₂ L f) : coeffsInSubfield₂ L (coeffwiseMap D f) :=
  fun n => by rw [coeffwiseMap, coeff_mk]; exact hD.1 _ (hf n)

theorem coeffwiseMap_add₂ (hD : isSubfieldDerivation L D) {f g : PowerSeries CC} (hf : coeffsInSubfield₂ L f) (hg : coeffsInSubfield₂ L g) :
    coeffwiseMap D (f + g) = coeffwiseMap D f + coeffwiseMap D g := by
  ext n
  simp only [coeffwiseMap, coeff_mk, map_add]
  exact hD.2.1 _ (hf n) _ (hg n)

theorem coeffwiseMap_mul (hD : isSubfieldDerivation L D) {f g : PowerSeries CC} (hf : coeffsInSubfield₂ L f) (hg : coeffsInSubfield₂ L g) :
    coeffwiseMap D (f * g) = coeffwiseMap D f * g + f * coeffwiseMap D g := by
  ext n
  simp only [coeff_mul, coeffwiseMap, coeff_mk, map_add]
  rw [isSubfieldDerivation_map_sum hD _ _ (fun q _ => L.mul_mem (hf _) (hg _)), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [hD.2.2 _ (hf _) _ (hg _)]
  ring

theorem coeffwiseMap_C₂ (hD : isSubfieldDerivation L D) (a : CC) : coeffwiseMap D (C a) = C (D a) := by
  ext n
  simp only [coeffwiseMap, coeff_mk, coeff_C]
  split_ifs
  · rfl
  · exact subfieldDerivation_zero hD

theorem coeffwiseMap_X_mul (hD : isSubfieldDerivation L D) (f : PowerSeries CC) : coeffwiseMap D (X * f) = X * coeffwiseMap D f := by
  ext n
  cases n with
  | zero => simp only [coeffwiseMap, coeff_mk, coeff_zero_X_mul, subfieldDerivation_zero hD]
  | succ n => simp only [coeffwiseMap, coeff_mk, coeff_succ_X_mul]

theorem coeffwiseMap_der (hD : isSubfieldDerivation L D) {f : PowerSeries CC} (hf : coeffsInSubfield₂ L f) :
    coeffwiseMap D (derivative (R := CC) f) = derivative (R := CC) (coeffwiseMap D f) := by
  ext n
  simp only [coeffwiseMap, coeff_mk, coeff_derivative]
  rw [hD.2.2 _ (hf (n + 1)) _ (L.add_mem (natCast_mem L n) L.one_mem)]
  have h1 : D ((n : CC) + 1) = 0 := by exact_mod_cast subfieldDerivation_natCast hD (n + 1)
  rw [h1]
  ring

theorem algebraMap_one_div_factorial (m : ℕ) : algebraMap ℚ CC (1 / (m.factorial : ℚ)) = ((m.factorial : ℕ) : CC)⁻¹ := by
  rw [map_div₀, map_one, map_natCast, one_div]

end Alg

section Norm
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {L : Subfield CC} {D : CC → CC}

theorem coeffsInSubfield_es {y : CC} (hy : y ∈ L) : coeffsInSubfield₂ L (es y) := fun n => by
  rw [es, coeff_rescale, coeff_exp, algebraMap_one_div_factorial]
  exact L.mul_mem (L.pow_mem hy n) (L.inv_mem (natCast_mem L _))

theorem coeffwiseMap_es (hD : isSubfieldDerivation L D) {y : CC} (hy : y ∈ L) :
    coeffwiseMap D (es y) = X * (C (D y) * es y) := by
  ext n
  simp only [coeffwiseMap, coeff_mk, es, coeff_rescale, coeff_exp, algebraMap_one_div_factorial]
  cases n with
  | zero => simp [subfieldDerivation_one hD]
  | succ m =>
    rw [coeff_succ_X_mul, coeff_C_mul, coeff_rescale, coeff_exp, algebraMap_one_div_factorial,
      hD.2.2 _ (L.pow_mem hy _) _ (L.inv_mem (natCast_mem L _)), subfieldDerivation_inv_natCast hD, mul_zero, zero_add,
      leibniz_pow_succ_of_mem_subfield L D hD.2.2 hy m, Nat.factorial_succ]
    have hf : (m.factorial : CC) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
    have hm : (m : CC) + 1 ≠ 0 := by exact_mod_cast m.succ_ne_zero
    push_cast
    field_simp


theorem conv_coeffwiseMap_of_bounded {K : ℝ} (hK : ∀ a ∈ L, ‖D a‖ ≤ K * ‖a‖) {r : ℝ} (hr : 0 ≤ r) {f : PowerSeries CC}
    (hf : coeffsInSubfield₂ L f) (hc : Conv r f) : Conv r (coeffwiseMap D f) := by
  unfold Conv at hc ⊢
  have h2 := hc.const_mul (max K 0)
  rw [mul_zero] at h2
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) h2
  simp only [coeffwiseMap, coeff_mk]
  calc ‖D (coeff n f)‖ * r ^ n ≤ max K 0 * ‖coeff n f‖ * r ^ n :=
        mul_le_mul_of_nonneg_right ((hK _ (hf n)).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))) (by positivity)
    _ = _ := by ring

theorem conv_X_mul {r : ℝ} {g : PowerSeries CC} (hg : Conv r g) : Conv r (X * g) := by
  unfold Conv at hg ⊢
  rw [← tendsto_add_atTop_iff_nat 1]
  have h2 := hg.const_mul r
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  rw [coeff_succ_X_mul, pow_succ]
  ring

theorem eigenDet_conv_C_mul {r : ℝ} (a : CC) {g : PowerSeries CC} (hg : Conv r g) : Conv r (C a * g) := by
  unfold Conv at hg ⊢
  have h2 := hg.const_mul ‖a‖
  rw [mul_zero] at h2
  refine h2.congr fun n => ?_
  rw [coeff_C_mul, norm_mul]
  ring

end Norm
end
end AbsoluteGrothendieck.PointsSpecialisationsForms.EigensectionDeterminant
