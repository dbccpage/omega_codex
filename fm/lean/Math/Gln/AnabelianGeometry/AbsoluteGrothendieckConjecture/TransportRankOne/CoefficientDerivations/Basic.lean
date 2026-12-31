import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.PartStatements

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne
noncomputable section

variable {CC : Type} [Field CC]

def isSubfieldDerivation₂ (K C0 : Subfield CC) (D : CC → CC) : Prop :=
  C0 ≤ K ∧ (∀ a ∈ K, D a ∈ K) ∧ (∀ a ∈ K, ∀ b ∈ K, D (a + b) = D a + D b) ∧
    (∀ a ∈ K, ∀ b ∈ K, D (a * b) = a * D b + b * D a) ∧ ∀ a ∈ C0, D a = 0

def subfieldCoeffSeries (K : Subfield CC) : Subring (PowerSeries CC) where
  carrier := {f | ∀ n, PowerSeries.coeff n f ∈ K}
  mul_mem' := by
    intro f g hf hg n
    rw [PowerSeries.coeff_mul]
    exact sum_mem fun x _ => mul_mem (hf _) (hg _)
  one_mem' := by
    intro n
    rw [PowerSeries.coeff_one]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  add_mem' := by
    intro f g hf hg n
    rw [map_add]
    exact add_mem (hf n) (hg n)
  zero_mem' := by
    intro n
    rw [map_zero]
    exact zero_mem _
  neg_mem' := by
    intro f hf n
    rw [map_neg]
    exact neg_mem (hf n)

theorem mem_subfieldCoeffSeries {K : Subfield CC} {f : PowerSeries CC} :
    f ∈ subfieldCoeffSeries K ↔ ∀ n, PowerSeries.coeff n f ∈ K := Iff.rfl

theorem C_mem_subfieldCoeffSeries {K : Subfield CC} {c : CC} (hc : c ∈ K) : PowerSeries.C c ∈ subfieldCoeffSeries K := by
  intro n
  rw [PowerSeries.coeff_C]
  split_ifs
  · exact hc
  · exact zero_mem _

theorem X_mem_subfieldCoeffSeries (K : Subfield CC) : (PowerSeries.X : PowerSeries CC) ∈ subfieldCoeffSeries K := by
  intro n
  rw [PowerSeries.coeff_X]
  split_ifs
  · exact one_mem _
  · exact zero_mem _

variable {K C0 : Subfield CC} {D : CC → CC}

theorem isSubfieldDerivation_map_zero (hD : isSubfieldDerivation₂ K C0 D) : D 0 = 0 := by
  have := hD.2.2.1 0 (zero_mem _) 0 (zero_mem _)
  rw [add_zero] at this
  linear_combination -this

theorem subfieldDerivation_sum (hD : isSubfieldDerivation₂ K C0 D) {ι : Type} (s : Finset ι) (f : ι → CC) (hf : ∀ i ∈ s, f i ∈ K) :
    D (∑ i ∈ s, f i) = ∑ i ∈ s, D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isSubfieldDerivation_map_zero hD
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi,
      hD.2.2.1 _ (hf i (Finset.mem_insert_self _ _)) _
        (sum_mem fun j hj => hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj => hf j (Finset.mem_insert_of_mem hj)]

theorem isSubfieldDerivation_const_mul (hD : isSubfieldDerivation₂ K C0 D) {c b : CC} (hc : c ∈ C0) (hb : b ∈ K) : D (c * b) = c * D b := by
  rw [hD.2.2.2.1 _ (hD.1 hc) _ hb, hD.2.2.2.2 c hc, mul_zero, add_zero]

theorem coeffDerivation_mem_subfieldSeries (hD : isSubfieldDerivation₂ K C0 D) {f : PowerSeries CC} (hf : f ∈ subfieldCoeffSeries K) :
    CoefficientwiseDerivation₂ D f ∈ subfieldCoeffSeries K := by
  intro n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk]
  exact hD.2.1 _ (hf n)

theorem coeffDerivation_add₂ (hD : isSubfieldDerivation₂ K C0 D) {f g : PowerSeries CC} (hf : f ∈ subfieldCoeffSeries K) (hg : g ∈ subfieldCoeffSeries K) :
    CoefficientwiseDerivation₂ D (f + g) = CoefficientwiseDerivation₂ D f + CoefficientwiseDerivation₂ D g := by
  ext n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, map_add]
  exact hD.2.2.1 _ (hf n) _ (hg n)

theorem coeffDerivation_sub (hD : isSubfieldDerivation₂ K C0 D) {f g : PowerSeries CC} (hf : f ∈ subfieldCoeffSeries K) (hg : g ∈ subfieldCoeffSeries K) :
    CoefficientwiseDerivation₂ D (f - g) = CoefficientwiseDerivation₂ D f - CoefficientwiseDerivation₂ D g := by
  have h := coeffDerivation_add₂ hD (sub_mem hf hg) hg
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

theorem coeffDerivation_mul₂ (hD : isSubfieldDerivation₂ K C0 D) {f g : PowerSeries CC} (hf : f ∈ subfieldCoeffSeries K) (hg : g ∈ subfieldCoeffSeries K) :
    CoefficientwiseDerivation₂ D (f * g) = f * CoefficientwiseDerivation₂ D g + g * CoefficientwiseDerivation₂ D f := by
  ext n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, map_add]
  rw [mul_comm g, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
    subfieldDerivation_sum hD _ _ fun x _ => mul_mem (hf _) (hg _), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk]
  rw [hD.2.2.2.1 _ (hf _) _ (hg _)]
  ring

theorem coeffDerivation_C_mul (hD : isSubfieldDerivation₂ K C0 D) {c : CC} (hc : c ∈ C0) {f : PowerSeries CC} (hf : f ∈ subfieldCoeffSeries K) :
    CoefficientwiseDerivation₂ D (PowerSeries.C c * f) = PowerSeries.C c * CoefficientwiseDerivation₂ D f := by
  ext n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  exact isSubfieldDerivation_const_mul hD hc (hf n)

theorem coeffDerivation_X₂ (hD : isSubfieldDerivation₂ K C0 D) : CoefficientwiseDerivation₂ D (PowerSeries.X : PowerSeries CC) = 0 := by
  ext n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, PowerSeries.coeff_X, map_zero]
  split_ifs
  · have h1 := hD.2.2.2.1 1 (one_mem _) 1 (one_mem _)
    simp only [mul_one, one_mul] at h1
    linear_combination -h1
  · exact isSubfieldDerivation_map_zero hD

theorem isSubfieldDerivation_map_one (hD : isSubfieldDerivation₂ K C0 D) : D 1 = 0 := by
  have h1 := hD.2.2.2.1 1 (one_mem _) 1 (one_mem _)
  simp only [mul_one, one_mul] at h1
  linear_combination -h1

theorem coefficientwiseDerivation_one (hD : isSubfieldDerivation₂ K C0 D) : CoefficientwiseDerivation₂ D (1 : PowerSeries CC) = 0 := by
  ext n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, PowerSeries.coeff_one, map_zero]
  split_ifs
  · exact isSubfieldDerivation_map_one hD
  · exact isSubfieldDerivation_map_zero hD

theorem coefficientwiseDerivation_C (hD : isSubfieldDerivation₂ K C0 D) {c : CC} (hc : c ∈ C0) : CoefficientwiseDerivation₂ D (PowerSeries.C c) = 0 := by
  have := coeffDerivation_C_mul hD hc (one_mem (subfieldCoeffSeries K))
  rw [mul_one] at this
  rw [this, coefficientwiseDerivation_one hD, mul_zero]

end
end AbsoluteGrothendieck.TransportRankOne.Der
