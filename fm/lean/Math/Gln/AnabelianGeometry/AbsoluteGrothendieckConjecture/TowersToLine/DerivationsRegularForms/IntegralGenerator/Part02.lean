import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.DerivationsRegularForms.IntegralGenerator.Part01

namespace AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
open AbsoluteGrothendieck.GaussFields.HyodoTheorem Polynomial
noncomputable section

variable {CC : Type} [NormedField CC] [CharZero CC] (K : Subfield CC)

theorem norm_coeff_scaleRoots_le_one {P : K[X]} (hP : P.Monic) (B : ℝ)
    (hB : ∀ i ∈ Finset.range (P.natDegree + 1), ‖algebraMap K CC (P.coeff i)‖ ≤ B) (c : K)
    (hc1 : ‖algebraMap K CC c‖ ≤ 1) (hc : B * ‖algebraMap K CC c‖ < 1) (i : ℕ) :
    ‖((P.scaleRoots c).map (algebraMap K CC)).coeff i‖ ≤ 1 := by
  rw [coeff_map, coeff_scaleRoots, map_mul, map_pow, norm_mul, norm_pow]
  rcases lt_trichotomy i P.natDegree with hi | hi | hi
  · have h1 : ‖algebraMap K CC c‖ ^ (P.natDegree - i) ≤ ‖algebraMap K CC c‖ :=
      pow_le_of_le_one (norm_nonneg _) hc1 (by omega)
    have h2 := hB i (Finset.mem_range.2 (by omega))
    calc ‖algebraMap K CC (P.coeff i)‖ * ‖algebraMap K CC c‖ ^ (P.natDegree - i)
        ≤ B * ‖algebraMap K CC c‖ := mul_le_mul h2 h1 (by positivity) ((norm_nonneg _).trans h2)
      _ ≤ 1 := hc.le
  · subst hi
    rw [hP.coeff_natDegree, Nat.sub_self, pow_zero, map_one, norm_one, mul_one]
  · rw [coeff_eq_zero_of_natDegree_lt hi, map_zero, norm_zero, zero_mul]
    exact zero_le_one

theorem adjoin_algebraMap_mul_eq {a : CC} (c : K) (hc : c ≠ 0) :
    IntermediateField.adjoin K {algebraMap K CC c * a} = IntermediateField.adjoin K {a} := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_simple_le_iff]
    exact mul_mem (IntermediateField.algebraMap_mem _ c) (IntermediateField.mem_adjoin_simple_self K a)
  · rw [IntermediateField.adjoin_simple_le_iff]
    have hc' : algebraMap K CC c ≠ 0 := (_root_.map_ne_zero _).2 hc
    have e : a = (algebraMap K CC c)⁻¹ * (algebraMap K CC c * a) := by field_simp
    have hm := mul_mem (inv_mem (IntermediateField.algebraMap_mem
      (IntermediateField.adjoin K {algebraMap K CC c * a}) c))
      (IntermediateField.mem_adjoin_simple_self K (algebraMap K CC c * a))
    rwa [← e] at hm

end
end AbsoluteGrothendieck.TowerFormsPoints.DerivationsRegularForms
