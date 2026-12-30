import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.FixedComponents

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {CC : Type} [NontriviallyNormedField CC] [CharZero CC] [IsUltrametricDist CC] {h : ℕ}

theorem coeffDerivation_sum {K C0 : Subfield CC} {D : CC → CC} (hD : isSubfieldDerivation₂ K C0 D) {ι : Type} (s : Finset ι)
    (u : ι → PowerSeries CC) (hu : ∀ i ∈ s, u i ∈ subfieldCoeffSeries K) : CoefficientwiseDerivation₂ D (∑ i ∈ s, u i) = ∑ i ∈ s, CoefficientwiseDerivation₂ D (u i) := by
  ext n
  simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk, map_sum]
  exact subfieldDerivation_sum hD s _ fun i hi => hu i hi n

theorem constantCoeff_expSeries (y : CC) : PowerSeries.constantCoeff (es y) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expSeries_eq_pow_mul_inv_factorial]
  simp

theorem constantCoeff_coeffDerivation (D : CC → CC) (u : PowerSeries CC) :
    PowerSeries.constantCoeff (CoefficientwiseDerivation₂ D u) = D (PowerSeries.constantCoeff u) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [CoefficientwiseDerivation₂]

theorem at_r {β : (Fin h → ℤ_[p]) → CC} {r : ℝ} (hr : 0 < r) {Ξ : Finset (Fin h → ℤ_[p])}
    (hex : ∀ u, IsHolomorphicOverRadius β r u → ∃ g, Rep β r u Ξ g) (huniq : ∀ g, Rep β r 0 Ξ g → ∀ a ∈ Ξ, g a = 0)
    {L L1 C0 : Subfield CC} (hLL1 : L ≤ L1) (hβ : ∀ a, β a ∈ L1)
    (hfix : ∀ c : CC, (∀ σ : isometricAutFixing L1, σ.1 c = c) → c ∈ L1) {D D1 : CC → CC} (hD1 : isSubfieldDerivation₂ L1 C0 D1)
    {M : ℝ} (hM : ∀ a ∈ L1, ‖D1 a‖ ≤ M * ‖a‖) (hagree : ∀ a ∈ L, D1 a = D a) {x x1 : CC} (hx1 : x1 ∈ L1)
    (hc1 : Conv r (es (x - x1))) {f : PowerSeries CC} (hfL : es (-x) * f ∈ subfieldCoeffSeries L)
    (hh : IsHolomorphicOverRadius β r (es (x1 - x) * f)) :
    ∃ g g' : (Fin h → ℤ_[p]) → PowerSeries CC, Rep β r f Ξ g ∧ Rep β r (es x * CoefficientwiseDerivation₂ D (es (-x) * f)) Ξ g' ∧
      ∀ a ∈ Ξ, PowerSeries.constantCoeff (g a) ∈ L1 ∧
        PowerSeries.constantCoeff (g' a) = D1 (PowerSeries.constantCoeff (g a)) := by
  set Fh := es (-x) * f with hFhdef
  have hFh1 : Fh ∈ subfieldCoeffSeries L1 := fun n => hLL1 (hfL n)
  have hes1 : es x1 ∈ subfieldCoeffSeries L1 := expSeries_mem_subfieldSeries hx1
  have hhe : es (x1 - x) * f = es x1 * Fh := by
    rw [hFhdef, sub_eq_add_neg, expSeries_add₅]
    ring
  have hhm : es x1 * Fh ∈ subfieldCoeffSeries L1 := mul_mem hes1 hFh1
  rw [hhe] at hh
  obtain ⟨gh, hR⟩ := hex _ hh
  have hgh := comp_fixed hr.le hβ hfix huniq hhm hR
  have hfe : f = es (x - x1) * (es x1 * Fh) := by
    rw [hFhdef, ← mul_assoc, ← mul_assoc, ← expSeries_add₅, ← expSeries_add₅]
    simp [expSeries_zero₅]
  have hDF : CoefficientwiseDerivation₂ D1 Fh = CoefficientwiseDerivation₂ D Fh := by
    ext n
    simp only [CoefficientwiseDerivation₂, PowerSeries.coeff_mk]
    exact hagree _ (hfL n)
  have hkey : es x * CoefficientwiseDerivation₂ D Fh = es (x - x1) * (CoefficientwiseDerivation₂ D1 (es x1 * Fh) -
      PowerSeries.C (D1 x1) * (PowerSeries.X * (es x1 * Fh))) := by
    rw [coeffDerivation_mul₂ hD1 hes1 hFh1, coeffDerivation_expSeries hD1 hx1, hDF]
    have : es x = es (x - x1) * es x1 := by rw [← expSeries_add₅, sub_add_cancel]
    rw [this]
    ring
  set g' : (Fin h → ℤ_[p]) → PowerSeries CC := fun a => es (x - x1) * (CoefficientwiseDerivation₂ D1 (gh a) +
    PowerSeries.C (D1 (β a)) * (PowerSeries.X * gh a) - PowerSeries.C (D1 x1) * (PowerSeries.X * gh a)) with hg'
  refine ⟨fun a => es (x - x1) * gh a, g', ⟨?_, fun a ha => convergesOnDisc_mul hr.le hc1 (hR.2 a ha)⟩, ⟨?_, ?_⟩, ?_⟩
  · conv_lhs => rw [hfe, hR.1]
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · rw [hkey, hR.1, coeffDerivation_sum hD1 _ _ fun a ha => mul_mem (expSeries_mem_subfieldSeries (hβ a)) (hgh a ha), Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [coeffDerivation_mul₂ hD1 (expSeries_mem_subfieldSeries (hβ a)) (hgh a ha), coeffDerivation_expSeries hD1 (hβ a), hg']
    ring
  · intro a ha
    have hc := hR.2 a ha
    exact convergesOnDisc_mul hr.le hc1 (convergesOnDisc_sub hr.le (convergesOnDisc_add hr.le (conv_D hM hr.le (hgh a ha) hc)
      (convergesOnDisc_C_mul _ (convergesOnDisc_X_mul hc))) (convergesOnDisc_C_mul _ (convergesOnDisc_X_mul hc)))
  · intro a ha
    refine ⟨?_, ?_⟩
    · rw [map_mul, constantCoeff_expSeries, one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      exact hgh a ha 0
    · simp only [hg', map_mul, map_add, map_sub, constantCoeff_expSeries, constantCoeff_coeffDerivation, PowerSeries.constantCoeff_X, zero_mul,
        mul_zero, add_zero, sub_zero, one_mul]

end
end AbsoluteGrothendieck.TransportRankOne.Der
