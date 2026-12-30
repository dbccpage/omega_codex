import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TransportRankOne.CoefficientDerivations.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.KummerMaps

namespace AbsoluteGrothendieck.TransportRankOne.Der
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.L0 AbsoluteGrothendieck.TransportRankOne
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem constantSubfield_le_FF {g : ℕ} (G : GaussField₂ p g) : G.C' ≤ G.FF := by
  intro a ha
  have : a ∈ (G.FF : Set G.CC) := by
    rw [G.FF_eq]
    exact subset_closure (Subfield.subset_closure (Or.inl ha))
  exact this

theorem FF_le_of_genOver₂ {g : ℕ} (G : GaussField₂ p g) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) : G.FF ≤ L := by
  intro a ha
  rw [hL.2.2.2.2]
  exact Subfield.subset_closure (Or.inl ha)

theorem isSubfieldDerivation_of_isLogDerivations {g : ℕ} (G : GaussField₂ p g) {L : Subfield G.CC} {x0 : G.CC} {F : Polynomial G.CC}
    (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) {D : Fin g → G.CC → G.CC} (hD : isLogDerivations (G.ext hL) D) (k : Fin g) :
    isSubfieldDerivation₂ L G.C' (D k) :=
  ⟨fun a ha => constants_mem_FF (G.ext hL) a ha, (hD k).1, (hD k).2.1, (hD k).2.2.1, (hD k).2.2.2.1⟩

theorem constantCoeff_exp_sub_one {CC : Type} [NontriviallyNormedField CC] [CharZero CC] (y : CC) :
    PowerSeries.constantCoeff (es y - 1) = 0 := by
  rw [map_sub, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_expSeries_eq_pow_mul_inv_factorial, map_one]
  simp

theorem expSeries_sub_one_mem_subfieldSeries {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {K : Subfield CC} {y : CC} (hy : y ∈ K) :
    es y - 1 ∈ subfieldCoeffSeries K :=
  sub_mem (expSeries_mem_subfieldSeries hy) (one_mem _)

theorem map_pderiv_polydiscSeries {CC : Type} [Field CC] {h : ℕ} (io : ℂ_[p] →+* CC) (i : Fin h) (f : padicComplexPowerSeries p h) :
    MvPowerSeries.map io (MvPowerSeries.pderiv (R := ℂ_[p]) i f) = MvPowerSeries.pderiv (R := CC) i (MvPowerSeries.map io f) := by
  ext d
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_map,
    map_mul]
  simp

theorem subst_sum {CC : Type} [Field CC] {h : ℕ} {a : Fin h → PowerSeries CC}
    (ha0 : ∀ i, PowerSeries.constantCoeff (a i) = 0) (F : Fin h → MvPowerSeries (Fin h) CC) :
    MvPowerSeries.subst a (∑ i, F i) = ∑ i, MvPowerSeries.subst a (F i) := by
  rw [← MvPowerSeries.coe_substAlgHom (hasSubst_of_constantCoeff_eq_zero ha0) (R := CC), map_sum]

theorem toV_single_one₃ {h : ℕ} (i : Fin h) : toV p (Pi.single i (1 : ℤ_[p])) = Pi.single i 1 := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [toV]
  · simp [toV, Pi.single_apply, hj]

end
end AbsoluteGrothendieck.TransportRankOne.Der
