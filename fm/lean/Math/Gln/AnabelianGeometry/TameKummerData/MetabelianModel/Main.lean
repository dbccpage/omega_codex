import Gln.AnabelianGeometry.TameKummerData.MetabelianModel.PowerSeriesExample

namespace TameKummerData

theorem g_block5G : Block5G := by
  intro R _ _ D hc
  refine ⟨⟨?_, ?_, ?_, fun g h hg hh => D.magnusPair_mul_mem hg hh, fun g hg => D.magnusPair_inv_mem hg,
    D.magnusPair_mul_assoc, fun g => ⟨D.magnusPair_one_mul g, D.magnusPair_mul_one g, D.magnusPair_inv_mul_cancel g⟩⟩,
    fun g h hg hh => D.magnusPair_commutator_mem_derived hg hh, D.eq_one_of_quotientCoordinate_eq_zero hc, D.exists_quotientCoordinate_eq_iff_e2_dvd hc,
    fun b h1 h2 => D.be_generators_eq_conj_and_map_mul b h1 h2,
    fun b hb => ⟨D.NN_mu_of_fixesProductOfGenerators hc b hb, D.quotientCoordinate_lin_eq_mu_mul b (congrArg Prod.snd hb.2.2)⟩,
    D.exists_fixesProductOfGenerators_mu_eq, D.eq_of_fixesProductOfGenerators_of_mu_eq hc, D.exists_fixesProductOfGenerators_comp, D.exists_fixesProductOfGenerators_inverse hc,
    fun σ L hL hv b b' hb hb' hcomm => D.mu_eq_map_mu_of_lin_semiconj σ L hL hv b b' hb hb' hcomm,
    D.hasZeroSecondCoordinate_of_conj_x hc⟩
  · exact ⟨D.T0_mem, by simp [G5Data.pa, G5Data.x, G5Data.e0]⟩
  · exact ⟨D.T1_mem, by simp [G5Data.pa, G5Data.y, G5Data.e1]⟩
  · exact ⟨D.Aim.one_mem, by simp [G5Data.pa, G5Data.one]⟩

theorem g_block5G_witness : Block5GWitness := by
  intro p _
  have := isDomain_bivariate_powerSeries p
  have hc := powerSeriesCoeffData_coprime p
  refine ⟨powerSeriesCoeffData p, powerSeriesCoeffData_T0 p, powerSeriesCoeffData_T1 p, hc, ?_⟩
  obtain ⟨b, hb, hmu⟩ := (powerSeriesCoeffData p).exists_fixesProductOfGenerators_mu_eq
    (1 + (powerSeriesCoeffData p).e0 * (powerSeriesCoeffData p).e1 * (powerSeriesCoeffData p).e2 * 1) ⟨1, rfl⟩
  refine ⟨b, hb, ?_⟩
  rw [hmu]
  intro h
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hc.e0_ne hc.e1_ne) hc.e2_ne) one_ne_zero
    (by linear_combination h)

end TameKummerData
