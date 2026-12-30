import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.TorsionTranslations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.GaussPoints.LeafPullback.Cocycle

namespace AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA
open AbsoluteGrothendieck.OpenSubgroupModule
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf MvPowerSeries Filter Topology
open AbsoluteGrothendieck.L0 (shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h : ℕ} {ζ : Fin h → ℂ_[p]}

theorem exists_norm_coeff_translate_lt_of_mem_pow (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) (I : Fin h →₀ ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, ∀ f ∈ padicSeriesMaximalIdeal p h ^ k, ‖coeff I (iwasawaShiftRingHom hζ f)‖ < ε := by
  obtain ⟨r, hr, -, hz⟩ := AbsoluteGrothendieck.TransportRankOne.Res.exists_admissibleRadius_of_torsionPoint hζ (s := 0) zero_lt_one
  have hr0 := AbsoluteGrothendieck.TransportRankOne.Res.rs_pos hr
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hc : max r (p : ℝ)⁻¹ < 1 := max_lt hr.2.1 (inv_lt_one_of_one_lt₀ hp1)
  have hw : 0 < I.prod ((fun _ : Fin h => r) · ^ ·) := Finset.prod_pos fun i _ => pow_pos hr0 _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (mul_pos hε hw) hc
  refine ⟨k, fun f hf => ?_⟩
  have h1 := AbsoluteGrothendieck.TransportRankOne.Res.shift_mem_and_gaussNorm_le hζ hr0 hz (zA_mem_H f r hr)
  have h2 := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.norm_coeff_mul_le_polyradiusGaussNorm h1.1 I
  have h3 : polyradiusGaussNorm (fun _ : Fin h => r) (AbsoluteGrothendieck.TransportRankOne.iA p f) ≤ (max r (p : ℝ)⁻¹) ^ k :=
    AbsoluteGrothendieck.SenFunctionGaussPoints.Gen.OpenImageLeafPullback.gaussNorm_map_le_max_inv_pow hf hr0.le hr.2.1.le
  rw [iA_eq_zA] at h3
  exact lt_of_mul_lt_mul_right (((h2.trans h1.2).trans h3).trans_lt hk) hw.le

theorem continuous_coeff_translate (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {Y : Type} [TopologicalSpace Y] (F : Y → padicIntMvPowerSeries p h)
    (hF : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (F v)) (I : Fin h →₀ ℕ) :
    Continuous fun v => coeff I (iwasawaShiftRingHom hζ (F v)) := by
  refine continuous_iff_continuousAt.mpr fun v0 => ?_
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_norm_coeff_translate_lt_of_mem_pow hζ I hε
  have hopen := (hF k).isOpen_fiber (Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (F v0))
  filter_upwards [hopen.mem_nhds rfl] with v hv
  have hmem : F v - F v0 ∈ padicSeriesMaximalIdeal p h ^ k := Ideal.Quotient.eq.mp hv
  have := hk _ hmem
  rwa [map_sub, map_sub, ← dist_eq_norm] at this

theorem jet_functional_eq_sum_coeff {R j : ℕ} (l : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] ℂ_[p])
    (hl : ∀ x : Fin R → padicComplexPowerSeries p h, (∀ r I, Finsupp.degree I < j → coeff I (x r) = 0) → l x = 0)
    (x : Fin R → padicComplexPowerSeries p h) :
    l x = ∑ r, ∑ I ∈ (Finsupp.finite_of_degree_lt (σ := Fin h) j).toFinset,
      coeff I (x r) * l (Pi.single r (monomial I 1)) := by
  classical
  have e : ∑ r, ∑ I ∈ (Finsupp.finite_of_degree_lt (σ := Fin h) j).toFinset,
      coeff I (x r) * l (Pi.single r (monomial I 1)) =
      l (∑ r, ∑ I ∈ (Finsupp.finite_of_degree_lt (σ := Fin h) j).toFinset,
        coeff I (x r) • (Pi.single r (monomial I 1) : Fin R → padicComplexPowerSeries p h)) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  rw [e, ← sub_eq_zero, ← map_sub]
  refine hl _ fun r I hI => ?_
  rw [Pi.sub_apply, map_sub, sub_eq_zero, Finset.sum_apply, Finset.sum_eq_single r, Finset.sum_apply, map_sum,
    Finset.sum_eq_single I]
  · simp
  · intro J _ hJ
    simp [coeff_monomial, Ne.symm hJ]
  · intro hn
    exact absurd (by simpa using hI) hn
  · intro r' _ hr'
    simp [Finset.sum_apply, Pi.single_eq_of_ne (Ne.symm hr')]
  · simp

theorem continuous_jet_functional_translate (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {R j : ℕ} (l : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] ℂ_[p])
    (hl : ∀ x : Fin R → padicComplexPowerSeries p h, (∀ r I, Finsupp.degree I < j → coeff I (x r) = 0) → l x = 0)
    {Y : Type} [TopologicalSpace Y] (F : Y → Fin R → padicIntMvPowerSeries p h)
    (hF : ∀ k r, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (F v r)) :
    Continuous fun v => l fun r => iwasawaShiftRingHom hζ (F v r) := by
  simp only [jet_functional_eq_sum_coeff l hl (fun r => iwasawaShiftRingHom hζ (F _ r))]
  exact continuous_finsetSum _ fun r _ => continuous_finsetSum _ fun I _ =>
    (continuous_coeff_translate hζ (fun v => F v r) (fun k => hF k r) I).mul continuous_const

theorem constantCoeff_translate_groupElem_sub_one (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) : ∃ k : ℕ, ∀ a : Fin h → ℤ_[p],
    (∀ i, (p : ℤ_[p]) ^ k ∣ a i) → constantCoeff (iwasawaShiftRingHom hζ (th p a - 1)) = 0 := by
  obtain ⟨k, c, hc⟩ := exists_rootOfUnity_shift_groupElement hζ
  have hT := AbsoluteGrothendieck.IwasawaAlgebraModules.BinomialCharacter.binomialCharacterProperties_holds p h
  have hn : ∀ (n : ℕ) (a : Fin h → ℤ_[p]), th p (n • a) = th p a ^ n := fun n a => by
    induction n with
    | zero => rw [zero_smul, pow_zero, hT.2.1]
    | succ n ih => rw [succ_nsmul, hT.1, ih, pow_succ]
  refine ⟨k, fun a ha => ?_⟩
  choose b hb using ha
  have e : a = (p ^ k) • b := funext fun i => by rw [hb i]; simp
  have e2 : constantCoeff (iwasawaShiftRingHom hζ (th p b)) = c b := by
    rw [shZ_apply, (hc b).2.1, map_mul, constantCoeff_C, constantCoeff_map, constantCoeff_groupElement, map_one, mul_one]
  rw [e, hn, map_sub, map_sub, map_pow, map_pow, e2, (hc b).1, map_one, map_one, sub_self]

end
end AbsoluteGrothendieck.TM.OpenSubgroupModule.JetA
