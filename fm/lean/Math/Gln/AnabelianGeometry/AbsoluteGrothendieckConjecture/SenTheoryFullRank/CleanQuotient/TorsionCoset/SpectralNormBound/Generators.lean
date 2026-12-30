import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.Pullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.SpectralNormBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.IsogenyComponents

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.SpectralNormBound₂

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology
open AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

variable (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
  (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (ze : Fin h → ℂ_[p])

theorem torsionSubstVar_mem_tateAlgebraEqualRadius (hq : preservesLattice q) (n : ℕ) (i : Fin h) :
    torsionSubstVar O Y q ze i ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := by
  rw [torsionSubstVar_eq_C_mul]
  exact mul_mem (C_mem_tateAlgebraEqualRadius _ _)
    (sub_mem (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.ua_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem n) (quotientBasisImage_lat O hq i)) (one_mem _))

theorem jt_torsionSubstVar (hq : preservesLattice q) {n : ℕ} (hn : L.n0 ≤ n) (i : Fin h) :
    Y.jt n (torsionSubstVar O Y q ze i) = S.mono 0 (C (O.io (ze i))) *
      (S.mono (((p : ℚ_[p]) ^ n)⁻¹ • quotientBasisImage O q i) 1 - 1) := by
  have hb := quotientBasisImage_lat O hq i
  have hua := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.ua_mem_tateAlgebraEqualRadius (Y := Y) (Y.rho_mem n) hb
  have hz : Y.ua (quotientBasisImage O q i) - 1 ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := sub_mem hua (one_mem _)
  have h1 := Y.jt_add n hn _ hz 1 (one_mem _)
  rw [sub_add_cancel, Y.levelRestriction_unit n hn _ hb, leaf_jt_one Y hn] at h1
  rw [torsionSubstVar_eq_C_mul, Y.jt_mul n hn _ (C_mem_tateAlgebraEqualRadius _ _) _ hz, Y.jt_C n hn, h1]
  ring

theorem snorm_jet_torsionSubstVar_le (hp3 : 3 ≤ p) (hq : preservesLattice q) {m : ℕ} (hze : ∀ i, ze i ^ (p ^ m) = 1)
    {k0 : ℕ} (hk0 : ∀ i, (p : ℚ_[p]) ^ k0 • quotientBasisImage O q i ∈ S.T) {n : ℕ} (hn : L.n0 ≤ n)
    (i : Fin h) : S.snorm (Y.jt n (torsionSubstVar O Y q ze i)) ≤ torsionPointRadius p (n + k0) := by
  rw [jt_torsionSubstVar O Y q ze hq hn i, snorm_mono_C_mul, O.io_norm, norm_eq_one_of_pow_prime_pow_eq_one hze, one_mul]
  exact (snorm_mono_sub_one_lt_levelRadius S n k0 (quotientBasisImage_lat O hq i) (hk0 i)).le.trans
    (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.r_le_rho p hp3 (n + k0))

theorem H_gauss (hq : preservesLattice q) {m : ℕ} (hze : ∀ i, ze i ^ (p ^ m) = 1) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) {F : padicComplexPowerSeries p h} (hF : F ∈ tateAlgebraEqualRadius ℂ_[p] h r) :
    torsionSubstHom O Y q ze hq F ∈ tateAlgebraEqualRadius Cp S.g r ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (torsionSubstHom O Y q ze hq F) ≤
        polyradiusGaussNorm (fun _ : Fin h => r) F := by
  obtain ⟨h3, h4⟩ := map_tate O.io O.io_norm hF
  obtain ⟨h5, h6⟩ := subst_tate (constantCoeff_torsionSubstVar O Y q ze hq)
    (norm_coeff_torsionSubstVar_le_one O Y q ze hze hq) hr0 hr1 h3
  rw [torsionSubstHom_apply]
  exact ⟨h5, h6.trans h4.le⟩

theorem subst_torsionSubstVar_monomial (hq : preservesLattice q) (I : Fin h →₀ ℕ) (a : ℂ_[p]) :
    torsionSubstHom O Y q ze hq (monomial I a) = C (O.io a) * ∏ i, torsionSubstVar O Y q ze i ^ I i := by
  rw [monomial_eq_C_mul_prod_X_pow₂, map_mul, map_prod]
  simp only [map_pow, torsionSubstHom_apply, MvPowerSeries.map_C, subst_C, MvPowerSeries.map_X,
    subst_X (hasSubst_torsionSubstVar O Y q ze hq)]

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.SpectralNormBound₂
