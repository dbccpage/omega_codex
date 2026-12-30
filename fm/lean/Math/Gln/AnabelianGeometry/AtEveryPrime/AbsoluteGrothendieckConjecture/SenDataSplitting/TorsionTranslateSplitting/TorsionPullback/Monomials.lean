import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionPullback.Monomials
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii


namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting
open AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset.SpectralNormBound₂ AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.O
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.GaussPointSenTheory.J MvPowerSeries Filter Topology
open AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.MultivariableSenOperator.Leaf AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃

noncomputable section
variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : OpenInertiaAction p (d' + 1 + e')}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}
variable (O : openImageBaseOver d' e' act' c' up' S) (Y : leafFunctionData S L)
  (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (ze : Fin h → ℂ_[p])

theorem snorm_jt_torsionCosetSubst_le_atEveryPrime (hp3 : 2 ≤ p) (hq : preservesLattice q) {m : ℕ} (hze : ∀ i, ze i ^ (p ^ m) = 1)
    {k0 : ℕ} (hk0 : ∀ i, (p : ℚ_[p]) ^ k0 • cg_b O q i ∈ S.T) {n : ℕ} (hn : L.n0 ≤ n)
    (i : Fin h) : S.snorm (Y.jt n (torsionCosetSubst O Y q ze i)) ≤ torsionPointRadius p (n + k0) := by
  rw [jt_torsionCosetSubst O Y q ze hq hn i, snorm_mono_C_mul, O.io_norm, norm_eq_one_of_pow_prime_pow_eq_one hze, one_mul]
  exact (snorm_mono_sub_one_lt_levelRadius S n k0 (b_lat O hq i) (hk0 i)).le.trans
    (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.levelRadius_le_torsionPointRadius_atEveryPrime p hp3 (n + k0))

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
