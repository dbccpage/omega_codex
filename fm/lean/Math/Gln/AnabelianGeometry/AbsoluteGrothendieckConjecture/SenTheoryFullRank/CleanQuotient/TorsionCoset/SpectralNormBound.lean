import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.Pullback
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.TorsionCoset.SpectralNormBound.PowerSeries

namespace AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt MvPowerSeries Filter Topology

noncomputable section

theorem snorm_jt_torsionPullback_bound {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d' e' : ℕ} {act' : padicInertiaSubgroup p →* (padicRationalSpace p (d' + 1 + e') ≃ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e'))}
    {c' : Fin (d' + 1) → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {up' : Fin e' → (padicRationalSpace p (d' + 1 + e') →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} (O : baseLyingOverHodgeTateDatum d' e' act' c' up' S) (Y : leafFunctionData S L)
    {h : ℕ} (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d' + 1 + e')) (hq : preservesLattice q)
    {m : ℕ} (ze : Fin h → ℂ_[p]) (hze : ∀ i, ze i ^ (p ^ m) = 1) :
    ∃ k0 n2 : ℕ, L.n0 ≤ n2 ∧ ∀ n, n2 ≤ n → ∀ f : padicComplexPowerSeries p h,
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] h r) →
        S.snorm (Y.jt n (torsionPullbackCp O Y q ze f)) ≤
          polyradiusGaussNorm (fun _ : Fin h => torsionPointRadius p (n + k0)) f := by
  exact SpectralNormBound₂.snorm_jet_torsionPullbackCp_le hp3 O Y q hq ze hze

end

end AbsoluteGrothendieck.SenFunctionGaussPoints.U.TorsionCoset
