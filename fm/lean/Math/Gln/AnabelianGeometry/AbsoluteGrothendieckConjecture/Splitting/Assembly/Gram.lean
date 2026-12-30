import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.GenericRank.Attained
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.Splitting.RadicalRank.PartStatements

namespace AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.T0 Matrix
open AbsoluteGrothendieck.L0 (form chi shift dZ)
open AbsoluteGrothendieck.UniformWeightSurfaceGroups (inv neg)
open AbsoluteGrothendieck.DeterminantFactorization (ev Tor)
noncomputable section
open Module AbsoluteGrothendieck.WeightTowerSplitting.ChainComplexLemmas
variable {p : ℕ} [Fact p.Prime]

theorem as_gram : R.PointGramRankLeGenericRank p := by
  intro A _ q m hm ζ hζ
  set Φ : A.P →ₗ[padicIntMvPowerSeries p A.h] (Fin q → padicIntMvPowerSeries p A.h) := LinearMap.pi fun j => formLeftLinearMap A (m j) with hΦd
  have h1 : (Matrix.of fun j j' => ev p ζ (A.b (m j) (m j'))).rank =
      finrank ℂ_[p] (Submodule.span ℂ_[p] (Set.range fun i j => torsionEvalHom hζ (A.b (m i) (m j)))) := by
    have : (Matrix.of fun j j' => ev p ζ (A.b (m j) (m j'))).row = fun i j => torsionEvalHom hζ (A.b (m i) (m j)) := by
      funext i j
      exact (torsionEvalHom_apply hζ _).symm
    rw [Matrix.rank_eq_finrank_span_row, this]
  have h2 : Submodule.span (padicIntMvPowerSeries p A.h) (Set.range fun i j => A.b (m i) (m j)) ≤
      LinearMap.range (Φ.domRestrict A.J) := Submodule.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    exact ⟨⟨m i, hm i⟩, rfl⟩)
  have hker : A.rad.comap A.J.subtype ≤ LinearMap.ker (Φ.domRestrict A.J) := by
    rintro ⟨v, hv⟩ h
    funext j
    exact ((ap_mem_rad A).1 h).2 _ (hm j)
  have hrn := LinearMap.rank_range_add_rank_ker (Φ.domRestrict A.J)
  have e1 := congrArg Cardinal.toNat hrn
  rw [Cardinal.toNat_add (rank_lt_aleph0 _ _) (rank_lt_aleph0 _ _)] at e1
  change finrank _ _ + finrank _ _ = finrank _ _ at e1
  have e2 := Submodule.finrank_mono hker
  rw [(Submodule.comapSubtypeEquivOfLe (show A.rad ≤ A.J from inf_le_left)).finrank_eq] at e2
  have e3 := Submodule.finrank_mono h2
  have e4 := GenericRank₂.finrank_span_values_le_finrank_span (torsionEvalHom hζ) fun i j => A.b (m i) (m j)
  rw [h1]
  exact e4.trans (e3.trans (Nat.le_sub_of_add_le ((Nat.add_le_add_left e2 _).trans e1.le)))

end
end AbsoluteGrothendieck.WeightTowerSplitting.SplittingAssembly
