import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedGroupsManyCusps.IntermediateStatements
namespace AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
  AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Core AbsoluteGrothendieck.SenOperatorDepthTwo.D AbsoluteGrothendieck.SenOperatorDepthTwo.E AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.CuspedSurfaceGroupWeights
  AbsoluteGrothendieck.GenusZeroAndOpenSubgroups AbsoluteGrothendieck.MagnusFoxCusps MvPowerSeries Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem sum_eq_sum_handle_add_sum_cusp {M : Type*} [AddCommMonoid M] {g m : ℕ} (f : Fin (g * 2 + m) → M) :
    ∑ i, f i = ∑ i, f (ab m i) + ∑ c, f (cu g c) :=
  Fin.sum_univ_add f

theorem zeroCuspCoords_ab {g m : ℕ} (z : Fin (g * 2 + m) → ℂ_[p]) (i : Fin (g * 2)) :
    zeroCuspCoords p z (ab m i) = z (ab m i) := by
  simp [zeroCuspCoords]

theorem cut0_cu_eq_zero {g m : ℕ} (z : Fin (g * 2 + m) → ℂ_[p]) (c : Fin m) :
    zeroCuspCoords p z (cu g c) = 0 := by
  simp [zeroCuspCoords]

theorem cuspEigenvector_zeroCuspCoords_zero {g m : ℕ} {z : Fin (g * 2 + m) → ℂ_[p]} (hz : zeroCuspCoords p z = z) (c : Fin m) :
    z (cu g c) = 0 := by
  rw [← hz, cut0_cu_eq_zero]

theorem tors_zeroCuspCoords {g m k : ℕ} {z : Fin (g * 2 + m) → ℂ_[p]} (hz : isLevelTorsionPoint p k z) :
    isLevelTorsionPoint p k (zeroCuspCoords p z) := by
  intro l
  refine Fin.addCases (fun i => ?_) (fun c => ?_) l
  · rw [show (Fin.castAdd m i : Fin (g * 2 + m)) = ab m i from rfl, zeroCuspCoords_ab]
    exact hz _
  · rw [show (Fin.natAdd (g * 2) c : Fin (g * 2 + m)) = cu g c from rfl, cut0_cu_eq_zero]
    simp

theorem ab_ne_cu₂ {g m : ℕ} (i : Fin (g * 2)) (c : Fin m) : ab m i ≠ cu g c := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem handle_index_inj {g m : ℕ} {i j : Fin (g * 2)} : ab m i = ab m j ↔ i = j :=
  (Fin.castAdd_injective _ _).eq_iff

theorem cu_inj_iff {g m : ℕ} {c d : Fin m} : cu g c = cu g d ↔ c = d :=
  (Fin.natAdd_injective _ _).eq_iff

def cuspEigenvector (g m : ℕ) (c : Fin m) : Fin (g * 2 + m) → padicIntMvPowerSeries p (g * 2 + m) :=
  ((1 + X (cu g c) : padicIntMvPowerSeries p (g * 2 + m))) • Pi.single (cu g c) 1

end
end AbsoluteGrothendieck.MagnusFoxCusps.CuspTorsionRelations
