import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.WeightZeroCocycles
import Gln.AnabelianGeometry.AtEveryPrime.ProPGrothendieckConjecture.SurfaceGroupActions.Statements.SurfaceGroup


noncomputable section

namespace ProPGrothendieck.SurfaceActionWeightCriterion
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField ProPGrothendieck.SenTheoryCharts ProPGrothendieck.SeriesGrowthTranscendence ProPGrothendieck.PadicSimpsonCocycles
open AbsoluteGrothendieck.NodalSurfaceGroup (ActsOnSecondHomologyBy nl)
open scoped Pointwise Matrix

section
variable {p : ℕ} [Fact p.Prime] {Y : ClosedProPSurfaceGroupAtEveryPrime p} {Z : AcAtEveryPrime Y} {A : Subgroup Z.E} {h : ℕ}

theorem continuous_kappa_apply₂_atEveryPrime (e : Z.E) : Continuous (Z.κ e) := by
  rw [(Z.con.1.isClosedEmbedding Z.con.2.1).isInducing.continuous_iff]
  have : Z.j ∘ Z.κ e = fun q => e * Z.j q * e⁻¹ := funext fun q => (Z.inn e q).1
  rw [this]
  have := Z.con.1
  fun_prop

theorem zc_one_of_comp_eq_one_atEveryPrime (sy : SystemsCocyclesSecondHomologyAtEveryPrime) {O : Subgroup Y.Q} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) {ψ c : Y.Q → ℂ_[p]} (hc : NodalCurveWithGroup.IsCharacterCocyclePair O ψ c) (h1 : ψ ∘ x = 1) : NodalCurveWithGroup.IsCharacterCocyclePair O 1 c :=
  cocycle_restrict_ker_character hc fun _ hu => ⟨hu, (((sy p Y O).2 h x hx).2.2.1 _ _ _ _ hc (cocycle_trivial_character O) h1).1 hu⟩

theorem exists_continuous_hom_comp_eq_atEveryPrime (sy : SystemsCocyclesSecondHomologyAtEveryPrime) {O : Subgroup Y.Q} {x : Ix h → Y.Q} (hx : Y.IsSurfaceSystemOf O x) (w : Ix h → ℂ_[p]) : ∃ l, NodalCurveWithGroup.IsCharacterCocyclePair O 1 l ∧ l ∘ x = w := by
  obtain ⟨ψ, c, hc, h1, rfl⟩ := (((sy p Y O).2 h x hx).2.1 1 0 (by simp) w).1 (by simp [SeriesGrowthTranscendence.sy])
  exact ⟨c, zc_one_of_comp_eq_one_atEveryPrime sy hx hc h1, rfl⟩

end

end ProPGrothendieck.SurfaceActionWeightCriterion
