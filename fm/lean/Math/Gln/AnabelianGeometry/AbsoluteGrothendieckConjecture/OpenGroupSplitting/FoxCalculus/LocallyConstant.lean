import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.CrossedHomomorphism

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ}
variable {F : Type} [Group F] [TopologicalSpace F] {V W : Subgroup F} {b : Fin R → V}
  {q : Fin m → F} {ab : F → Fin h → ℤ_[p]}

theorem D_q' (hb : IsFreeProPBasis p V R b) (hB : Bas p V W b q) {z : F} (j : Fin m)
    (hz : z * (q j)⁻¹ ∈ V) (i : Fin (R + m)) :
    foxDerivation hb ab W q z i = paddedFoxDerivation hb ab m (z * (q j)⁻¹) i +
      th p (ab (z * (q j)⁻¹)) * (Pi.single (Fin.natAdd R j) (1 : padicIntMvPowerSeries p h) : Fin (R + m) → padicIntMvPowerSeries p h) i := by
  have := foxDerivation_mul_coset_rep (ab := ab) hb hB hz j
  rw [inv_mul_cancel_right] at this
  rw [this]
  rfl

theorem isLocallyConstant_foxDerivation [IsTopologicalGroup F] (hb : IsFreeProPBasis p V R b) (hB : Bas p V W b q)
    (hab : ∀ i, IsHom p V fun y => ab y i) (hV : IsOpen (V : Set F)) (k : ℕ) (i : Fin (R + m)) :
    IsLocallyConstant fun y : W => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (foxDerivation hb ab W q (y : F) i) := by
  have hE := isLocallyConstant_paddedFoxDerivation (ab := ab) (m := m) hb k i
  have hG : ∀ j : Fin m, IsLocallyConstant fun v : V => Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k)
      (paddedFoxDerivation hb ab m (v : F) i + th p (ab (v : F)) * (Pi.single (Fin.natAdd R j) (1 : padicIntMvPowerSeries p h) : Fin (R + m) → padicIntMvPowerSeries p h) i) := by
    intro j
    simp only [map_add, map_mul]
    exact hE.add ((isLocallyConstant_mk_binomialMonomial hab k).mul (IsLocallyConstant.const _))
  rw [IsLocallyConstant.iff_exists_open]
  intro y0
  by_cases hy0 : (y0 : F) ∈ V
  · obtain ⟨O, hO, hy0O, hc⟩ := exists_open_eq_of_isLocallyConstant hE ⟨y0, hy0⟩
    refine ⟨Subtype.val ⁻¹' (O ∩ V), (hO.inter hV).preimage continuous_subtype_val, ⟨hy0O, hy0⟩,
      fun y hy => ?_⟩
    show Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (foxDerivation hb ab W q (y : F) i) =
      Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (foxDerivation hb ab W q (y0 : F) i)
    rw [D_V hb hy.2, D_V hb hy0]
    exact hc ⟨y, hy.2⟩ hy.1
  · obtain ⟨j, hj, -⟩ := hB.2.2.2 y0 y0.2 hy0
    obtain ⟨O, hO, hO0, hc⟩ := exists_open_eq_of_isLocallyConstant (hG j) ⟨_, hj⟩
    refine ⟨Subtype.val ⁻¹' ((fun y => y * (q j)⁻¹) ⁻¹' (O ∩ V)),
      ((hO.inter hV).preimage (continuous_mul_right _)).preimage continuous_subtype_val, ⟨hO0, hj⟩,
      fun y hy => ?_⟩
    show Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (foxDerivation hb ab W q (y : F) i) =
      Ideal.Quotient.mk (padicSeriesMaximalIdeal p h ^ k) (foxDerivation hb ab W q (y0 : F) i)
    rw [D_q' hb hB j hy.2, D_q' hb hB j hj]
    exact hc ⟨_, hy.2⟩ hy.1

end
end AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus
