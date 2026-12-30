import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.TorsionTranslateSplitting.TorsionSubstitution
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.SenOperatorJets.RestrictionLogarithm

namespace AbsoluteGrothendieck.W71.TorsionTranslateSplitting

open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenFunctionGaussPoints.U MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {d e : ℕ} {act : OpenInertiaAction p (d + 1 + e)}
    {c : Fin (d + 1) → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])} {up : Fin e → (padicRationalSpace p (d + 1 + e) →+ ℂ_[p])}
    {S : W4Base p Cp G} {L : LeafData S} {h : ℕ}

theorem cg_single_norm (i k : Fin h) : ‖(Pi.single i (1 : ℚ_[p]) : padicRationalSpace p h) k‖ ≤ 1 := by
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem cg_subst_pull (O : openImageBaseOver d e act c up S) (Y : leafFunctionData S L)
    (q : padicRationalSpace p h →ₗ[ℚ_[p]] padicRationalSpace p (d + 1 + e))
    (hq : ∀ a : padicRationalSpace p h, (∀ i, ‖a i‖ ≤ 1) → ∀ i, ‖q a i‖ ≤ 1)
    (ξ : Fin S.g → PowerSeries Cp) (hξ0 : ∀ i, PowerSeries.constantCoeff (ξ i) = 0)
    (hua : ∀ a : Fin S.h → ℤ_[p], MvPowerSeries.subst ξ (Y.ua (toV p a)) = es (S.be (toV p a)))
    (κ : (Fin h → ℤ_[p]) → (Fin S.h → ℤ_[p])) (hκ : ∀ a, toV p (κ a) = q (toV p a) ∘ Fin.cast O.hh)
    (ζ : Fin h → ℂ_[p]) (f : padicComplexPowerSeries p h) :
    MvPowerSeries.subst ξ (torsionCosetPullback O Y q ζ f) =
      onS O.io (fun a => S.be (toV p (κ a))) (shift p ζ f) := by
  have hA : MvPowerSeries.HasSubst ξ := MvPowerSeries.hasSubst_of_constantCoeff_zero hξ0
  have hb : ∀ i, cg_b O q i = toV p (κ (Pi.single i 1)) := fun i => by
    rw [hκ, AbsoluteGrothendieck.W71.Sn.toV_single_one₂]
    rfl
  have hZ : MvPowerSeries.HasSubst (torsionCosetSubst O Y q ζ) := by
    refine MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => ?_
    have hl : cg_b O q i ∈ S.lat 0 := fun k => by
      rw [pow_zero]
      exact hq _ (cg_single_norm i) _
    unfold torsionCosetSubst
    rw [map_mul, map_sub, Y.unit_constantCoeff _ hl, map_one, sub_self, mul_zero]
  unfold torsionCosetPullback
  rw [onS_eq_subst_taylorShift, MvPowerSeries.subst_comp_subst_apply hZ hA]
  congr 1
  funext i
  unfold torsionCosetSubst
  rw [MvPowerSeries.subst_mul hA, MvPowerSeries.subst_sub hA, MvPowerSeries.subst_C, hb,
    hua, ← map_one (MvPowerSeries.substAlgHom (R := Cp) hA), MvPowerSeries.substAlgHom_apply]
  rfl

end

end AbsoluteGrothendieck.W71.TorsionTranslateSplitting
