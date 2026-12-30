import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IrreducibleLayers.CohomologyStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.WeightCriterion.AffineCocycle
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part05
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.CurveGroupHomomorphisms.QuotientExtensionGroup

noncomputable section
namespace ProPGrothendieck.IR
open MvPowerSeries
open scoped MvPowerSeries.WithPiTopology
theorem exists_padic_power_one_add_X {p : ℕ} [Fact p.Prime] {I : Type} (i : I) : ∃ f : Multiplicative ℤ_[p] →* MvPowerSeries I ℤ_[p], Continuous f ∧ f (.ofAdd 1) = 1 + X i := by
  let r : PowerSeries ℤ_[p] →ₐ[ℤ_[p]] MvPowerSeries I ℤ_[p] := rename fun _ : Unit => i
  refine ⟨⟨⟨fun a => r (PowerSeries.binomialSeries ℤ_[p] a.toAdd), by simp⟩, fun a b => by simp only [toAdd_mul, PowerSeries.binomialSeries_add, map_mul]⟩, continuous_pi fun d => ?_, ?_⟩
  · refine Continuous.congr ?_ fun a => (coeff_rename _ _ d).symm
    refine continuous_finsetSum _ fun u _ => Continuous.congr ((PadicInt.continuous_choose (u ())).comp continuous_toAdd) fun a => ?_
    have := PowerSeries.binomialSeries_coeff (A := ℤ_[p]) a.toAdd (u ())
    rw [smul_eq_mul, mul_one] at this
    exact this.symm.trans (DFunLike.congr_fun (PowerSeries.coeff_def rfl) _)
  · have := PowerSeries.binomialSeries_nat (R := ℤ_[p]) (A := ℤ_[p]) 1
    rw [Nat.cast_one, pow_one] at this
    show r (PowerSeries.binomialSeries ℤ_[p] 1) = _
    rw [this, map_add, map_one]
    exact congrArg _ (rename_X _ _)
theorem universalStatement_holds : UV := by
  intro p _ Q _ _ _ _ _ _ g a b G hp pp sf _ _ O hO
  classical
  let Y : SurfaceActionWeightCriterion.ClosedProPSurfaceGroup p := { Q := Q, g := g, a := a, b := b, odd := hp, pro := exists_index_openSubgroup_eq_pow_of_proP Fact.out pp, sf := sf }
  obtain ⟨h, x, -, z, -, s⟩ := (SurfaceActionWeightCriterion.systemsCocyclesSecondHomology_holds p Y O).1 hO
  choose f cf hf using exists_padic_power_one_add_X (p := p) (I := Fin h ⊕ Fin h)
  choose l cl h1 h2 using fun i : Fin h ⊕ Fin h => FinitelyGeneratedFields.et_ex s (fun k => if i = .inl k then 1 else 0) fun k => if i = .inr k then 1 else 0
  have hl : ∀ i k, l i (z k) = .ofAdd (if i = k then 1 else 0) := fun i k => by
    cases k
    exacts [h1 i _, h2 i _]
  refine ⟨h, z, ∏ i, (f i).comp (l i), hO, s, ?_, fun k => ?_⟩
  · refine Continuous.congr ?_ fun y => (MonoidHom.finsetProd_apply _ _ y).symm
    exact continuous_finsetProd _ fun i _ => (cf i).comp (cl i)
  · rw [MonoidHom.finsetProd_apply, Finset.prod_eq_single k (fun i _ n => by simp [hl, n]) (by simp)]
    simp [hl, hf]
end ProPGrothendieck.IR
