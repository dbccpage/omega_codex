import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TowersToLine.CuspGroups.PadicPowers
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ScalarModule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CoverHomologyAutomorphisms.ContinuousHomomorphisms

namespace AbsoluteGrothendieck.TowerFormsPoints.CU
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.L0 AbsoluteGrothendieck.CrossedProductTowers AbsoluteGrothendieck.TowerFormsPoints
open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup MvPowerSeries
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] {V : Subgroup F} {h N : ℕ}
  {ab : F → Fin h → ℤ_[p]} {D : F → Fin N → padicIntMvPowerSeries p h}

theorem ab_one_eq_zero (hab : ∀ i, IsHom p V (fun y => ab y i)) : ab 1 = 0 := by
  funext i
  have := (hab i).2 1 V.one_mem 1 V.one_mem
  rw [mul_one] at this
  simpa using this

theorem foxDerivative_one₂ (hab : ∀ i, IsHom p V (fun y => ab y i))
    (hcr : ∀ v ∈ V, ∀ y ∈ V, D (v * y) = D v + th p (ab v) • D y) : D 1 = 0 := by
  have := hcr 1 V.one_mem 1 V.one_mem
  rw [mul_one, ab_one_eq_zero hab, AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus.binomialMonomial_zero, one_smul] at this
  simpa using this

theorem foxDerivative_add_smul_inv (hab : ∀ i, IsHom p V (fun y => ab y i))
    (hcr : ∀ v ∈ V, ∀ y ∈ V, D (v * y) = D v + th p (ab v) • D y) {c : F} (hc : c ∈ V) :
    D c + th p (ab c) • D c⁻¹ = 0 := by
  rw [← hcr c hc c⁻¹ (V.inv_mem hc), mul_inv_cancel, foxDerivative_one₂ hab hcr]

theorem padicPow_mem_and_ab_eq_zero (hV : IsOpen (V : Set F)) (hab : ∀ i, IsHom p V (fun y => ab y i))
    (E : Multiplicative ℤ_[p] →* F) (hE : Continuous E) (h1 : E (Multiplicative.ofAdd 1) ∈ V)
    (h0 : ab (E (Multiplicative.ofAdd 1)) = 0) (u : Multiplicative ℤ_[p]) : E u ∈ V ∧ ab (E u) = 0 := by
  have hEV : ∀ u, E u ∈ V := fun u => cyc_le_of_isOpen_of_mem hV h1 (by
    have := AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂.padicInt_hom_mem_cyc p E hE u; exact this)
  refine ⟨hEV u, funext fun i => ?_⟩
  have := AbsoluteGrothendieck.CrossedHomProP.Lift.padicHomOn_padic_power p V (fun y => ab y i) (hab i) E hE hEV (Multiplicative.toAdd u)
  rw [ofAdd_toAdd] at this
  rw [this, congrFun h0 i]
  simp

end
end
end AbsoluteGrothendieck.TowerFormsPoints.CU
