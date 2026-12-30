import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.SemisimpleJets.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.RelationModule.RelationSpan
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.JetFunctionals.Continuity

namespace AbsoluteGrothendieck.OpenSubgroupModule.JetA
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.Jet MvPowerSeries
open AbsoluteGrothendieck.L0 (shift)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def translatedFunctional {h R : ℕ} {ζ : Fin h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1)
    (l : (Fin R → padicComplexPowerSeries p h) →ₗ[ℂ_[p]] ℂ_[p]) : (Fin R → padicIntMvPowerSeries p h) →+ ℂ_[p] :=
  AddMonoidHom.mk' (fun x => l fun r => iwasawaShiftRingHom hζ (x r)) fun x y => by
    rw [← map_add]
    congr 1
    funext r
    exact map_add _ _ _

theorem pr_projectionLift_eq (X : Ctx p) (y : X.F) : X.pr (projectionLift p X y) = y := by
  have hy : ∃ z, X.pr z = y := X.lift.2.2.2.1 y
  rw [projectionLift, dif_pos hy]
  exact hy.choose_spec

section
variable {M : Dat p} {ζ : Fin M.h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {j : ℕ}
  {l : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p]} (hl : ∀ x ∈ relationJetSubmodule p M ζ j, l x = 0)
include hl

theorem functional_eq_zero_of_low_coeff_eq_zero (x : Fin M.R → padicComplexPowerSeries p M.h) (hx : ∀ r I, Finsupp.degree I < j → coeff I (x r) = 0) : l x = 0 :=
  hl x (Submodule.subset_span ⟨0, fun r I hI => by simpa using hx r I hI⟩)

theorem translatedFunctional_smul_eq_zero_of_order {P : padicIntMvPowerSeries p M.h} {m : ℕ} (hP : (m : ℕ∞) ≤ (iwasawaShiftRingHom hζ P).order) (hm : j ≤ m)
    (x : Fin M.R → padicIntMvPowerSeries p M.h) : translatedFunctional hζ l (P • x) = 0 := by
  refine functional_eq_zero_of_low_coeff_eq_zero hl _ fun r I hI => coeff_of_lt_order ?_
  rw [Pi.smul_apply, smul_eq_mul, map_mul]
  refine lt_of_lt_of_le ?_ ((hP.trans le_self_add).trans le_order_mul)
  exact_mod_cast hI.trans_le hm

theorem translatedFunctional_eq_zero_of_mem_span {x : Fin M.R → padicIntMvPowerSeries p M.h} (hx : x ∈ Submodule.span (padicIntMvPowerSeries p M.h) (Set.range M.ρ)) :
    translatedFunctional hζ l x = 0 := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hx
  refine hl _ (Submodule.subset_span ⟨fun k => iwasawaShiftRingHom hζ (c k), fun r I _ => ?_⟩)
  congr 1
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul, shZ_apply]
end

section
variable {X : Ctx p} {M : Mod X} {ζ : Fin M.h → ℂ_[p]} (hζ : ∃ k : ℕ, ∀ i, ζ i ^ p ^ k = 1) {j : ℕ}
  {l : (Fin M.R → padicComplexPowerSeries p M.h) →ₗ[ℂ_[p]] ℂ_[p]} (hl : ∀ x ∈ relationJetSubmodule p M.toDat ζ j, l x = 0)

theorem foxDerivation_mul {v y : X.Ph} (hv : X.pr v ∈ M.V) (hy : X.pr y ∈ M.V) :
    M.D (v * y) = M.D v + th p (M.ab (X.pr v)) • M.D y := M.fox.1 v hv y hy

include hl
theorem translatedFunctional_derivation_eq_of_pr_eq {z w : X.Ph} (hz : X.pr z ∈ M.V) (e : X.pr z = X.pr w) (P : padicIntMvPowerSeries p M.h) :
    translatedFunctional hζ l (P • M.D w) = translatedFunctional hζ l (P • M.D z) := by
  have h1 : X.pr (z⁻¹ * w) = 1 := by rw [map_mul, map_inv, e, inv_mul_cancel]
  have h2 := AbsoluteGrothendieck.OpenSubgroupModule.Rel.foxDerivation_mem_span_relations X M.V M.V_open M.pair M.fox M.cos _ h1
  have h3 : (fun k => M.D (M.q k * AbsoluteGrothendieck.SenOperatorDepthTwo.w21_x X.gen * (M.q k)⁻¹)) = M.ρ := funext fun k => (M.ρ_eq k).symm
  rw [h3] at h2
  have h4 := foxDerivation_mul (M := M) (y := z⁻¹ * w) hz (by rw [h1]; exact M.V.one_mem)
  rw [mul_inv_cancel_left] at h4
  rw [h4, smul_add, map_add, translatedFunctional_eq_zero_of_mem_span hζ hl (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ h2)), add_zero]

theorem translatedFunctional_derivation_cocycle {v y : X.F} (hv : v ∈ M.V) (hy : y ∈ M.V) (P : padicIntMvPowerSeries p M.h) :
    translatedFunctional hζ l (P • M.D (projectionLift p X (v * y))) - translatedFunctional hζ l (P • M.D (projectionLift p X y)) =
      translatedFunctional hζ l (P • M.D (projectionLift p X v)) + translatedFunctional hζ l ((P * (th p (M.ab v) - 1)) • M.D (projectionLift p X y)) := by
  have hv' : X.pr (projectionLift p X v) ∈ M.V := by rwa [pr_projectionLift_eq]
  have hy' : X.pr (projectionLift p X y) ∈ M.V := by rwa [pr_projectionLift_eq]
  have e : X.pr (projectionLift p X v * projectionLift p X y) = X.pr (projectionLift p X (v * y)) := by
    simp only [map_mul, pr_projectionLift_eq]
  rw [translatedFunctional_derivation_eq_of_pr_eq hζ hl (by rw [map_mul]; exact M.V.mul_mem hv' hy') e P, foxDerivation_mul hv' hy', pr_projectionLift_eq, smul_add,
    map_add, mul_sub, mul_one, sub_smul, map_sub, mul_smul, add_sub_assoc]

open Classical in
theorem continuous_extend_translatedFunctional : Continuous fun y : X.F => if y ∈ M.V then translatedFunctional hζ l (M.D (projectionLift p X y)) else 0 := by
  have hq : Topology.IsQuotientMap X.pr :=
    (X.lift.2.2.1.isClosedMap).isQuotientMap X.lift.2.2.1 X.lift.2.2.2.1
  rw [hq.continuous_iff]
  have hWo : IsOpen ((M.V.comap X.pr : Subgroup X.Ph) : Set X.Ph) := M.V_open.preimage X.lift.2.2.1
  have hWc := Subgroup.isClosed_of_isOpen _ hWo
  have hc : Continuous fun z : M.V.comap X.pr => translatedFunctional hζ l (M.D z) :=
    continuous_jetFunctional_iwasawaShift hζ l (functional_eq_zero_of_low_coeff_eq_zero hl) (fun z : M.V.comap X.pr => M.D z) M.fox.2.2.2.1
  rw [← continuousOn_univ, ← Set.union_compl_self ((M.V.comap X.pr : Subgroup X.Ph) : Set X.Ph)]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hWc hWo.isClosed_compl
  · rw [continuousOn_iff_continuous_restrict]
    refine hc.congr fun z => ?_
    have hz : X.pr z ∈ M.V := z.2
    have := translatedFunctional_derivation_eq_of_pr_eq hζ hl hz (pr_projectionLift_eq X (X.pr z)).symm 1
    rw [one_smul, one_smul] at this
    show _ = if X.pr z ∈ M.V then _ else _
    rw [if_pos hz, this]
  · refine (continuousOn_const (c := (0 : ℂ_[p]))).congr fun z hz => ?_
    exact if_neg hz
end

end
end AbsoluteGrothendieck.OpenSubgroupModule.JetA
