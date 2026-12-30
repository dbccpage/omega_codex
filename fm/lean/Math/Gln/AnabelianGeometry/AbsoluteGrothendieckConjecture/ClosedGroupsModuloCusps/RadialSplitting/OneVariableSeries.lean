import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.EulerOperator.LeafRestrictionValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.HolomorphicRing
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataSplitting.EigensectionClasses.Basic

namespace AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.T0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.OpenSubgroupModule.GaussPointLeaf AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {CC : Type} [NontriviallyNormedField CC] [CharZero CC] {h : ℕ}

def e1_u : Unit ≃ Fin (0 + 1) := ⟨fun _ => 0, fun _ => (), fun _ => rfl, fun a => Subsingleton.elim (α := Fin 1) _ a⟩

def oneVariableSeriesEquiv (CC : Type) [Field CC] : PowerSeries CC ≃+* PS 0 CC := (MvPowerSeries.renameEquiv CC e1_u).toRingEquiv

theorem e1_single (I : Fin (0 + 1) →₀ ℕ) : I = Finsupp.single 0 (I 0) := Finsupp.unique_single (α := Fin 1) I

theorem coeff_oneVariableSeriesEquiv (f : PowerSeries CC) (I : Fin (0 + 1) →₀ ℕ) :
    MvPowerSeries.coeff I (oneVariableSeriesEquiv CC f) = PowerSeries.coeff (I 0) f := by
  have := MvPowerSeries.coeff_embDomain_rename e1_u.toEmbedding f (Finsupp.single () (I 0))
  rw [Finsupp.embDomain_single] at this
  conv_lhs => rw [e1_single I]
  exact this

theorem oneVariableSeriesEquiv_X : oneVariableSeriesEquiv CC PowerSeries.X = MvPowerSeries.X 0 := MvPowerSeries.rename_X _ _
theorem oneVariableSeriesEquiv_C (c : CC) : oneVariableSeriesEquiv CC (PowerSeries.C c) = MvPowerSeries.C c := MvPowerSeries.rename_C _ _

theorem oneVariableSeriesEquiv_exp (y : Fin (0 + 1) → CC) : oneVariableSeriesEquiv CC (es (y 0)) = ex y := by
  ext I
  rw [coeff_oneVariableSeriesEquiv, coeff_expSeries, Fin.prod_univ_succ]
  simp [es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp, div_eq_mul_inv]

theorem oneVariableSeriesEquiv_X_mul_derivative (w : Fin (0 + 1) → ℤ) (hw : w 0 = 1) (f : PowerSeries CC) :
    oneVariableSeriesEquiv CC (PowerSeries.X * PowerSeries.derivative (R := CC) f) = WeightedEulerOperator w (oneVariableSeriesEquiv CC f) := by
  ext I
  rw [coeff_seriesEuler, coeff_oneVariableSeriesEquiv, coeff_oneVariableSeriesEquiv, Fin.sum_univ_succ]
  rcases hI : I 0 with _ | n
  · simp
  · simp [hw, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]

theorem isRestricted_oneVariableSeriesEquiv_iff (r : Fin (0 + 1) → ℝ) (g : PowerSeries CC) :
    MvPowerSeries.IsRestricted r (oneVariableSeriesEquiv CC g) ↔ Conv (r 0) g := by
  let e : (Fin (0 + 1) →₀ ℕ) ≃ ℕ := ⟨fun I => I 0, fun n => Finsupp.single 0 n, fun I => (e1_single I).symm,
    fun n => by simp⟩
  have e1 : (fun I : Fin (0 + 1) →₀ ℕ => ‖MvPowerSeries.coeff I (oneVariableSeriesEquiv CC g)‖ * I.prod (r · ^ ·)) =
      (fun n : ℕ => ‖PowerSeries.coeff n g‖ * r 0 ^ n) ∘ e := funext fun I => by
    rw [coeff_oneVariableSeriesEquiv, finsupp_prod_pow_eq_prod, Fin.prod_univ_succ]
    simp [e]
  rw [MvPowerSeries.IsRestricted, Conv, e1, ← Nat.cofinite_eq_atTop]
  refine ⟨fun h1 => ?_, fun h1 => h1.comp e.injective.tendsto_cofinite⟩
  have := h1.comp e.symm.injective.tendsto_cofinite
  rwa [Function.comp_assoc, e.self_comp_symm] at this

theorem e1_res_Le {m : ℕ} {r : Fin (m + 1) → ℝ} {g : PS m CC} (hg : MvPowerSeries.IsRestricted r g) :
    ∃ K, HasGaussNormLe r g K := by
  obtain ⟨K, hK⟩ := hg.bddAbove_range_of_cofinite
  exact ⟨K, hg, fun I => by rw [← finsupp_prod_pow_eq_prod]; exact hK ⟨I, rfl⟩⟩

theorem oneVariableSeriesEquiv_mem_holomorphic_iff [IsUltrametricDist CC] (β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC) (r : Fin (0 + 1) → ℝ)
    (hr : 0 ≤ r 0) (f : PowerSeries CC) : oneVariableSeriesEquiv CC f ∈ HolomorphicFunctions β r ↔ IsHolomorphicOverRadius (β 0) (r 0) f := by
  classical
  have hr' : ∀ i, 0 ≤ r i := fun i => by rwa [Subsingleton.elim (α := Fin 1) i 0]
  constructor
  · rintro ⟨K, T, g, e, hg⟩
    let j : (Fin (0 + 1) → Fin h → ℤ_[p]) ≃ (Fin h → ℤ_[p]) := Equiv.funUnique (Fin 1) _
    refine ⟨T.map j.toEmbedding, fun a => (oneVariableSeriesEquiv CC).symm (g (j.symm a)), (oneVariableSeriesEquiv CC).injective ?_, fun a ha => ?_⟩
    · rw [e, Finset.sum_map, map_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_mul, RingEquiv.apply_symm_apply, ← oneVariableSeriesEquiv_exp]
      simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
      rfl
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      rw [← isRestricted_oneVariableSeriesEquiv_iff, RingEquiv.apply_symm_apply]
      simpa only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply] using (hg b hb).1
  · rintro ⟨T, g, rfl, hg⟩
    rw [map_sum]
    refine Finset.sum_induction _ (· ∈ HolomorphicFunctions β r) (fun a b ⟨K, ha⟩ ⟨L, hb⟩ => ⟨_, HLe_add hr' ha hb⟩)
      ⟨0, HLe_zero⟩ fun a ha => ?_
    obtain ⟨K, hK⟩ := e1_res_Le ((isRestricted_oneVariableSeriesEquiv_iff r _).mpr (hg a ha))
    rw [map_mul, oneVariableSeriesEquiv_exp fun i => β i a]
    exact ⟨K, HLe_ex (fun _ => a) hK⟩

theorem oneVariableSeriesEquiv_restriction (io : ℂ_[p] →+* CC) (β : Fin (0 + 1) → (Fin h → ℤ_[p]) → CC) (f : padicComplexPowerSeries p h) :
    oneVariableSeriesEquiv CC (onS io (β 0) f) = onL io β f := by
  have e : ∀ g : PowerSeries CC, oneVariableSeriesEquiv CC g = MvPowerSeries.subst (MvPowerSeries.X ∘ e1_u : Unit → PS 0 CC) g :=
    fun g => MvPowerSeries.rename_eq_subst _ g
  have hs : MvPowerSeries.HasSubst (fun i : Fin h => (es (β 0 (Pi.single i 1)) - 1 : PowerSeries CC)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun i => by
      show PowerSeries.constantCoeff _ = 0
      rw [map_sub, W71.Ch.eigensection_constantCoeff_es, map_one, sub_self]
  rw [e, onL, onS, MvPowerSeries.subst_comp_subst_apply hs (MvPowerSeries.HasSubst.X_comp _)]
  refine congrArg (fun Y => MvPowerSeries.subst Y _) (funext fun l => ?_)
  rw [← e, map_sub, map_one, oneVariableSeriesEquiv_exp fun i => β i (Pi.single l 1)]

end
end AbsoluteGrothendieck.ClosedSurfaceClasses.RadialSplitting
