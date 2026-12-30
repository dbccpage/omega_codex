import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.UniformWeights.GenusStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.Basic
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.InertiaAction

namespace AbsoluteGrothendieck.UniformWeights.DemushkinWeights
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentModules AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.T0 
noncomputable section

variable {p : ℕ} [Fact p.Prime]

section
variable {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  [CompactSpace F]

def weightHomsKilling (ρ : H0 →* MulAut F) (V M : Subgroup F) : Set (V → ℂ_[p]) :=
  {ψ | (∀ u : V, (u : F) ∈ M → ψ u = 0) ∧ ∃ (H : Subgroup (padicInertiaSubgroup p)) (k : ℤ), IsOpen (H : Set (padicInertiaSubgroup p)) ∧
    H ≤ H0 ∧ actionPreservesSubgroup p ρ H V ∧ isCyclotomicEigenHom p ρ V H k ψ}

theorem mem_span_weightHomsKilling (ρ : H0 →* MulAut F) (hp : p ≠ 2) (hG1 : openSubgroupHomologyHodgeTate p H0 F ρ) {V : Subgroup F}
    (hV : IsOpen (V : Set F)) {M : Subgroup F} {HM : Subgroup (padicInertiaSubgroup p)}
    (hHM : IsOpen (HM : Set (padicInertiaSubgroup p))) (hKM : actionPreservesSubgroup p ρ HM M) (φ : V → ℂ_[p])
    (hφ : isContinuousHomToCp p V φ) (h0 : ∀ u : V, (u : F) ∈ M → φ u = 0) :
    φ ∈ Submodule.span ℂ_[p] (weightHomsKilling ρ V M) := by
  classical
  have hD0 := diffQuotientLimitZero_of_ne_two hp
  obtain ⟨H, hHo, hHH0, hK, hsp⟩ := hG1 V hV
  obtain ⟨n, c, ψ, k, hψ, hφψ⟩ := hsp φ hφ
  have hH'o : IsOpen ((H ⊓ HM : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]; exact hHo.inter hHM
  have hcore := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.relations_mem_span_fixed_single_weight hD0 (H ⊓ HM) hH'o (X := {u : V // (u : F) ∈ M}) k
    (fun i x => ψ i x.1)
    (by
      intro σ hσ x
      have hu : ρ ⟨σ, hHH0 hσ.1⟩ ((x.1 : V) : F) ∈ V := (hK ⟨σ, hHH0 hσ.1⟩ hσ.1 _).2 x.1.2
      have hm : ρ ⟨σ, hHH0 hσ.1⟩ ((x.1 : V) : F) ∈ M := (hKM ⟨σ, hHH0 hσ.1⟩ hσ.2 _).2 x.2
      exact ⟨⟨⟨_, hu⟩, hm⟩, fun i => (hψ i).2 ⟨σ, hHH0 hσ.1⟩ hσ.1 x.1 hu⟩) _ c le_rfl
    (by
      intro x
      have h1 : φ x.1 = ∑ i, c i * ψ i x.1 := congrFun hφψ x.1
      rw [← h1]
      exact h0 x.1 x.2)
  obtain ⟨m, f, gg, hsum⟩ := Submodule.mem_span_set'.1 hcore
  have hk0 := fun j : Fin m => (gg j).2.2
  choose k0 hk01 hk02 using hk0
  have hΨ : ∀ j : Fin m, (fun u : V => ∑ i, (gg j).1 i * ψ i u) ∈ weightHomsKilling ρ V M := by
    intro j
    refine ⟨fun u hu => (gg j).2.1 ⟨u, hu⟩, H ⊓ HM, k0 j, hH'o, fun σ hσ => hHH0 hσ.1,
      fun σ hσ => hK σ hσ.1, ⟨continuous_finsetSum _ fun i _ => continuous_const.mul (hψ i).1.1,
        fun u v => ?_⟩, ?_⟩
    · rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [(hψ i).1.2, mul_add]
    · intro σ hσ u h
      rw [padicInertia_smul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [padicInertia_smul_mul, hk02 j σ hσ i, (hψ i).2 σ hσ.1 u h]
      by_cases hi : (gg j).1 i = 0
      · rw [hi, zero_mul, zero_mul, mul_zero]
      · rw [hk01 j i hi]
        ring
  have hφeq : φ = ∑ j, f j • (fun u : V => ∑ i, (gg j).1 i * ψ i u) := by
    funext u
    rw [hφψ, ← hsum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hφeq]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span (hΨ j))

end
end
end AbsoluteGrothendieck.UniformWeights.DemushkinWeights
