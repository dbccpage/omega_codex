import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.VertexGaloisAction.OpenSubgroupTransfer
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroAndOpenSubgroups.EquivariantQuotient.Basic

namespace AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.SenOperatorClosedSurface AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProPTreeDecomposition
  AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.CuspedSurfaceGroupWeights.CuspGroups₂
noncomputable section
variable (p : ℕ) [Fact p.Prime]

section
variable {H0 H2 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
  (ρ : H0 →* MulAut F) {D : Subgroup F} (ρ2 : H2 →* MulAut D)
  (hcore : ∀ U' : Subgroup D, IsOpen (U' : Set D) →
    ∃ HU : Subgroup (padicInertiaSubgroup p), IsOpen (HU : Set (padicInertiaSubgroup p)) ∧ HU ≤ H2 ∧ actionPreservesSubgroup p ρ2 HU U' ∧
      ∀ φ : U' → ℂ_[p], isContinuousHomToCp p U' φ → φ ∈ Submodule.span ℂ_[p] (restrictedEigenHoms p ρ ρ2 U' HU))
include hcore

theorem eigenHoms_span_twisted_action : openSubgroupHomologyHodgeTate p H2 D ρ2 := by
  intro U' hU'
  obtain ⟨HU, hHUo, hHU2, hKU, hsp⟩ := hcore U' hU'
  refine ⟨HU, hHUo, hHU2, hKU, fun φ hφ => ?_⟩
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.1 (hsp φ hφ)
  choose k hk _ using fun i => (g i).2
  refine ⟨n, c, fun i => (g i : U' → ℂ_[p]), k, fun i => hk i, ?_⟩
  rw [← hsum]
  funext u
  simp [Finset.sum_apply]

theorem w01_of (hp : p ≠ 2) (hW : OnlyWeightsZeroOne p ρ) : OnlyWeightsZeroOne p ρ2 := by
  classical
  intro V' H k φ hV' hH hH2 hφ0 hφ
  obtain ⟨HU, hHUo, hHU2, hKU, hsp⟩ := hcore V' hV'
  obtain ⟨n, c, g, hsum⟩ := Submodule.mem_span_set'.1 (hsp φ hφ.1)
  choose kk hkk hkV using fun i => (g i).2
  have hD0 := diffQuotientLimitZero_of_ne_two hp
  have hHo : IsOpen ((H ⊓ HU : Subgroup (padicInertiaSubgroup p)) : Set (padicInertiaSubgroup p)) := by
    rw [Subgroup.coe_inf]
    exact hH.inter hHUo
  let r : Fin (n + 1) → V' → ℂ_[p] := Fin.cons φ fun i => (g i : V' → ℂ_[p])
  let wt : Fin (n + 1) → ℤ := Fin.cons k kk
  let c' : Fin (n + 1) → ℂ_[p] := Fin.cons 1 fun i => -c i
  have hrel : ∀ x, ∑ i, c' i * r i x = 0 := by
    intro x
    rw [Fin.sum_univ_succ]
    have h1 := congrFun hsum x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    simp only [c', r, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, Finset.sum_neg_distrib, h1]
    ring
  have hcr := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.relations_mem_span_fixed_single_weight hD0 (H ⊓ HU) hHo (X := V') wt r (by
      intro σ hσ x
      have hx : ρ2 ⟨σ, hHU2 hσ.2⟩ (x : D) ∈ V' := (hKU ⟨σ, hHU2 hσ.2⟩ hσ.2 x).2 x.2
      refine ⟨⟨_, hx⟩, fun i => ?_⟩
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hφ.2 ⟨σ, hHU2 hσ.2⟩ hσ.1 x hx
      · exact (hkk j).2 ⟨σ, hHU2 hσ.2⟩ hσ.2 x hx) (n + 1) c'
    ((Finset.card_filter_le _ _).trans (by simp)) hrel
  obtain ⟨m, lam, dd, hdd⟩ := Submodule.mem_span_set'.1 hcr
  have h0 : ∑ i, lam i * (dd i : Fin (n + 1) → ℂ_[p]) 0 = 1 := by
    have := congrFun hdd 0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]
    rfl
  obtain ⟨i0, hi0⟩ : ∃ i0, (dd i0 : Fin (n + 1) → ℂ_[p]) 0 ≠ 0 := by
    by_contra hno
    push Not at hno
    simp [hno] at h0
  obtain ⟨hdrel, k0, hk0, -⟩ := (dd i0).2
  have hkk0 : k = k0 := hk0 0 hi0
  by_contra hk01
  apply hφ0
  have hgz : ∀ j, (dd i0 : Fin (n + 1) → ℂ_[p]) j.succ ≠ 0 → (g j : V' → ℂ_[p]) = 0 := by
    intro j hj
    by_contra hg
    obtain ⟨V, Hh, Ψ, hVo, hHho, hHh0, hΨ0, hΨ⟩ := hkV j hg
    have e : kk j = k := (hk0 j.succ hj).trans hkk0.symm
    rw [e] at hΨ
    exact hk01 (hW V Hh k Ψ hVo hHho hHh0 hΨ0 hΨ)
  funext x
  have h1 := hdrel x
  rw [Fin.sum_univ_succ] at h1
  have h2 : ∀ j : Fin n, (dd i0 : Fin (n + 1) → ℂ_[p]) j.succ * r j.succ x = 0 := by
    intro j
    by_cases hj : (dd i0 : Fin (n + 1) → ℂ_[p]) j.succ = 0
    · rw [hj, zero_mul]
    · have := congrFun (hgz j hj) x
      simp only [r, Fin.cons_succ, Pi.zero_apply] at this ⊢
      rw [this, mul_zero]
  simp only [h2, Finset.sum_const_zero, add_zero] at h1
  simp only [r, Fin.cons_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left hi0
end

end
end AbsoluteGrothendieck.ClosedSurfaceGroups.VertexGaloisAction
