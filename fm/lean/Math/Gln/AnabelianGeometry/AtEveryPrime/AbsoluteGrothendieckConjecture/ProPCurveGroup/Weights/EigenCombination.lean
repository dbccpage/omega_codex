import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.Weights.EigenCombination
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.WeightsWellDefined

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ProcyclicUniformWeights.UniformWeights₂ AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.WeightOneMultiplicity₂

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F}

theorem exists_weight_eq_of_eigenHom_eq_sum_atEveryPrime (hp : 2 ≤ p) {H : Subgroup (padicInertiaSubgroup p)} (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hH0 : H ≤ H0)
    {k : ℤ} {φ : (⊤ : Subgroup F) → ℂ_[p]} (h0 : φ ≠ 0) (hφ : isCyclotomicEigenHom p ρ ⊤ H k φ) {n : ℕ}
    (c : Fin n → ℂ_[p]) (ψ : Fin n → (⊤ : Subgroup F) → ℂ_[p]) (w : Fin n → ℤ)
    (hψ : ∀ i, isCyclotomicEigenHom p ρ ⊤ H (w i) (ψ i)) (he : φ = fun u => ∑ i, c i * ψ i u) : ∃ i, w i = k := by
  classical
  by_contra hne
  have hcore := AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.EquivariantQuotient.relations_mem_span_fixed_single_weight (diffQuotientLimitZero_holds_atEveryPrime hp) H hH (X := (⊤ : Subgroup F))
    (Fin.cons k w : Fin (n + 1) → ℤ) (Fin.cons φ ψ : Fin (n + 1) → (⊤ : Subgroup F) → ℂ_[p])
    (by
      intro σ hσ z
      refine ⟨⟨ρ ⟨σ, hH0 hσ⟩ (z : F), Subgroup.mem_top _⟩, fun i => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) i
      · exact hφ.2 ⟨σ, hH0 hσ⟩ hσ z (Subgroup.mem_top _)
      · exact (hψ i).2 ⟨σ, hH0 hσ⟩ hσ z (Subgroup.mem_top _))
    _ (Fin.cons 1 (fun i => - c i) : Fin (n + 1) → ℂ_[p]) le_rfl
    (by
      intro z
      have := congrFun he z
      simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, neg_mul, Finset.sum_neg_distrib]
      rw [this]
      ring)
  have hle := (Submodule.span_le (p := LinearMap.ker (LinearMap.proj (R := ℂ_[p])
    (φ := fun _ : Fin (n + 1) => ℂ_[p]) 0))).2 ?_ hcore
  · have h1 := LinearMap.mem_ker.1 hle
    simp at h1
  · rintro d ⟨hd, k0, hk0, -⟩
    refine LinearMap.mem_ker.2 ?_
    show d 0 = 0
    by_contra hd0
    have hk : k = k0 := hk0 0 hd0
    have hz : ∀ i : Fin n, d i.succ = 0 := fun i => by
      by_contra hi
      exact hne ⟨i, (hk0 i.succ hi).trans hk.symm⟩
    apply h0
    funext z
    have := hd z
    simp only [Fin.sum_univ_succ, Fin.cons_zero, hz, zero_mul, Finset.sum_const_zero, add_zero] at this
    exact (mul_eq_zero.1 this).resolve_left hd0

end

end AbsoluteGrothendieck.CurveSurfaceGroup
