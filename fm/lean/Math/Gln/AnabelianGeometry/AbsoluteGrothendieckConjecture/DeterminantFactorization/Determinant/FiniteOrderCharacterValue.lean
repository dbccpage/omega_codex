import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.SemilinearIdentity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.TriangularMatrix
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.BasisValues
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.Weights.CoboundariesAndFixingGroup
namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.CrossedHomWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem chiPow_prod (σ : padicInertiaSubgroup p) {r : ℕ} (ks : Fin r → ℤ) :
    ∏ i, cyclotomicCharPow p σ (ks i) = cyclotomicCharPow p σ (∑ i, ks i) := by
  simp only [cyclotomicCharPow]
  rw [← map_prod, ← Units.coe_prod, zpow_sum_eq_prod_zpow]

theorem exists_det_ev_mul_eq_cyclotomicCharPow_mul_smul {H0 : Subgroup (padicInertiaSubgroup p)} {F : Type} [Group F] [TopologicalSpace F]
    [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]
    (ρ : H0 →* MulAut F) {d : ℕ} {b : Fin d → (⊤ : Subgroup F)} (hb : IsFreeProPBasis p ⊤ d b)
    {a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]} {U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d)}
    (hFox : IsFoxMatrixOfAction p ρ b a U) (ψ : (⊤ : Subgroup F) →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p ⊤ ψ) {r : ℕ}
    {ks : Fin r → ℤ} (hW : HasCohomologyWeights p ρ ⊤ ψ r ks) :
    ∃ H' : Subgroup (padicInertiaSubgroup p), IsOpen (H' : Set (padicInertiaSubgroup p)) ∧ H' ≤ H0 ∧ ∃ l : ℂ_[p], l ≠ 0 ∧
      ∀ σ ∈ H', (Matrix.of fun i j => ev p (fun k => (ψ (b k) : ℂ_[p])) (U σ i j)).det * l =
        cyclotomicCharPow p σ (∑ i, ks i) * σ • l := by
  classical
  obtain ⟨-, n, hn⟩ := id hψ
  obtain ⟨H, hHo, hHH0, hKC, φ, hφZ, hφli, hφsp, hφtw⟩ := hW
  refine ⟨H ⊓ cyclotomicCongruenceSubgroupSucc p n, by rw [Subgroup.coe_inf]; exact hHo.inter (cyclotomicCongruenceSubgroupSucc_open p n),
    fun σ hσ => hHH0 hσ.1, ?_⟩
  set M : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℂ_[p] :=
    fun σ => Matrix.of fun i j => ev p (fun k => (ψ (b k) : ℂ_[p])) (U σ i j) with hM
  let T : padicInertiaSubgroup p → ℂ_[p] →+* ℂ_[p] := fun σ => MulSemiringAction.toRingHom (padicInertiaSubgroup p) ℂ_[p] σ
  have hT : ∀ σ x, T σ x = σ • x := fun _ _ => rfl
  have hfox : ∀ σ (hσ : σ ∈ H ⊓ cyclotomicCongruenceSubgroupSucc p n), ∀ φ' ∈ crossedHomSubmodule p ⊤ ψ,
      (fun j => φ' (b j)) ᵥ* M σ = fun j => φ' ⟨ρ ⟨σ, hHH0 hσ.1⟩ (b j), Subgroup.mem_top _⟩ := by
    intro σ hσ φ' hφ'
    funext j
    rw [hFox.2.2 ⟨σ, hHH0 hσ.1⟩ ψ hψ φ' hφ' j]
    rfl
  have htw : ∀ σ (hσ : σ ∈ H ⊓ cyclotomicCongruenceSubgroupSucc p n) i, ∃ t : ℂ_[p], ∀ j,
      φ i ⟨ρ ⟨σ, hHH0 hσ.1⟩ (b j), Subgroup.mem_top _⟩ =
        cyclotomicCharPow p σ (ks i) * σ • φ i (b j) + t * ((ψ (b j) : ℂ_[p]) - 1) := by
    intro σ hσ i
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp (hφtw ⟨σ, hHH0 hσ.1⟩ hσ.1 i)
    refine ⟨t, fun j => ?_⟩
    have := congrFun ht (b j)
    simp only [twistedEquivarianceDefect, dif_pos (Subgroup.mem_top _), Pi.smul_apply, smul_eq_mul] at this
    linear_combination -this
  have hfixψ : ∀ σ ∈ H ⊓ cyclotomicCongruenceSubgroupSucc p n, ∀ j,
      σ • ((ψ (b j) : ℂ_[p]) - 1) = (ψ (b j) : ℂ_[p]) - 1 := by
    intro σ hσ j
    rw [← hT, map_sub, map_one, hT, cyclotomicCongruenceSubgroupSucc_fix p n σ hσ.2 _
      (by rw [← Units.val_pow_eq_pow_val, hn, Units.val_one])]
  have hlast : ∀ σ (hσ : σ ∈ H ⊓ cyclotomicCongruenceSubgroupSucc p n), ∀ j,
      (ψ ⟨ρ ⟨σ, hHH0 hσ.1⟩ (b j), Subgroup.mem_top _⟩ : ℂ_[p]) - 1 = σ • ((ψ (b j) : ℂ_[p]) - 1) := by
    intro σ hσ j
    rw [hKC.2 ⟨σ, hHH0 hσ.1⟩ hσ.1 (b j) (Subgroup.mem_top _), ← hT, ← hT, map_sub, map_one]
  by_cases hψ1 : ψ = 1
  · subst hψ1
    obtain ⟨hli, hsp⟩ := homBasisValues_linearIndependent_and_span hb hφZ hφsp hφli hψ
    obtain ⟨l, hl0, hl⟩ := det_mul_eq_prod_diag_mul_of_blockTriangular _ hli hsp
    refine ⟨l, hl0, fun σ hσ => ?_⟩
    rw [hl (T σ) (M σ) (Matrix.diagonal fun i => cyclotomicCharPow p σ (ks i))
      (Matrix.blockTriangular_diagonal _) ?_]
    · simp only [Matrix.diagonal_apply_eq, chiPow_prod, hT]
    · intro i
      rw [hfox σ hσ (φ i) (hφZ i)]
      have hs : (∑ i', Matrix.diagonal (fun i => cyclotomicCharPow p σ (ks i)) i i' •
          fun j => T σ (φ i' (b j))) = cyclotomicCharPow p σ (ks i) • fun j => T σ (φ i (b j)) := by
        simp only [Matrix.diagonal_apply, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
      rw [hs]
      funext j
      obtain ⟨t, ht⟩ := htw σ hσ i
      rw [ht j]
      simp [hT]
  · obtain ⟨hli, hsp⟩ := crossedHomBasisRows_linearIndependent_and_span hb ψ hψ hψ1 hφZ hφli hφsp
    obtain ⟨l, hl0, hl⟩ := det_mul_eq_prod_diag_mul_of_blockTriangular _ hli hsp
    refine ⟨l, hl0, fun σ hσ => ?_⟩
    choose t ht using htw σ hσ
    rw [hl (T σ) (M σ) (borderedDiagonalMatrix (fun i => cyclotomicCharPow p σ (ks i)) t) (D_tri _ _) ?_]
    · rw [borderedDiagonalMatrix_prod_diag, chiPow_prod]
      rfl
    · intro c
      induction c using Fin.lastCases with
      | last =>
        rw [D_sum_l]
        simp only [crossedHomBasisRows, Fin.snoc_last]
        rw [hfox σ hσ _ (psi1_Z ψ hψ)]
        funext j
        exact hlast σ hσ j
      | cast i =>
        rw [D_sum_c]
        simp only [crossedHomBasisRows, Fin.snoc_castSucc, Fin.snoc_last]
        rw [hfox σ hσ _ (hφZ i)]
        funext j
        rw [ht i j]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hT, hfixψ σ hσ j]

end
end AbsoluteGrothendieck.DeterminantFactorization.De
