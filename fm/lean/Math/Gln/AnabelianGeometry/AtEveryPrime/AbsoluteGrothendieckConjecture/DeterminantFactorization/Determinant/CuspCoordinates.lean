import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.Determinant.CuspCoordinates
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.PuncturedSurfaceWeights.Statement

namespace AbsoluteGrothendieck.DeterminantFactorization.De
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {F : Type} [Group F] [TopologicalSpace F]
variable [IsTopologicalGroup F] [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F]

theorem cusps_of_isFoxMatrixOfAction_atEveryPrime {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F) {g n : ℕ} {α β : Fin g → F}
    {x : Fin n → F} (hyp : MarkedGaloisHypothesesAtEveryPrime p H0 F ρ α β x) {d : ℕ} {b : Fin d → (⊤ : Subgroup F)}
    (hb : IsFreeProPBasis p ⊤ d b) {a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]}
    {U : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) (padicIntMvPowerSeries p d)} (hFox : IsFoxMatrixOfAction p ρ b a U)
    {xv : Fin n → Fin d → ℤ_[p]} (hC : Coord p b x xv) : Cusps p H0 a xv := by
  classical
  obtain ⟨δ, hδ, hδb, -⟩ := exists_dual_basis_isHom_top hb
  have hxv : ∀ c i, δ i (x c) = xv c i := fun c i => coord_dual hδ hδb hC c i
  refine ⟨⟨?_, fun t ht => ?_⟩, fun σ hσ c => ?_⟩
  · funext i
    rw [Finset.sum_apply, Pi.zero_apply]
    simp only [← hxv]
    exact sum_x hyp.2.1 (hδ i)
  · obtain ⟨l, hl, hlx⟩ := exists_isHom_cusp_values_of_sum_eq_zero hyp.2.1 t ht
    refine ⟨fun i => l (b i), fun c => ?_⟩
    rw [← hlx c, hC l hl c, dotProduct]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · set σ' : H0 := ⟨σ, hσ⟩
    have hAct : Continuous fun z : F => ρ σ' z :=
      hyp.1.2.2.2.2.1.comp (Continuous.prodMk continuous_const continuous_id)
    funext j
    have hlj : IsHom p ⊤ (fun z => δ j (ρ σ' z)) := by
      obtain ⟨hc, ha⟩ := continuous_and_map_mul_of_isHom_top (hδ j)
      refine ⟨(hc.comp hAct).continuousOn, fun y _ y' _ => ?_⟩
      simp only [map_mul, ha]
    have e1 := hC _ hlj c
    have e2 : ∀ i, δ j (ρ σ' (b i)) = a σ i j := by
      intro i
      rw [hFox.2.1 σ' (δ j) (hδ j) i]
      simp [hδb, σ']
    simp only [e2] at e1
    have e3 : (xv c ᵥ* a σ) j = ∑ i, xv c i * a σ i j := rfl
    rw [e3, ← e1, Pi.smul_apply, smul_eq_mul, ← hxv c j]
    obtain ⟨e, he, he1, hρ⟩ := hyp.2.2 c
    obtain ⟨s, hs⟩ := hρ σ'
    rw [hs, AbsoluteGrothendieck.GenusZeroAndOpenSubgroups.GenusZeroStructure.z0_conj p (hδ j), ← he1]
    exact isHom_apply_ofAdd_eq_mul (hδ j) e he _

end

end

end AbsoluteGrothendieck.DeterminantFactorization.De
