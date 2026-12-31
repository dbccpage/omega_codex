import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CuspSections.Logarithm.AffineRepresentation
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DepthTwo.MagnusExpansion.DerivativeExists
namespace AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MagnusFoxCusps AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedSeriesAlgebra
  Filter Topology Matrix
noncomputable section
variable (p : ℕ) [Fact p.Prime]
variable {Hr : Subgroup (padicInertiaSubgroup p)} {κ : padicInertiaSubgroup p → ℤ_[p]}

theorem inertia_smul_zero_and_smul_one (σ : padicInertiaSubgroup p) : σ • (0 : ℂ_[p]) = 0 ∧ σ • (1 : ℂ_[p]) = 1 := by
  have h0 := inertia_smul_padicIntToComplexPadic p σ 0
  have h1 := inertia_smul_padicIntToComplexPadic p σ 1
  rw [show padicIntToComplexPadic p 0 = 0 from map_zero _] at h0
  rw [show padicIntToComplexPadic p 1 = 1 from map_one _] at h1
  exact ⟨h0, h1⟩

theorem log_tri (hp2 : p ≠ 2) (hHr : IsOpen (Hr : Set (padicInertiaSubgroup p)))
    (hκ : ∀ σ ∈ Hr, ∀ τ ∈ Hr, κ (σ * τ) = κ σ + inertiaCyclotomicCharVal p σ * κ τ)
    (hκc : ∀ k : ℕ, ∀ᶠ σ in 𝓝 (1 : padicInertiaSubgroup p), σ ∈ Hr → (p : ℤ_[p]) ^ k ∣ κ σ)
    (Θ : Fin 3 → Fin 3 → ℂ_[p]) (hD : isSenDerivMatrix p Hr (repMatrixComplexPadic p (affineQuadraticRep p κ)) Θ) :
    (∀ i, Θ 0 i = 0) ∧ Θ 1 1 = 1 ∧ Θ 1 2 = 0 ∧ Θ 2 2 = 2 := by
  obtain ⟨Θ2, hD2⟩ := continuousRep_has_derivative p (Fin 2) Hr _ hp2 hHr (log_B2_rep p hκ hκc)
  obtain ⟨Θ1, hD1⟩ := continuousRep_has_derivative p (Fin 1) Hr _ hp2 hHr (log_B1_rep p (Hr := Hr))
  have i0 : padicIntToComplexPadic p 0 = 0 := map_zero _
  have i1 : padicIntToComplexPadic p 1 = 1 := map_one _
  have e1 := log_eig p Hr Hr _ Θ1 hD1 hHr le_rfl (fun _ => 1) (fun σ _ => (inertia_smul_zero_and_smul_one p σ).2) 0
    (fun σ _ => by
      funext i
      fin_cases i
      simp [app_eq, repMatrixComplexPadic, log_B1, i1])
  have e2 := log_eig p Hr Hr _ Θ2 hD2 hHr le_rfl ![0, 1] (fun σ j => by
      fin_cases j
      · exact (inertia_smul_zero_and_smul_one p σ).1
      · exact (inertia_smul_zero_and_smul_one p σ).2) 1
    (fun σ _ => by
      funext i
      fin_cases i <;> simp [app_eq, repMatrixComplexPadic, log_B2, Fin.sum_univ_two, i0])
  have e3 := log_eig p Hr Hr _ Θ hD hHr le_rfl ![0, 0, 1] (fun σ j => by
      fin_cases j
      · exact (inertia_smul_zero_and_smul_one p σ).1
      · exact (inertia_smul_zero_and_smul_one p σ).1
      · exact (inertia_smul_zero_and_smul_one p σ).2) 2
    (fun σ _ => by
      funext i
      fin_cases i <;> simp [app_eq, repMatrixComplexPadic, affineQuadraticRep, Fin.sum_univ_three, i0])
  have n1 := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p (Fin 3) (Fin 1) Hr Hr Hr _ _ Θ Θ1 (fun _ i => if i = 0 then 1 else 0) hHr
    le_rfl le_rfl (fun σ _ j i => by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      fin_cases i <;> simp [repMatrixComplexPadic, affineQuadraticRep, log_B1, i0, i1]) hD hD1
  have n2 := AbsoluteGrothendieck.MagnusFoxCusps.DerivativeNaturality.nat_main p (Fin 3) (Fin 2) Hr Hr Hr _ _ Θ Θ2
    (fun j i => if (j : ℕ) = (i : ℕ) then 1 else 0) hHr
    le_rfl le_rfl (fun σ _ j i => by
      fin_cases j <;> fin_cases i <;>
        simp [repMatrixComplexPadic, affineQuadraticRep, log_B2, Fin.sum_univ_three, Fin.sum_univ_two, i0, i1]) hD hD2
  have a1 := congrFun e1 0
  have a2 := congrFun e2 1
  have a31 := congrFun e3 1
  have a32 := congrFun e3 2
  simp [app_eq] at a1
  simp [app_eq, Fin.sum_univ_two] at a2
  simp [app_eq, Fin.sum_univ_three] at a31 a32
  refine ⟨fun i => ?_, ?_, a31, a32⟩
  · have := n1 0 i
    simp [a1] at this
    exact this
  · have := n2 1 1
    simp [Fin.sum_univ_three, Fin.sum_univ_two, a2] at this
    exact this

theorem log_ker (Θ : Fin 3 → Fin 3 → ℂ_[p])
    (h : (∀ i, Θ 0 i = 0) ∧ Θ 1 1 = 1 ∧ Θ 1 2 = 0 ∧ Θ 2 2 = 2) :
    ∃ u : Fin 3 → ℂ_[p], u 0 = 1 / 2 ∧ infiniteMatrixMulVec p Θ u = 0 := by
  obtain ⟨h0, h11, h12, h22⟩ := h
  refine ⟨![1 / 2, -(Θ 1 0 / 2), -(Θ 2 0 / 2 + Θ 2 1 * -(Θ 1 0 / 2)) / 2], rfl, ?_⟩
  funext i
  fin_cases i
  · simp [app_eq, h0]
  · simp [app_eq, Fin.sum_univ_three, h11, h12]
    ring
  · simp [app_eq, Fin.sum_univ_three, h22]
    ring

end
end AbsoluteGrothendieck.TruncatedMagnusSeries.TruncatedLogarithm₂
