import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.Statements
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.LinearIndependence
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.TorsionDensity.VanishingCombination

noncomputable section

open Classical

namespace PadicSections.G.MatrixCombinationVanishing

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ZarhinThetaJacobians Matrix PadicSections.G.PadicLinearIndependence PadicSections.G.HomMatrixVanishing

theorem matrix_eq_zero_of_norm_mulVec_le_one {l : ℕ} [Fact l.Prime] {n n' : Type} [Fintype n] [Fintype n'] (A : Matrix n' n ℚ_[l])
    (hA : ∀ x : n → ℚ_[l], ∀ i, ‖(A *ᵥ x) i‖ ≤ 1) : A = 0 := by
  ext i j
  by_contra hij
  have h := hA (Pi.single j ((A i j)⁻¹ * (l : ℚ_[l])⁻¹)) i
  have hv : (A *ᵥ Pi.single j ((A i j)⁻¹ * (l : ℚ_[l])⁻¹)) i = A i j * ((A i j)⁻¹ * (l : ℚ_[l])⁻¹) := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hv] at h
  simp only [Matrix.zero_apply] at hij
  rw [← mul_assoc, mul_inv_cancel₀ hij, one_mul, norm_inv, Padic.norm_p, inv_inv] at h
  have : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  linarith

theorem sum_zsmul_mulVec_rect {l : ℕ} [Fact l.Prime] {n n' : Type} [Fintype n] {R : ℕ}
    (g : Fin R → ℤ) (M : Fin R → Matrix n' n ℚ_[l]) (v : n → ℚ_[l]) :
    (∑ j, g j • M j) *ᵥ v = ∑ j, g j • (M j *ᵥ v) := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Matrix.add_mulVec, Matrix.smul_mulVec, ih]

theorem hom_eq_zero_of_matrix_sum_eq_zero (hRk : PadicSections.G.ZarhinThetaJacobians.HomFinitelyGeneratedIntegral) {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k]
    [Algebra k Ω] [Algebra K Ω] [IsScalarTower K k Ω] (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h h' : ℕ}
    {T T' : ThetaVarietyData K Ω} (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') {l : ℕ} [Fact l.Prime] (ζ : ℕ → Ω)
    {n n' : Type} [Fintype n] [Fintype n'] (ι₀ : (n → ℚ_[l]) →+ ThetaQuotientGroup T) (ι₁ : (n' → ℚ_[l]) →+ ThetaQuotientGroup T')
    (Ψ : Matrix n n ℤ_[l]) (Ψ' : Matrix n' n' ℤ_[l]) (hl : l ≠ p) (hTl : IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ)
    (hTl' : IsTorsionBasisWithWeilPairing l T' ζ ι₁ Ψ') {q : ℕ} (E : Fin q → IntermediateField k Ω) (z : Fin q → T.M)
    (hGc : PointsGenerateAfterReduction k T E z) {r : ℕ} (c : Fin (r + 1) → ℤ_[l]) (hc : LinearIndependent ℤ c)
    (b : Fin (r + 1) → ThetaQuotientGroup T →+ ThetaQuotientGroup T') (M : Fin (r + 1) → Matrix n' n ℚ_[l])
    (hbM : ∀ j, b j ∈ Hom k T T' ∧ Mx ι₀ ι₁ (b j) (M j)) (hsum : ∑ j, (c j : ℚ_[l]) • M j = 0) :
    ∀ j, b j = 0 := by
  have hRk' := hRk p K k Ω hp hU h h' T T' hT hT' l ζ n n' ι₀ ι₁ Ψ Ψ' q E z hl hGc hTl hTl'
  have h1 : ∀ g : Fin (r + 1) → ℤ, ∑ j, g j • b j = 0 → ∑ j, g j • M j = 0 := by
    intro g hg
    apply matrix_eq_zero_of_norm_mulVec_le_one
    intro x i
    have e : ι₁ ((∑ j, g j • M j) *ᵥ x) = 0 := by
      rw [sum_zsmul_mulVec_rect, map_sum]
      have e2 : (∑ j, g j • b j) (ι₀ x) = 0 := by rw [hg]; rfl
      rw [← e2, AddMonoidHom.finsetSum_apply]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_zsmul, AddMonoidHom.smul_apply, (hbM j).2 x]
    exact (hTl'.1 _).1 e i
  have h4 : ∀ s : Finset (Fin (r + 1)), LIs b s → ∀ q' : Fin (r + 1) → ℚ_[l], (∀ j ∉ s, q' j = 0) →
      ∑ j, q' j • M j = 0 → ∀ j ∈ s, q' j = 0 := by
    intro s hs q' hq' hqs j hj
    have hLI : LinearIndependent ℤ (fun i : Fin s.card => b (s.equivFin.symm i)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      set g' : Fin (r + 1) → ℤ := fun j => if hj : j ∈ s then g (s.equivFin ⟨j, hj⟩) else 0 with hg'
      have hg's : ∀ j ∉ s, g' j = 0 := fun j hj => by simp [hg', hj]
      have hsym : ∀ i, g' (s.equivFin.symm i) = g i := fun i => by
        simp only [hg', Finset.coe_mem, dif_pos]; simp
      have hsum' : ∑ j, g' j • b j = 0 := by
        rw [sum_fin s _ (fun j hj => by rw [hg's j hj, zero_smul])]
        simp only [hsym]; exact hg
      have := hs g' hg's hsum' (s.equivFin.symm i)
      rwa [hsym] at this
    have hQ := hRk'.2.2.2 s.card (fun i => b (s.equivFin.symm i)) (fun i => M (s.equivFin.symm i))
      (fun i => hbM _) hLI
    rw [Fintype.linearIndependent_iff] at hQ
    have hz := hQ (fun i => q' (s.equivFin.symm i)) (by
      rw [← hqs, sum_fin s _ (fun j hj => by rw [hq' j hj, zero_smul])])
    have := hz (s.equivFin ⟨j, hj⟩)
    simpa using this
  have hM0 := matrix_eq_zero_of_linearIndependent_coeffs b M h1 h4 c hc hsum
  intro j
  apply hRk'.2.1 (b j) (hbM j).1
  have e := (hbM j).2
  rw [hM0 j] at e
  exact e

end PadicSections.G.MatrixCombinationVanishing
