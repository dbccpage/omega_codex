import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Interpolation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.RationalData.Approximation
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.Connection.Symmetry
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

theorem exists_isAttachedWithin_and_connectsWithin (B : Base p) {E : PadicCoeffField p} [FiniteDimensional ℚ_[p] E] (ϖ : OE E) (hE : IsSplittingCoefficientField B E ϖ) {E' : PadicCoeffField p} [FiniteDimensional ℚ_[p] E'] (h : E ≤ E')
    (lam : SgK B.𝒦 E → Fin n → ℕ) (δ : Dat (liftLam lam) (inc h)) (H : Subgroup (Γ p))
    (hR : Rational B.𝒦 B.M ϖ δ H) :
    (∃ ρ, IsAttachedWithin B.𝒦 B.M ϖ δ ρ) ∧ ∀ ρ ρ', IsAttachedWithin B.𝒦 B.M ϖ δ ρ → IsAttachedWithin B.𝒦 B.M ϖ δ ρ' → ConnectsWithin B.M ρ ρ' := by
  have hA : Coef p (OE E') := (PadicHodge.nat.fin E' inferInstance).1
  have hD := PadicHodge.drs _ hA
  obtain ⟨κ₀, m₀, hi⟩ := ratInterp B ϖ hE h lam δ H hR
  refine ⟨?_, fun ρ ρ' h1 h2 => ?_⟩
  · obtain ⟨δ₀, H₀, ρ₀, a0, n0, g0, o0⟩ := ratApprox B ϖ hE lam hA δ H hR κ₀ m₀
    refine ⟨toL ρ₀, fun κ m => ?_⟩
    obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1, o1⟩ := ratApprox B ϖ hE lam hA δ H hR (max κ κ₀) (max m m₀)
    exact ⟨δ₁, H₁, ρ₁, a1, fun i j => (n1 i j).mono hD (le_max_left _ _) (le_max_left _ _), g1, o1,
      hi _ _ _ _ _ _ a0 a1 n0 (fun i j => (n1 i j).mono hD (le_max_right _ _) (le_max_right _ _)) g0 g1 o0 o1⟩
  · obtain ⟨δ₁, H₁, ρ₁, a1, n1, g1, o1, r1⟩ := h1 κ₀ m₀
    obtain ⟨δ₂, H₂, ρ₂, a2, n2, g2, o2, r2⟩ := h2 κ₀ m₀
    exact (r1.trans (hi _ _ _ _ _ _ a1 a2 n1 n2 g1 g2 o1 o2)).trans (connectsWithin_symm B.M r2)
end ArtinAllFieldsProofs.PotentialDiagonalisability
