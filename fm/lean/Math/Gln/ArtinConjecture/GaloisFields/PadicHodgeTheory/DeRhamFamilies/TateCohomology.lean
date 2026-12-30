import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.Hypotheses
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
namespace ArtinGalois.TateSenFontaineInputs
noncomputable section
variable {p : ℕ} [Fact p.Prime]

def TateSenSemilinearTwist : Prop :=
  (∀ (H : Subgroup (Γ p)) (η : Γ p → (Qp p)ˣ) (s : Γ p), IsOpen (H : Set (Γ p)) → IsChar H η →
    (∀ a ∈ H, ∀ b ∈ H, a (s⁻¹ (η b : Qp p)) = s⁻¹ (η b : Qp p)) →
    ((∃ x : ℂ_[p], x ≠ 0 ∧ ∀ g ∈ H, ((s⁻¹ (η g : Qp p) : Qp p) : ℂ_[p]) * σC g x = x) ↔ wt η s = 0) ∧
    (wt η s ≠ 0 → ∀ c : Γ p → ℂ_[p], ContinuousOn c H →
      (∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + ((s⁻¹ (η a : Qp p) : Qp p) : ℂ_[p]) * σC a (c b)) →
        ∃ x : ℂ_[p], ∀ g ∈ H, c g = ((s⁻¹ (η g : Qp p) : Qp p) : ℂ_[p]) * σC g x - x)) ∧
  ∀ (H : Subgroup (Γ p)), IsOpen (H : Set (Γ p)) → ∀ c : Γ p → ℂ_[p], ContinuousOn c H →
    (∀ a ∈ H, ∀ b ∈ H, c (a * b) = c a + σC a (c b)) →
      ∃ (a : Qp p) (y : ℂ_[p]), (∀ g ∈ H, g a = a) ∧ ∀ g ∈ H, c g = ((logEps g • a : Qp p) : ℂ_[p]) + σC g y - y
end
end ArtinGalois.TateSenFontaineInputs
