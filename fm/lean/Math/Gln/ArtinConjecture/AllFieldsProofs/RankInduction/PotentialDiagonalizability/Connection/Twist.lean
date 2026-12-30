import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.PotentialDiagonalizability.AuxiliaryFields.Frame
import Gln.ArtinConjecture.AllFieldsProofs.PotentialDiagonalizability.CrystallineCharacterTwist.Steps
noncomputable section
namespace ArtinAllFieldsProofs.PotentialDiagonalisability
open PadicHodge
open scoped TensorProduct Matrix Classical
variable {p : ℕ} [Fact p.Prime] {n : ℕ}

def twistL (χ : Γ p → (Qp p)ˣ) (ρ : LRep p n) : LRep p n := fun g => (Units.map (Matrix.scalar (Fin n)).toMonoidHom
  (χ g)) * ρ g

theorem twist_rel (M : PadicCoeffField p) (H : Subgroup (Γ p)) (χ : Γ p → (Qp p)ˣ) (hO : IsFiniteSubextensionGroup M H)
    (hc : PadicHodge.Crys H (fun g => (Units.map (Matrix.scalar (Fin 1)).toMonoidHom (χ g)) : LRep p 1))
    (hr : ∀ g ∈ H, ‖(χ g : Qp p) - 1‖ < 1) (ρ ρ' : LRep p n) :
    (ConnectsWithin M ρ ρ' → ConnectsWithin M ρ' ρ) ∧ (ConnectsWithin M (twistL χ ρ) (twistL χ ρ') → ConnectsWithin M ρ ρ') :=
  ⟨ArtinAllFieldsProofs.CrystallineCharacterTwist.repRelation_symm, fun h => by
    have e : ∀ σ : LRep p n, ArtinAllFieldsProofs.CrystallineCharacterTwist.tw (fun g => (χ g)⁻¹) (twistL χ σ) = σ := fun σ =>
      ArtinAllFieldsProofs.CrystallineCharacterTwist.tw_tw_inv χ σ
    have := ArtinAllFieldsProofs.CrystallineCharacterTwist.repRelation_twist_of_crystalline hO (ArtinAllFieldsProofs.CrystallineCharacterTwist.crys_inv (χ := χ) hc) (ArtinAllFieldsProofs.CrystallineCharacterTwist.norm_inv_sub_one_lt_one_on_subgroup hr) h
    rwa [e, e] at this⟩
end ArtinAllFieldsProofs.PotentialDiagonalisability
