import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerAutomorphisms.Degree

namespace PadicSections
namespace G

variable {L A : Type} [Field L] [Field A] [Algebra L A]

noncomputable def conjAutImageEquiv (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) :
    (F ≃ₐ[L] F) ≃ (intermediateFieldPreimage₂ f.symm hfs F ≃ₐ[L] intermediateFieldPreimage₂ f.symm hfs F) where
  toFun := conjAutToImage f hf hfs F
  invFun := conjAutFromImage f hf hfs F
  left_inv g := by ext x; simp [conjAutFromImage, conjAutToImage]
  right_inv g := by ext x; simp [conjAutFromImage, conjAutToImage]

theorem finiteDimensional_intermediateFieldPreimage (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) [FiniteDimensional L F] :
    FiniteDimensional L (intermediateFieldPreimage₂ f.symm hfs F) := by
  apply Module.finite_of_finrank_pos
  rw [← finrank_intermediateFieldPreimage f hf hfs F]
  exact Module.finrank_pos

theorem isGalois_intermediateFieldPreimage (f : A ≃+* A)
    (hf : ∀ y : L, ∃ y' : L, f (algebraMap L A y) = algebraMap L A y')
    (hfs : ∀ y : L, ∃ y' : L, f.symm (algebraMap L A y) = algebraMap L A y')
    (F : IntermediateField L A) [FiniteDimensional L F] [IsGalois L F] :
    IsGalois L (intermediateFieldPreimage₂ f.symm hfs F) := by
  haveI := finiteDimensional_intermediateFieldPreimage f hf hfs F
  apply IsGalois.of_card_aut_eq_finrank
  rw [← finrank_intermediateFieldPreimage f hf hfs F, ← IsGalois.card_aut_eq_finrank L F]
  exact (Nat.card_congr (conjAutImageEquiv f hf hfs F)).symm

end G
end PadicSections
