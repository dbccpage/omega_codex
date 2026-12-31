import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ConstantExtension.Defs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.BackAndForth.Main
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtension

noncomputable section

namespace PadicSections
namespace G

open B

def geometricPartAgrees {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] {l : ℕ}
    {S₁ : Finset (HPlace ka₁ K₁)} {S₂ : Finset (HPlace ka₂ K₂)}
    (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁) :
    letI := constantExtensionAlgebra ka₁ K₁; letI := constantExtensionAlgebra ka₂ K₂;
    (towerGaloisGroup₂ (closureConstantSubfield ka₂ K₂) (ConstantFieldCompositum₃ ka₂ K₂) (AlgebraicClosure K₂) l (constantExtensionPlacesOver ka₂ K₂ S₂) ≃ₜ* towerGaloisGroup₂ (closureConstantSubfield ka₁ K₁) (ConstantFieldCompositum₃ ka₁ K₁) (AlgebraicClosure K₁) l (constantExtensionPlacesOver ka₁ K₁ S₁)) → Prop :=
  letI := constantExtensionAlgebra ka₁ K₁; letI := constantExtensionAlgebra ka₂ K₂
  fun al₀ => ∀ (g : towerGaloisGroup₂ (closureConstantSubfield ka₂ K₂) (ConstantFieldCompositum₃ ka₂ K₂) (AlgebraicClosure K₂) l (constantExtensionPlacesOver ka₂ K₂ S₂)) (h : hcGal ka₂ K₂ l S₂),
    (∀ (y : AlgebraicClosure K₂) (h₁ : y ∈ twT (closureConstantSubfield ka₂ K₂) (ConstantFieldCompositum₃ ka₂ K₂) (AlgebraicClosure K₂) l (constantExtensionPlacesOver ka₂ K₂ S₂)) (h₂ : y ∈ hcM ka₂ K₂ l S₂),
      ((g ⟨y, h₁⟩ : twT (closureConstantSubfield ka₂ K₂) (ConstantFieldCompositum₃ ka₂ K₂) (AlgebraicClosure K₂) l (constantExtensionPlacesOver ka₂ K₂ S₂)) : AlgebraicClosure K₂) = h ⟨y, h₂⟩) →
    ∀ (y : AlgebraicClosure K₁) (h₁ : y ∈ twT (closureConstantSubfield ka₁ K₁) (ConstantFieldCompositum₃ ka₁ K₁) (AlgebraicClosure K₁) l (constantExtensionPlacesOver ka₁ K₁ S₁)) (h₂ : y ∈ hcM ka₁ K₁ l S₁),
      ((al₀ g ⟨y, h₁⟩ : twT (closureConstantSubfield ka₁ K₁) (ConstantFieldCompositum₃ ka₁ K₁) (AlgebraicClosure K₁) l (constantExtensionPlacesOver ka₁ K₁ S₁)) : AlgebraicClosure K₁) = al h ⟨y, h₂⟩

def GeometricPartIsMatch : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (HPlace ka₁ K₁)) (S₂ : Finset (HPlace ka₂ K₂)) (g₁ g₂ : ℤ)
    (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁),
    restrictedRamificationHypotheses p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al →
    letI := constantExtensionAlgebra ka₁ K₁; letI := constantExtensionAlgebra ka₂ K₂;
    ∃ (Q : ℕ) (ph : twT (closureConstantSubfield ka₂ K₂) (ConstantFieldCompositum₃ ka₂ K₂) (AlgebraicClosure K₂) l (constantExtensionPlacesOver ka₂ K₂ S₂) ≃+* twT (closureConstantSubfield ka₂ K₂) (ConstantFieldCompositum₃ ka₂ K₂) (AlgebraicClosure K₂) l (constantExtensionPlacesOver ka₂ K₂ S₂)) (ps : twT (closureConstantSubfield ka₁ K₁) (ConstantFieldCompositum₃ ka₁ K₁) (AlgebraicClosure K₁) l (constantExtensionPlacesOver ka₁ K₁ S₁) ≃+* twT (closureConstantSubfield ka₁ K₁) (ConstantFieldCompositum₃ ka₁ K₁) (AlgebraicClosure K₁) l (constantExtensionPlacesOver ka₁ K₁ S₁))
      (al₀ : towerGaloisGroup₂ (closureConstantSubfield ka₂ K₂) (ConstantFieldCompositum₃ ka₂ K₂) (AlgebraicClosure K₂) l (constantExtensionPlacesOver ka₂ K₂ S₂) ≃ₜ* towerGaloisGroup₂ (closureConstantSubfield ka₁ K₁) (ConstantFieldCompositum₃ ka₁ K₁) (AlgebraicClosure K₁) l (constantExtensionPlacesOver ka₁ K₁ S₁)),
      twMatch (constantExtensionPlacesOver ka₂ K₂ S₂) (constantExtensionPlacesOver ka₁ K₁ S₁) Q ph ps al₀ ∧ geometricPartAgrees al al₀

def GenericTowerGaloisGroup : Prop :=
  ∀ (p l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (S₁ : Finset (HPlace ka₁ K₁)) (S₂ : Finset (HPlace ka₂ K₂)) (g₁ g₂ : ℤ)
    (al : hcGal ka₂ K₂ l S₂ ≃ₜ* hcGal ka₁ K₁ l S₁),
    restrictedRamificationHypotheses p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al →
    letI := constantExtensionAlgebra ka₁ K₁; letI := constantExtensionAlgebra ka₂ K₂;
    ∀ (al₀ : towerGaloisGroup₂ (closureConstantSubfield ka₂ K₂) (ConstantFieldCompositum₃ ka₂ K₂) (AlgebraicClosure K₂) l (constantExtensionPlacesOver ka₂ K₂ S₂) ≃ₜ* towerGaloisGroup₂ (closureConstantSubfield ka₁ K₁) (ConstantFieldCompositum₃ ka₁ K₁) (AlgebraicClosure K₁) l (constantExtensionPlacesOver ka₁ K₁ S₁)), geometricPartAgrees al al₀ →
    ∀ al' : towerGaloisGroup₂ (closureConstantSubfield ka₂ K₂) (ConstantFieldCompositum₃ ka₂ K₂) (AlgebraicClosure K₂) l Set.univ ≃ₜ* towerGaloisGroup₂ (closureConstantSubfield ka₁ K₁) (ConstantFieldCompositum₃ ka₁ K₁) (AlgebraicClosure K₁) l Set.univ, towerIsoLiesOver al' al₀ → preservesInertia al' →
      (∀ q : ℕ, CharP (closureConstantSubfield ka₂ K₂) q → preservesGenusAndTorsion q al') →
      ∃ al'' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l,
        liesOverGaloisIso al al'' ∧ proLPreservesInertia al'' ∧ proLPreservesGenusTorsion p al''

theorem of_at (hS : GeometricPartIsMatch) (hG : TowerBackAndForth) (hB : GenericTowerGaloisGroup) : backAndForthExtension := by
  intro p l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ S₁ S₂ g₁ g₂ al hH
  letI := constantExtensionAlgebra ka₁ K₁; letI := constantExtensionAlgebra ka₂ K₂
  obtain ⟨Q, ph, ps, al₀, hm, hg⟩ := hS p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al hH
  obtain ⟨al', hov, hin, hrk⟩ := hG _ _ _ _ _ _ l _ _ Q ph ps al₀ hm
  exact hB p l ka₁ ka₂ K₁ K₂ S₁ S₂ g₁ g₂ al hH al₀ hg al' hov hin hrk

end G
end PadicSections

end
