import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassDefs
import Gln.AnabelianGeometry.Foundations.Curves.FixedPlaces.HurwitzDefs
import Gln.AnabelianGeometry.Foundations.Statements.GenericTower.Basic
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GenericTower.GaloisStatements

noncomputable section

namespace PadicSections
namespace G

open B

def FixedLayerGaloisPrimePower : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)), twBase k L A l →
  ∀ H : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (H : Set (towerGaloisGroup₂ k L A l S)) → H.Normal →
    FiniteDimensional L (IntermediateField.fixedField H) ∧ IsGalois L (IntermediateField.fixedField H) ∧
    (∃ a : ℕ, Module.finrank L (IntermediateField.fixedField H) = l ^ a) ∧
    ∀ [Normal L (IntermediateField.fixedField H)] (x : towerGaloisGroup₂ k L A l S), x ∉ H →
      x.restrictNormal (IntermediateField.fixedField H) ≠ 1

def FixedPlacesEqCuspClassCount : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l n g : ℕ),
    IsAlgClosed k → l.Prime → (l : k) ≠ 0 →
  ∀ S : Fin n → HPlace k L, HR.IsHyperbolicCurveData k L A g S →
  ∀ H : Subgroup (towerGaloisGroup₂ k L A l (Set.range S)), IsOpen (H : Set (towerGaloisGroup₂ k L A l (Set.range S))) → H.Normal →
  ∀ [Normal L (IntermediateField.fixedField H)] (x : towerGaloisGroup₂ k L A l (Set.range S)), x ∉ H →
    letI : Algebra k (IntermediateField.fixedField H) := layerConstantAlgebra H
    (galoisFixedPlaces (K := k) (x.restrictNormal (IntermediateField.fixedField H))).ncard =
      fixedCuspClassCount H (Subgroup.closure {x} ⊔ H)

def FixedFieldGenusTransfer : Prop :=
  ∀ (k L A : Type) [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] (l : ℕ)
    (S : Set (HPlace k L)) (H : Subgroup (towerGaloisGroup₂ k L A l S)),
  ∀ [Normal L (IntermediateField.fixedField H)] (x : towerGaloisGroup₂ k L A l S) (m : ℕ) (γ : ℤ),
    (grdOneGen (k₁ := k) (IntermediateField.fixedField (Subgroup.closure {x ^ m} ⊔ H)) γ ↔
      fixedFieldHasGenusEq k (Subgroup.zpowers ((x.restrictNormal (IntermediateField.fixedField H)) ^ m)) γ)

theorem hurwitzCyclicLayerStep_of_hurwitzFixedPlaces (hHur1 : HurwitzFixedPlacesOfElement) (hN : FixedLayerGaloisPrimePower)
    (hF : FixedPlacesEqCuspClassCount) (hG : FixedFieldGenusTransfer) : HurwitzCyclicLayerStep := by
  intro k L A _ _ _ _ _ l n g hk hl hlk S hC H hHo hHn x hx gX gX' hgX hgX'
  have hb : twBase k L A l := ⟨hk, hC.1, hC.2.2.2.2.1, hC.2.2.2.2.2, hl, hlk⟩
  obtain ⟨hfd, hgal, ⟨a, ha⟩, hne⟩ := hN k L A l (Set.range S) hb H hHo hHn
  haveI := hfd
  haveI := hgal
  haveI := hk
  letI : Algebra k (IntermediateField.fixedField H) := layerConstantAlgebra H
  haveI : IsScalarTower k L (IntermediateField.fixedField H) := IsScalarTower.of_algebraMap_eq' rfl
  have hσ := hne x hx
  have h1 : fixedFieldHasGenusEq k (Subgroup.zpowers ((x.restrictNormal (IntermediateField.fixedField H)) ^ 1)) gX :=
    (hG k L A l (Set.range S) H x 1 gX).mp (by rw [pow_one]; exact hgX)
  have h2 := (hG k L A l (Set.range S) H x l gX').mp hgX'
  rw [pow_one] at h1
  obtain ⟨-, heq⟩ := hHur1 l a hl k L (IntermediateField.fixedField H) hlk hC.1 ha _ hσ gX gX' h1 h2
  have hc := hF k L A l n g hk hl hlk S hC H hHo hHn x hx
  rw [hc] at heq
  linarith

end G
end PadicSections
