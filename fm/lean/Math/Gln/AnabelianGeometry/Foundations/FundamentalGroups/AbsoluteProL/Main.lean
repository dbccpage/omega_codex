import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.AbsoluteProL.Statement
import Gln.AnabelianGeometry.Foundations.Statements.FunctionFieldReconstruction.MaximalProLExtension

noncomputable section

namespace PadicSections
namespace G

def geometricSubgroup (ka K : Type) [Finite ka] [Field K] (l : ℕ) : Subgroup (Gal ka K l) where
  carrier := {g | ∀ x : M ka K l, (x : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K → g x = x}
  one_mem' := by intro x _; rfl
  mul_mem' := by
    intro a b ha hb x hx
    show a (b x) = x
    rw [hb x hx, ha x hx]
  inv_mem' := by
    intro a ha x hx
    show a.symm x = x
    conv_lhs => rw [← ha x hx]
    exact a.symm_apply_apply x

def absMuAs (ka K : Type) [Finite ka] [Field K] (l : ℕ) (g : Gal ka K l) (N : ℕ) : Prop :=
  ∀ x : M ka K l, (∃ c : ℕ, x ^ (l ^ c) = 1) → g x = x ^ N

def absOver {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (al' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) : Prop :=
  ∀ (g' : proLGeometricGroup ka₂ K₂ l) (g : Gal ka₂ K₂ l),
    (∀ (y : AlgebraicClosure K₂) (h' : y ∈ proL ka₂ K₂ l) (h : y ∈ M ka₂ K₂ l),
      ((g' ⟨y, h'⟩ : proL ka₂ K₂ l) : AlgebraicClosure K₂) = g ⟨y, h⟩) →
    ∀ (y : AlgebraicClosure K₁) (h' : y ∈ proL ka₁ K₁ l) (h : y ∈ M ka₁ K₁ l),
      ((al' g' ⟨y, h'⟩ : proL ka₁ K₁ l) : AlgebraicClosure K₁) = al g ⟨y, h⟩

def absKeepsGenL {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] {l : ℕ}
    (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) : Prop :=
  ∀ H : Subgroup (proLGeometricGroup ka₂ K₂ l), IsOpen (H : Set (proLGeometricGroup ka₂ K₂ l)) →
    (∀ g : ℤ, B.IsGenus (proLLayerConstants (IntermediateField.fixedField H)) (IntermediateField.fixedField H) g ↔
      B.IsGenus (proLLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
        (IntermediateField.fixedField (H.map al.toMonoidHom)) g) ∧
    Nat.card (B.Pic0Tors (proLLayerConstants (IntermediateField.fixedField H))
        (IntermediateField.fixedField H) l) =
      Nat.card (B.Pic0Tors (proLLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
        (IntermediateField.fixedField (H.map al.toMonoidHom)) l)

def absKeepsP {ka₁ ka₂ K₁ K₂ : Type} [Finite ka₁] [Finite ka₂] [Field K₁] [Field K₂] (p : ℕ)
    {l : ℕ} (al : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l) : Prop :=
  ∀ H : Subgroup (proLGeometricGroup ka₂ K₂ l), IsOpen (H : Set (proLGeometricGroup ka₂ K₂ l)) →
    Nat.card (B.Pic0Tors (proLLayerConstants (IntermediateField.fixedField H))
        (IntermediateField.fixedField H) p) =
      Nat.card (B.Pic0Tors (proLLayerConstants (IntermediateField.fixedField (H.map al.toMonoidHom)))
        (IntermediateField.fixedField (H.map al.toMonoidHom)) p)

def IsoMapsGeometricSubgroup : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    absHyp l ka₁ ka₂ K₁ K₂ →
    ∀ (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (g : Gal ka₂ K₂ l),
      g ∈ geometricSubgroup ka₂ K₂ l ↔ al g ∈ geometricSubgroup ka₁ K₁ l

def FrobeniusPowerCyclotomicAgree : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    absHyp l ka₁ ka₂ K₁ K₂ →
    ∀ (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (ph : Gal ka₂ K₂ l), ActsAs ka₂ K₂ l ph 1 →
      ∃ m : ℕ, 1 ≤ m ∧ absMuAs ka₁ K₁ l (al (ph ^ m)) (Nat.card ka₂ ^ m)

def GeometricIsoKeepsInertiaGenus : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    absHyp l ka₁ ka₂ K₁ K₂ →
    ∀ al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l,
      ∃ al' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l,
        absOver al al' ∧ proLPreservesInertia al' ∧ absKeepsGenL al'

def CharAndPTorsionCardEq : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    absHyp l ka₁ ka₂ K₁ K₂ →
    ∀ (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (al' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l),
      absOver al al' → proLPreservesInertia al' → absKeepsGenL al' →
      ∀ p : ℕ, p.Prime → CharP ka₂ p → CharP ka₁ p ∧ absKeepsP p al'

def FieldIsoInducesGaloisIso : Prop :=
  ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂],
    absHyp l ka₁ ka₂ K₁ K₂ →
    ∀ (p : ℕ), p.Prime → CharP ka₁ p → CharP ka₂ p →
    ∀ (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (al' : proLGeometricGroup ka₂ K₂ l ≃ₜ* proLGeometricGroup ka₁ K₁ l),
      absOver al al' → proLPreservesInertia al' → proLPreservesGenusTorsion p al' →
    ∀ th' : proL ka₂ K₂ l ≃+* proL ka₁ K₁ l,
      (∀ (g : proLGeometricGroup ka₂ K₂ l) (x : proL ka₂ K₂ l), al' g (th' x) = th' (g x)) →
      ∃ th : M ka₂ K₂ l ≃+* M ka₁ K₁ l,
        ∀ (g : Gal ka₂ K₂ l) (x : M ka₂ K₂ l), al g (th x) = th (g x)

theorem absHead_of (hG : geometricProLReconstruction) (h3 : GeometricIsoKeepsInertiaGenus) (h4 : CharAndPTorsionCardEq) (h5 : FieldIsoInducesGaloisIso) :
    AbsoluteProLAnabelianFunctionField := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ hH al
  obtain ⟨al', hO, hI, hGL⟩ := h3 l ka₁ ka₂ K₁ K₂ hH al
  have hc2 : CharP ka₂ (ringChar ka₂) := ringChar.charP ka₂
  have hp : (ringChar ka₂).Prime := CharP.char_is_prime ka₂ (ringChar ka₂)
  obtain ⟨hc1, hP⟩ := h4 l ka₁ ka₂ K₁ K₂ hH al al' hO hI hGL (ringChar ka₂) hp hc2
  have hlp : l ≠ ringChar ka₂ := by
    intro h
    apply hH.2.2.1
    rw [h]
    exact CharP.cast_eq_zero ka₂ (ringChar ka₂)
  have hR : proLPreservesGenusTorsion (ringChar ka₂) al' := fun H hH' =>
    ⟨(hGL H hH').1, hP H hH', (hGL H hH').2⟩
  obtain ⟨th', hth'⟩ := hG (ringChar ka₂) l ka₁ ka₂ K₁ K₂ hp hH.1 hlp hc1 hc2
    hH.2.2.2.1 hH.2.2.2.2 al' hI hR
  exact h5 l ka₁ ka₂ K₁ K₂ hH (ringChar ka₂) hp hc1 hc2 al al' hO hI hR th' hth'

end G
end PadicSections

end
