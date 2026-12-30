import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.CharTwo

namespace PadicSections
namespace G

def GlueLeaf : Prop :=
  ∀ (F₂ F₁ : Type) [Field F₂] [Field F₁] (ι : Type) (L : ι → Subfield F₂)
    (th : ∀ i, L i →+* F₁),
    (∀ i j, ∃ k, L i ≤ L k ∧ L j ≤ L k) → (∀ x, ∃ i, x ∈ L i) →
    (∀ y, ∃ i, ∃ x : L i, th i x = y) →
    (∀ i j (hij : L i ≤ L j) (h : L i), th j ⟨h, hij h.2⟩ = th i h) →
    ∃ t : F₂ ≃+* F₁, ∀ i (x : L i), t x = th i x

section
variable (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
  [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]

structure EndData (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) : Type 1 where
  ι : Type
  L : ι → Subfield (M ka₂ K₂ l)
  th : ∀ i, L i →+* M ka₁ K₁ l
  kc : Subfield (M ka₁ K₁ l)
  stab : ∀ (g : Gal ka₂ K₂ l) i x, x ∈ L i → g x ∈ L i
  dir : ∀ i j, ∃ k, L i ≤ L k ∧ L j ≤ L k
  cover : ∀ x : M ka₂ K₂ l, ∃ i, x ∈ L i
  surj : ∀ y : M ka₁ K₁ l, ∃ i, ∃ x : L i, th i x = y
  nc : ∀ i, ∃ h : L i, th i h ∉ kc
  same : ∀ i j (hij : L i ≤ L j) (h : L i), ∃ c ∈ kc, th j ⟨h, hij h.2⟩ = c * th i h
  geo : ∀ (g : Gal ka₂ K₂ l) i (x : L i),
    ∃ c ∈ kc, al g (th i x) = c * th i ⟨g x, stab g i x x.2⟩

def FieldMapGluingExistence : Prop :=
  ∀ al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l, EndData l ka₁ ka₂ K₁ K₂ al →
    ∃ t : M ka₂ K₂ l ≃+* M ka₁ K₁ l, ∀ (g : Gal ka₂ K₂ l) (x : M ka₂ K₂ l), al g (t x) = t (g x)

end
end G
end PadicSections
