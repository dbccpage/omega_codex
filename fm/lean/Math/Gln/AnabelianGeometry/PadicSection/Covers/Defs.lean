import Gln.AnabelianGeometry.PadicSection.HodgeTateForms.Statements
import Gln.AnabelianGeometry.PadicSection.Basic.Galois

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.PadicSection.Covers
open SectionsAndComplements.FunctionField₂ IsLocalRing Forms

section FunctionField
variable (p : ℕ) (κ : Type) {R : Type} [Field κ] [Field R] [Algebra κ R]

def IsEtaleClass (a : R) : Prop := ∀ P : ValuationSubring R, IsPlace κ P → ∃ h, a - (h ^ p - h) ∈ P

variable (R) in
def PRankAtLeast (n : ℕ) : Prop :=
  ∃ a : Fin n → R, (∀ i, IsEtaleClass p κ (a i)) ∧
    ∀ c : Fin n → ℕ, (∃ h, ∑ i, c i * a i = h ^ p - h) → ∀ i, p ∣ c i

variable {κ} in
def ActsFreely {Q : Type} [Group Q] (act : Q →* R ≃ₐ[κ] R) : Prop :=
  ∀ (q : Q) (P : ValuationSubring R), IsPlace κ P → (∀ a, act q a ∈ P ↔ a ∈ P) → q = 1

end FunctionField

variable {p : ℕ} [Fact p.Prime] (X : Curve p)

abbrev geometricGroup (B : X.Cover) : Subgroup X.Galois := (B ⊔ X.geometric).fixingSubgroup

open scoped Classical in
def reduce (Y : X.Cover) (v : ValuationSubring X.Ω) (f : X.Ω) : SpecialFibre X Y v :=
  if h : f ∈ Y ⊔ X.geometric ∧ f ∈ v then residue (integers X Y v) ⟨⟨f, h.1⟩, h.2⟩ else 0

variable {X} {B : X.Cover} {Q : Type} [Group Q]

theorem conj_mem_geometricGroup {δ σ : X.Galois} (hδ : δ ∈ B.fixingSubgroup)
    (hσ : σ ∈ geometricGroup X B) : δ * σ * δ⁻¹ ∈ geometricGroup X B := by
  rw [geometricGroup, Curve.mem_fixingSubgroup_sup] at hσ ⊢
  exact ⟨mul_mem (mul_mem hδ hσ.1) (inv_mem hδ),
    (Curve.normal_fixingSubgroup X.geometric).conj_mem _ hσ.2 _⟩

def conj : B.fixingSubgroup →* MulAut (geometricGroup X B) where
  toFun δ :=
    { toFun σ := ⟨δ.1 * σ.1 * δ.1⁻¹, conj_mem_geometricGroup δ.2 σ.2⟩
      invFun σ := ⟨δ.1⁻¹ * σ.1 * δ.1⁻¹⁻¹, conj_mem_geometricGroup (inv_mem δ.2) σ.2⟩
      left_inv σ := Subtype.ext (by simp [mul_assoc])
      right_inv σ := Subtype.ext (by simp [mul_assoc])
      map_mul' σ τ := Subtype.ext (by simp [mul_assoc]) }
  map_one' := MulEquiv.ext fun σ => Subtype.ext (by simp)
  map_mul' δ ε := MulEquiv.ext fun σ => Subtype.ext (by simp [mul_assoc])

@[simp] theorem coe_conj (δ : B.fixingSubgroup) (σ : geometricGroup X B) :
    (conj δ σ).1 = δ.1 * σ.1 * δ.1⁻¹ := rfl

structure IsUnramified (v : ValuationSubring X.Ω) (ρ : geometricGroup X B →* Q) : Prop where
  etale : ∃ Z, X.IsEtale Z ∧ ∀ σ, σ.1 ∈ Z.fixingSubgroup → ρ σ = 1
  inertia : ∀ σ, Inertial v σ.1 → ρ σ = 1

structure IsCoverOf (ρ : geometricGroup X B →* Q) (Y : X.Cover) : Prop where
  isEtale : X.IsEtale Y
  le : B ≤ Y
  mem_iff : ∀ σ, σ.1 ∈ Y.fixingSubgroup ↔ ρ σ = 1

end MainClauses.AnabelianReciprocity.PadicSection.Covers
