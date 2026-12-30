import Gln.ArtinConjecture.AllFieldsProofs.Statements.MainTheorem.Reductions

set_option autoImplicit false

open scoped NumberField Matrix
open NumberField DworkFamily.St
open LocalCorrespondence (lf)

noncomputable section
namespace ArtinAllFieldsProofs.Top

variable {p : ℕ} [Fact p.Prime]

def OrdAt (K : Fld) [NumberField K] {N : ℕ} (r : Rep p N) (k : (K →+* Ql p) → Fin N → ℤ) (P : Ideal Zb) : Prop :=
  ∃ (K₁ : Fld) (X : GL (Fin N) (Ql p)) (χ : Fin N → AbsGaloisRat → Ql p), K ≤ K₁ ∧ FiniteDimensional ℚ K₁ ∧
    (∀ g ∈ DecompositionGroupAt P ⊓ Gal K₁, ∀ a b : Fin N,
      (b < a → (X * r g * X⁻¹).val a b = 0) ∧ (X * r g * X⁻¹).val a a = χ a g) ∧
    ∀ art : LocalCorrespondence.ArtinMapFamily, LocalCorrespondence.IsArt art → ∀ (v : RamanujanSelberg.Pl K) (i : Qb →+* (lf v).Kb), RegularReciprocity.St.Over v i → Induces i P →
      ∀ (w : (lf v).W) (g : AbsGaloisRat), LocalCorrespondence.LF.deg w = 0 → g ∈ Gal K₁ → RegularReciprocity.St.IsWeilGroupImage i w g →
        ∀ j : Fin N, χ j g = wtChar v (fun τ => k τ j) (art (lf v) w)

theorem isOrdinaryRegularWeight_iff (K : Fld) [NumberField K] {N : ℕ} (r : Rep p N) (k : (K →+* Ql p) → Fin N → ℤ) :
    IsOrdinaryRegularWeight K r k ↔ (∀ τ, StrictAnti (k τ)) ∧ ∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∈ P → OrdAt K r k P :=
  Iff.rfl

def IsEmbeddingAtPrime (K : Fld) [NumberField K] (P : Ideal Zb) (τ : K →+* Ql p) : Prop :=
  ∃ v : RamanujanSelberg.Pl K, v.asIdeal = P.under (𝓞 K) ∧
    ∃ τ' : (lf v).K →+* Ql p, Continuous τ' ∧ τ'.comp (algebraMap K (lf v).K) = τ

def repImageSpan {N : ℕ} (r : Rep p N) (H : Subgroup AbsGaloisRat) : Submodule (Ql p) (Matrix (Fin N) (Fin N) (Ql p)) :=
  Submodule.span (Ql p) ((fun g => (r g).val) '' (H : Set AbsGaloisRat))

def IsSeries (K : Fld) {N m : ℕ} (r : Rep p N) (d : Fin m → ℕ) (ρs : ∀ j, Rep p (d j)) : Prop :=
  ∃ V : Fin (m + 1) → Submodule (Ql p) (Fin N → Ql p), V 0 = ⊥ ∧ V (Fin.last m) = ⊤ ∧
    ∀ j : Fin m, RegularReciprocity.St.Stab K r (V j.succ) ∧ V j.castSucc ≤ V j.succ ∧ 0 < d j ∧ IsRep K (ρs j) ∧
      RegularReciprocity.St.Irr K (ρs j) ∧
      ∃ f : (Fin N → Ql p) →ₗ[Ql p] (Fin (d j) → Ql p), (V j.succ).map f = ⊤ ∧
        V j.succ ⊓ LinearMap.ker f = V j.castSucc ∧
        ∀ g ∈ Gal K, ∀ x ∈ V j.succ, f ((r g).val *ᵥ x) = (ρs j g).val *ᵥ f x

end ArtinAllFieldsProofs.Top
