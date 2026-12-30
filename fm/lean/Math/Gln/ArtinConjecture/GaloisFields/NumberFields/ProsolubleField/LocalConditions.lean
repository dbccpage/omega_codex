import Gln.ArtinConjecture.GaloisFields.NumberFields.ProsolubleField.PlaceRepresentatives

set_option autoImplicit false

open DworkFamily.St ArtinGalois.Data NumberField
open scoped Pointwise Classical

noncomputable section
namespace ArtinGaloisProofs.b1_omega

def NontrivLoc : Prop := ∀ F' : Fld, FiniteDimensional ℚ F' → TotReal F' → ∀ l, l.Prime → ∀ B : Finset ℕ,
  (∀ p ∈ B, p.Prime) → ∃ P0 : Ideal Zb, P0.IsMaximal ∧ (∀ p ∈ B, (p : Zb) ∉ P0) ∧ ∃ χ0 : AbsGaloisRat → ZMod l, LocChar l F' P0 χ0 ∧
    ∃ g ∈ DecompositionGroupAt P0 ⊓ Gal F', χ0 g ≠ 0

def pOf (P : Ideal Zb) : ℕ := if h : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P then Classical.choose h else 0

theorem pOf_spec {P : Ideal Zb} (hP : P.IsMaximal) : (pOf P).Prime ∧ ((pOf P : ℕ) : Zb) ∈ P := by
  unfold pOf; rw [dif_pos (prime_under hP)]; exact Classical.choose_spec (prime_under hP)

theorem ext_exists (F' : Fld) (σ : F' →+* ℂ) : ∃ φ : Qb →+* ℂ, ∀ x : F', φ x = σ x := by
  letI : Algebra F' ℂ := σ.toAlgebra
  let f : Qb →ₐ[F'] ℂ := IsAlgClosed.lift
  exact ⟨f.toRingHom, fun x => f.commutes x⟩

def extEmb (F' : Fld) (σ : F' →+* ℂ) : Qb →+* ℂ := Classical.choose (ext_exists F' σ)

theorem extEmb_spec (F' : Fld) (σ : F' →+* ℂ) : ∀ x : F', extEmb F' σ x = σ x :=
  Classical.choose_spec (ext_exists F' σ)

theorem zero_loc (F' : Fld) (l : ℕ) (v : PlaceOfAlgebraicClosure) :
    (∀ a ∈ DecompositionGroupAt₂ F' v, ∀ b ∈ DecompositionGroupAt₂ F' v, (fun _ => (0 : ZMod l)) (a * b) = (fun _ => (0 : ZMod l)) a + (fun _ => 0) b) ∧
    ∃ F1 : Fld, FiniteDimensional ℚ F1 ∧ ∀ a ∈ DecompositionGroupAt₂ F' v, ∀ h ∈ DecompositionGroupAt₂ F' v ⊓ Gal F1,
      (fun _ => (0 : ZMod l)) (a * h) = (fun _ => (0 : ZMod l)) a :=
  ⟨fun _ _ _ _ => by simp, ⊥, inferInstance, fun _ _ _ _ => rfl⟩

end ArtinGaloisProofs.b1_omega
