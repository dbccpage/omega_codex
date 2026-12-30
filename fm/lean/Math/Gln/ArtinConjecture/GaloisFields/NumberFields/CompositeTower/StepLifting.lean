import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.WeightBound
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.CyclicDescent.Composita

set_option autoImplicit false

open scoped NumberField
open DworkFamily.St ArtinGalois.Data

noncomputable section
namespace ArtinGaloisProofs.CyclicTowerSteps

def IsCyclicTowerStep (T T' : Finset ℕ) (X Y : Fld) : Prop := ∃ e, e.Prime ∧
  CycExt e X Y ∧ (∀ l ∈ T, ∀ P, Over l P → ∀ g ∈ DecompositionGroupAt P ⊓ Gal X, ∀ x ∈ Y, g x = x) ∧
  ∃ l, l ∉ T' ∧ l.Prime ∧ ∃ P, Over l P ∧ ∃ g ∈ Ine P ⊓ Gal X, ∃ x ∈ Y, g x ≠ x

theorem mem_gal {k : Fld} {g : AbsGaloisRat} : g ∈ Gal k ↔ ∀ x ∈ k, g x = x := CharactersWithLocalConditions.mem_Gal

theorem gal_anti {k k' : Fld} (h : k ≤ k') : Gal k' ≤ Gal k := CharactersWithLocalConditions.Gal_anti h

theorem gal_sup (F E : Fld) : Gal (F ⊔ E) = Gal F ⊓ Gal E := IntermediateField.fixingSubgroup_sup

theorem fd_le {F E : Fld} (h : F ≤ E) (hE : FiniteDimensional ℚ E) : FiniteDimensional ℚ F :=
  FiniteDimensional.of_injective (IntermediateField.inclusion h).toLinearMap
    (IntermediateField.inclusion_injective h)

theorem unr_mono {A B : Fld} {l : ℕ} (h : B ≤ A) (hA : UnrIn A l) : UnrIn B l :=
  fun P hP hl g hg σ x hx => hA P hP hl g hg σ x (h hx)

theorem unr_le {A : Fld} {l : ℕ} (hA : UnrIn A l) {P : Ideal Zb} (hP : Over l P) : Ine P ≤ Gal A :=
  fun g hg => mem_gal.2 fun x hx => by simpa using hA P hP.1 hP.2 g hg 1 x hx

theorem lift_step {p : ℕ} {T T' T'' : Finset ℕ} {Fs F E X : Fld} (hst : Step p T T'' Fs F E)
    (hFX : F ≤ X) (hX : FiniteDimensional ℚ X)
    (hIne : ∀ l, New p T T'' Fs l → ∀ P, Over l P → Ine P ≤ Gal X)
    (hT : ∀ l, l.Prime → l ∈ T' → l ∈ T'') : IsCyclicTowerStep T T' X (E ⊔ X) := by
  obtain ⟨⟨hFE, hEfd, -, -, ⟨e, he, hdeg⟩, hnorm, σ, hσ, hcyc⟩, hsplit, l, hnew, P, hover, g, hg, x, hx, hgx⟩ := hst
  have hc : CycExt e F E := ⟨hFE, hEfd, hdeg, hnorm, σ, hσ, hcyc⟩
  have : NumberField F := { to_finiteDimensional := fd_le hFE hEfd }
  have : NumberField E := { to_finiteDimensional := hEfd }
  have : NumberField X := { to_finiteDimensional := hX }
  have gX : g ∈ Gal X := hIne l hnew P hover hg.1
  have hn : ¬ Gal X ≤ Gal E := fun h => hgx (mem_gal.1 (h gX) x hx)
  refine ⟨e, he, ArtinGaloisProofs.b1_b91.sup_step he hc hFX hn, ?_, l, ?_, hnew.1, P, hover, g, ⟨hg.1, gX⟩, x,
    le_sup_left (a := E) hx, hgx⟩
  · intro l' hl' P' hP' g' hg' y hy
    have h1 : g' ∈ Gal E := mem_gal.2 (hsplit l' hl' P' hP' g' ⟨hg'.1, gal_anti hFX hg'.2⟩)
    have h2 : g' ∈ Gal (E ⊔ X) := by rw [gal_sup]; exact ⟨h1, hg'.2⟩
    exact mem_gal.1 h2 y hy
  · intro hl
    exact hnew.2.2.1 (hT l hnew.1 hl)

end ArtinGaloisProofs.CyclicTowerSteps
