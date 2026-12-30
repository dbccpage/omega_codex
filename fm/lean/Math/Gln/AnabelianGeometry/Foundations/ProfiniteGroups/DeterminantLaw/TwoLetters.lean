import Mathlib
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.DeterminantLaw.ShortWordSums
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.DeterminantLaw.Statement
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.CoordinateFunctions.MatrixLaw
import Gln.AnabelianGeometry.Foundations.ProfiniteGroups.WordExpansion.Expansion

noncomputable section

namespace PadicSections
namespace G
namespace GenusOneDeterminantLaw
namespace TwoLetterDeterminant

variable {l : ℕ} [Fact l.Prime] {F : Type} [Group F] [TopologicalSpace F]

theorem hom_zero {d : ℕ} (x : Fin d → F)
    (hd : Dense ((Subgroup.closure (Set.range x) : Subgroup F) : Set F))
    (ψ : F → ℤ_[l]) (hc : Continuous ψ) (hm : ∀ g h, ψ (g * h) = ψ g + ψ h) (hx : ∀ i, ψ (x i) = 0) :
    ∀ g, ψ g = 0 := by
  let φ : F →* Multiplicative ℤ_[l] :=
    MonoidHom.mk' (fun g => Multiplicative.ofAdd (ψ g)) (fun g h => by rw [hm, ofAdd_add])
  have hker : (φ.ker : Set F) = ψ ⁻¹' {0} := by
    ext g; simp [φ, MonoidHom.mem_ker]
  have hcl : IsClosed (φ.ker : Set F) := by
    rw [hker]; exact isClosed_singleton.preimage hc
  have hle : Subgroup.closure (Set.range x) ≤ φ.ker :=
    (Subgroup.closure_le _).2 (by rintro _ ⟨i, rfl⟩; simp [φ, MonoidHom.mem_ker, hx])
  intro g
  have h1 : g ∈ closure ((Subgroup.closure (Set.range x) : Subgroup F) : Set F) := hd g
  have h2 : g ∈ (φ.ker : Set F) := closure_minimal hle hcl h1
  rw [hker] at h2
  simpa using h2

theorem one_letter_coordinate_mul {x : Fin 2 → F} {fi : List (Fin 2) → F → ℤ_[l]} (hP : HasNonzeroRiemannRochSpace.IsWordCoordinateSystem l x fi) (a : Fin 2) (g h : F) :
    fi [a] (g * h) = fi [a] g + fi [a] h := by
  rw [hP.2.2.2.2 [a] g h]
  simp [Finset.sum_range_succ, hP.2.1]
  ring

theorem two_letter_coordinate_mul {x : Fin 2 → F} {fi : List (Fin 2) → F → ℤ_[l]} (hP : HasNonzeroRiemannRochSpace.IsWordCoordinateSystem l x fi) (a b : Fin 2) (g h : F) :
    fi [a, b] (g * h) = fi [a, b] g + fi [a] g * fi [b] h + fi [a, b] h := by
  rw [hP.2.2.2.2 [a, b] g h]
  simp [Finset.sum_range_succ, hP.2.1]
  ring

theorem shuffle_one_zero_eq_neg {x : Fin 2 → F} {fi : List (Fin 2) → F → ℤ_[l]} (hS : HasNonzeroRiemannRochSpace.Setting l x) (hP : HasNonzeroRiemannRochSpace.IsWordCoordinateSystem l x fi)
    (c : F) (h0 : fi [0] c = 0) : fi [1, 0] c = - fi [0, 1] c := by
  have := hom_zero x hS.2.1.1 (fun g => fi [0, 1] g + fi [1, 0] g - fi [0] g * fi [1] g)
    (((hP.1 _).add (hP.1 _)).sub ((hP.1 _).mul (hP.1 _)))
    (fun g h => by simp only [one_letter_coordinate_mul hP, two_letter_coordinate_mul hP]; ring)
    (fun i => by rw [hP.2.2.2.1, hP.2.2.2.1, hP.2.2.2.1, hP.2.2.2.1]; fin_cases i <;> simp)
    c
  rw [h0] at this
  linear_combination this

theorem shuffle_repeat_eq_zero {x : Fin 2 → F} {fi : List (Fin 2) → F → ℤ_[l]} (hS : HasNonzeroRiemannRochSpace.Setting l x) (hP : HasNonzeroRiemannRochSpace.IsWordCoordinateSystem l x fi)
    (c : F) (a : Fin 2) (h0 : fi [a] c = 0) : fi [a, a] c = 0 := by
  have := hom_zero x hS.2.1.1 (fun g => 2 * fi [a, a] g - fi [a] g * fi [a] g + fi [a] g)
    ((((continuous_const.mul (hP.1 _))).sub ((hP.1 _).mul (hP.1 _))).add (hP.1 _))
    (fun g h => by simp only [one_letter_coordinate_mul hP, two_letter_coordinate_mul hP]; ring)
    (fun i => by rw [hP.2.2.2.1, hP.2.2.2.1]; fin_cases a <;> fin_cases i <;> simp)
    c
  rw [h0] at this
  have h2 : (2 : ℤ_[l]) * fi [a, a] c = 0 := by linear_combination this
  rcases mul_eq_zero.1 h2 with h | h
  · exact absurd h two_ne_zero
  · exact h

theorem twoLetterDeterminantLaw_holds : TwoLetterDeterminantLaw := by
  intro l _ F _ _ _ _ _ _ x fi hS hP c h0 h1 de
  have hW := HasNonzeroRiemannRochSpace.automorphism_matrix_law_of_expansion HasNonzeroRiemannRochSpace.word_expansion_holds l F 2 x fi hS hP de (fun i hi => by have := i.2; omega)
  obtain ⟨_, _, _, hR, hE, _⟩ := hW
  rw [hE [0, 1] c]
  have hw : HasNonzeroRiemannRochSpace.wordWeight₂ [(0 : Fin 2), 1] = 2 := by simp [HasNonzeroRiemannRochSpace.wordWeight₂, HasNonzeroRiemannRochSpace.wt]
  rw [hw, ShortWordSums.wsum_two_letters_length_le_two]
  have hR0 : HasNonzeroRiemannRochSpace.R l x fi de [0, 1] [] = 0 := by
    simp [HasNonzeroRiemannRochSpace.R, HasNonzeroRiemannRochSpace.ev, HasNonzeroRiemannRochSpace.IteratedWordDifference, hP.2.2.1]
  have hRij : ∀ i j : Fin 2, HasNonzeroRiemannRochSpace.R l x fi de [0, 1] [i, j] = fi [0] (de (x i)) * fi [1] (de (x j)) := by
    intro i j
    have hij : HasNonzeroRiemannRochSpace.wordWeight₂ [(0 : Fin 2), 1] = HasNonzeroRiemannRochSpace.wordWeight₂ [i, j] := by
      fin_cases i <;> fin_cases j <;> simp [HasNonzeroRiemannRochSpace.wordWeight₂, HasNonzeroRiemannRochSpace.wt]
    rw [hR [0, 1] [i, j] hij]
    fin_cases i <;> fin_cases j <;> simp [HasNonzeroRiemannRochSpace.wt]
  rw [hR0, hRij, hRij, hRij, hRij, h0, h1, shuffle_repeat_eq_zero hS hP c 0 h0, shuffle_repeat_eq_zero hS hP c 1 h1, shuffle_one_zero_eq_neg hS hP c h0]
  ring

end TwoLetterDeterminant
end GenusOneDeterminantLaw
end G
end PadicSections
