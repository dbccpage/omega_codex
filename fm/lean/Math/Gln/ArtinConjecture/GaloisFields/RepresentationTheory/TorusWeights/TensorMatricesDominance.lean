import Gln.ArtinConjecture.GaloisFields.RepresentationTheory.TorusWeights.CharacterInjective
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix
open scoped Kronecker
noncomputable section
namespace ArtinGaloisProofs.TorusLaurentCharacters
open ArtinGalois.HarmonicFormComparison ArtinGalois.Fam
open scoped Classical

section pim
variable {I : Type} [Fintype I] [DecidableEq I] {β : I → Type} [∀ i, Fintype (β i)] [∀ i, DecidableEq (β i)]

def piMat (F : ∀ i, Matrix (β i) (β i) ℂ) : Matrix (∀ i, β i) (∀ i, β i) ℂ := Matrix.of fun p r => ∏ i, F i (p i) (r i)

theorem piMat_mul (F G : ∀ i, Matrix (β i) (β i) ℂ) : piMat F * piMat G = piMat fun i => F i * G i := by
  ext p q
  simp only [piMat, mul_apply, of_apply, Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.prod_mul_distrib]

theorem piMat_one : piMat (fun i => (1 : Matrix (β i) (β i) ℂ)) = 1 := by
  ext p q
  by_cases h : p = q
  · subst h; simp [piMat]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    simp only [piMat, of_apply, one_apply_ne h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (one_apply_ne hi)

theorem piMat_diag (v : ∀ i, β i → ℂ) : piMat (fun i => diagonal (v i)) = diagonal fun p => ∏ i, v i (p i) := by
  ext p q
  by_cases h : p = q
  · subst h; simp [piMat]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    simp only [piMat, of_apply, diagonal_apply_ne _ h]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (diagonal_apply_ne _ hi)
end pim

section posit
def Pos {n : ℕ} (d : Fin n → ℤ) : Prop := ∀ f : Fin n → ℤ, Antitone f → 0 ≤ UnitaryTraceFormula.WeylCharacterFormula₂.pr d f

theorem pos_of_le {n : ℕ} {a b : Fin n → ℤ} (h : ∀ f : Fin n → ℤ, Antitone f → UnitaryTraceFormula.WeylCharacterFormula₂.pr a f ≤ UnitaryTraceFormula.WeylCharacterFormula₂.pr b f) :
    Pos (b - a) := fun f hf => by
  have := h f hf
  simp only [UnitaryTraceFormula.WeylCharacterFormula₂.pr, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] at this ⊢
  linarith

theorem pos_add {n : ℕ} {a b : Fin n → ℤ} (ha : Pos a) (hb : Pos b) : Pos (a + b) := fun f hf => by
  have := ha f hf; have := hb f hf
  simp only [UnitaryTraceFormula.WeylCharacterFormula₂.pr, Pi.add_apply, add_mul, Finset.sum_add_distrib] at *
  linarith

theorem pos_zero {n : ℕ} : Pos (0 : Fin n → ℤ) := fun f _ => by simp [UnitaryTraceFormula.WeylCharacterFormula₂.pr]

theorem pos_sum {n : ℕ} {J : Type} (s : Finset J) (g : J → Fin n → ℤ) (h : ∀ i ∈ s, Pos (g i)) :
    Pos (fun a => ∑ i ∈ s, g i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun f _ => by simp [UnitaryTraceFormula.WeylCharacterFormula₂.pr]
  | insert x s hx ih =>
    have := pos_add (h x (Finset.mem_insert_self x s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    convert this using 1
    funext a; simp [Finset.sum_insert hx]

theorem pos_dom {n : ℕ} {d : Fin n → ℤ} (h : Pos d) : (∑ a, d a = 0) ∧ ∀ c : Fin n, 0 ≤ ∑ a ∈ Finset.univ.filter (· ≤ c), d a := by
  have h1 := h (fun _ => 1) (fun _ _ _ => le_rfl)
  have h2 := h (fun _ => -1) (fun _ _ _ => le_rfl)
  simp only [UnitaryTraceFormula.WeylCharacterFormula₂.pr, mul_one, mul_neg, Finset.sum_neg_distrib] at h1 h2
  refine ⟨by linarith, fun c => ?_⟩
  have h3 := h (fun a => if a ≤ c then 1 else 0) (fun a b hab => by
    dsimp only; split_ifs with h4 h5 <;> first | exact le_rfl | omega)
  simp only [UnitaryTraceFormula.WeylCharacterFormula₂.pr, mul_ite, mul_one, mul_zero] at h3
  rwa [Finset.sum_ite, Finset.sum_const_zero, add_zero] at h3
end posit
end ArtinGaloisProofs.TorusLaurentCharacters
