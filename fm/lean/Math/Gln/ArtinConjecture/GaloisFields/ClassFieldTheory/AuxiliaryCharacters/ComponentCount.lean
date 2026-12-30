import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.AuxiliaryCharacters.NondiagonalComponentPairings
set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_chars
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.LocalGlobalCompatibilityInputs ArtinGalois.E ArtinGalois.BaseChangeIntermediate ArtinGalois.ConverseMainTheoremsReduction ArtinGalois.EL ArtinGalois.InducedDatumApproximation

theorem sum_sub_le {n : ℕ} (c₀ : Fin n) (f : Fin n → ℕ) : ∑ c : {c // c ≠ c₀}, f c ≤ ∑ c, f c := by
  rw [← Finset.sum_subtype (Finset.univ.erase c₀) (p := fun c => c ≠ c₀) (fun x => by simp)]
  exact Finset.sum_le_sum_of_subset (Finset.erase_subset _ _)

theorem spl_fld {X Y : DworkFamily.St.Fld} [NumberField X] [NumberField Y] (h : X ≤ Y) {ℓ : ℕ} (hY : Spl ℓ Y) :
    Spl ℓ X := by
  letI := (IntermediateField.inclusion h).toRingHom.toAlgebra
  exact spl_down hY

section
variable {F M M' : Type} [Field F] [NumberField F] [Field M] [NumberField M] [Field M'] [NumberField M']
  [Algebra F M] [Algebra F M']

theorem r_le (D : Dec F M M') : D.r ≤ Module.finrank F M := by
  have h := @ArtinGaloisProofs.e_mackey.rank_sum F M M' _ _ _ _ _ _ _ _ D.r (fun i => D.M i) _ (fun i => D.nf i) D.a₁ D.a₂
    D.comm D.univ
  rw [← h]
  calc D.r = ∑ _i : Fin D.r, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      letI := D.a₂ i
      exact Module.finrank_pos
end

section
variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K]

theorem sum_finrank (D : Dec F K K) :
    ∑ c, (letI := D.a₂ c; Module.finrank K (D.M c)) = Module.finrank F K :=
  @ArtinGaloisProofs.e_mackey.rank_sum F K K _ _ _ _ _ _ _ _ D.r (fun i => D.M i) _ (fun i => D.nf i) D.a₁ D.a₂ D.comm D.univ

theorem finrank_component_algebra (D : Dec F K K) (c : Fin D.r) :
    (letI := algF D c; Module.finrank F (D.M c)) = Module.finrank F K * (letI := D.a₂ c; Module.finrank K (D.M c)) := by
  letI := D.a₂ c; letI := algF D c; haveI := tower D c
  exact (Module.finrank_mul_finrank F K (D.M c)).symm

theorem r_le_d (D : Dec F K K) : D.r ≤ Module.finrank F K := by
  rw [← sum_finrank D]
  calc D.r = ∑ _i : Fin D.r, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun i _ => by
      letI := D.a₂ i
      exact Module.finrank_pos

theorem count_le (D : Dec F K K) (c₀ : Fin D.r)
    (D2 : ∀ c c' : Fin D.r, letI := algF D c; letI := algF D c'; Dec F (D.M c) (D.M c'))
    (k : {c // c ≠ c₀} → {c // c ≠ c₀} → ℕ) (hk : ∀ c c', k c c' ≤ (letI := algF D c'.1; letI := algF D c.1; (D2 c'.1 c.1).r)) :
    ∑ c, ∑ c', k c c' ≤ Module.finrank F K ^ 4 := by
  set d := Module.finrank F K
  have h1 : ∀ c : {c // c ≠ c₀}, ∑ c', k c c' ≤ d * d := by
    intro c
    calc ∑ c', k c c' ≤ ∑ c' : {c // c ≠ c₀}, (letI := algF D c'.1; Module.finrank F (D.M c'.1)) :=
          Finset.sum_le_sum fun c' _ => (hk c c').trans (by
            letI := algF D c'.1; letI := algF D c.1
            exact r_le (D2 c'.1 c.1))
      _ ≤ ∑ c', (letI := algF D c'; Module.finrank F (D.M c')) :=
          sum_sub_le c₀ (fun c' => letI := algF D c'; Module.finrank F (D.M c'))
      _ = ∑ c', d * (letI := D.a₂ c'; Module.finrank K (D.M c')) := Finset.sum_congr rfl fun c' _ => finrank_component_algebra D c'
      _ = d * d := by rw [← Finset.mul_sum, sum_finrank]
  have hd : 1 ≤ d := Module.finrank_pos
  calc ∑ c, ∑ c', k c c' ≤ ∑ _c : {c // c ≠ c₀}, d * d := Finset.sum_le_sum fun c _ => h1 c
    _ ≤ ∑ _c : Fin D.r, d * d := sum_sub_le c₀ (fun _ => d * d)
    _ = D.r * (d * d) := by simp
    _ ≤ d * (d * d) := Nat.mul_le_mul_right _ (r_le_d D)
    _ ≤ d ^ 4 := by
      have : d * (d * d) * 1 ≤ d * (d * d) * d := Nat.mul_le_mul_left _ hd
      calc d * (d * d) = d * (d * d) * 1 := by ring
        _ ≤ d * (d * d) * d := this
        _ = d ^ 4 := by ring
end

end ArtinGaloisProofs.e_chars
