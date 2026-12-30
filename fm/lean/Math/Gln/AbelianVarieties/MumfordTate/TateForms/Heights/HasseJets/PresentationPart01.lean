import Gln.AbelianVarieties.MumfordTate.TateForms.Heights.HasseJets.TripleProduct

open MvPolynomial
noncomputable section
namespace MumfordTateTateForms.LU
open MumfordTateTateForms.LG (Low)

abbrev PresentationIndex (P : Type) (B : ℕ) := P ⊕ Bool ⊕ (Option (Option P) × Fin B) ⊕ Bool

theorem card_option_presentationIndex (P : Type) [Fintype P] (B : ℕ) :
    Fintype.card (Option (PresentationIndex P B)) = (Fintype.card P + 2) * (B + 1) + 3 := by
  simp [PresentationIndex, Fintype.card_option, Fintype.card_sum, Fintype.card_prod]; ring

def PresentationVariable {V P : Type} [Fintype P] {B : ℕ} (W : Fin ((Fintype.card P + 2) * (B + 1) + 3) ↪ V) :
    Option (PresentationIndex P B) → V := fun j => W (Fintype.equivFinOfCardEq (card_option_presentationIndex P B) j)

section
variable {V P : Type} [Fintype P] {B : ℕ} (W : Fin ((Fintype.card P + 2) * (B + 1) + 3) ↪ V)

theorem presentationVariable_injective : Function.Injective (PresentationVariable W) := W.injective.comp (Equiv.injective _)

theorem range_presentationVariable : Set.range (PresentationVariable W) = Set.range W := by
  ext u; constructor
  · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨(Fintype.equivFinOfCardEq (card_option_presentationIndex P B)).symm k, by simp [PresentationVariable]⟩

def PresentationAssignmentValue {K : Type} [Field K] (θ N f1 : K) (κ : ℕ) : Option (PresentationIndex P B) → MvPolynomial P K
  | none => 0
  | some (Sum.inl ν) => X ν
  | some (Sum.inr (Sum.inl b)) => cond b (C θ) (C f1⁻¹)
  | some (Sum.inr (Sum.inr (Sum.inl p))) => p.1.elim 2 (fun v => v.elim (C θ) X) ^ κ ^ (p.2.1 + 1)
  | some (Sum.inr (Sum.inr (Sum.inr b))) => cond b (C N⁻¹) 0

def PresentationValue {K : Type} [Field K] (θ N f1 : K) (κ : ℕ) (a : V → MvPolynomial P K) : V → MvPolynomial P K :=
  Function.extend (PresentationVariable W) (PresentationAssignmentValue θ N f1 κ) a

theorem presentationValue_presentationVariable {K : Type} [Field K] (θ N f1 : K) (κ : ℕ) (a : V → MvPolynomial P K) (j) :
    PresentationValue W θ N f1 κ a (PresentationVariable W j) = PresentationAssignmentValue θ N f1 κ j :=
  (presentationVariable_injective W).extend_apply _ _ _

theorem presentationValue_of_notMem_range {K : Type} [Field K] (θ N f1 : K) (κ : ℕ) (a : V → MvPolynomial P K) {u : V}
    (hu : u ∉ Set.range W) : PresentationValue W θ N f1 κ a u = a u :=
  Function.extend_apply' _ _ _ (by rintro ⟨j, rfl⟩; exact hu ⟨_, rfl⟩)
end

theorem aeval_option_aeval_X_none_eq_C {P K : Type} [Field K] (f : Polynomial ℤ) (θ : K) :
    aeval (fun v : Option P => v.elim (C θ) X) (Polynomial.aeval (X none : MvPolynomial (Option P) ℤ) f)
      = C (f.aeval θ) := by
  rw [← Polynomial.aeval_algHom_apply]
  simp only [aeval_X, Option.elim]
  rw [← MvPolynomial.algebraMap_eq, Polynomial.aeval_algebraMap_apply]

theorem hasseJet_presentation_first_part (V P T : Type) [Fintype V] [DecidableEq V] [Fintype P] [Fintype T] (B : ℕ)
    (f : Polynomial ℤ) (W : Fin ((Fintype.card P + 2) * (B + 1) + 3) ↪ V) : ∃ c : ℕ, ∀ κ : ℕ, 1 ≤ κ →
    ∀ (K : Type) [Field K] (θ N : K) (a : V → MvPolynomial P K) (ε : T → MvPolynomial P K), N ≠ 0 →
      f.derivative.aeval θ ≠ 0 → Szd (P := P) θ (κ ^ B) (C N) → (∀ i, Szd θ (κ ^ B) (ε i)) →
      (∀ u ∉ Set.range W, Szd θ (κ ^ B) (N • a u)) →
      (∀ u, Szd θ (c * κ ^ B) ((N * f.derivative.aeval θ) • PresentationValue W θ N (f.derivative.aeval θ) κ a u)) ∧
      (∀ i, Szd θ (c * κ ^ B) ((N * f.derivative.aeval θ) • ε i)) ∧
      Szd (P := P) θ (c * κ ^ B) (C (N * f.derivative.aeval θ)) := by
  obtain ⟨C3, hC3⟩ := exists_low_mul_mul (Option P)
  obtain ⟨s0, hs0, hfp⟩ := exists_one_le_low (Polynomial.aeval (X none : MvPolynomial (Option P) ℤ) f.derivative)
  refine ⟨C3 * s0, fun κ hκ K _ θ N a ε hN hf1 hNs hεs has => ?_⟩
  have hs : 0 < s0 * κ ^ B := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have hsB : κ ^ B ≤ s0 * κ ^ B := Nat.le_mul_of_pos_left _ (by omega)
  have hfps := low_of_low_of_le hfp (Nat.le_mul_of_pos_right s0 (pow_pos (by omega : 0 < κ) B))
  have h1 : Low (s0 * κ ^ B) (1 : MvPolynomial (Option P) ℤ) := low_one₂ _
  have key : ∀ (x : MvPolynomial P K) (F1 F2 F3 : MvPolynomial (Option P) ℤ), Low (s0 * κ ^ B) F1 →
      Low (s0 * κ ^ B) F2 → Low (s0 * κ ^ B) F3 →
      x = aeval (fun v : Option P => v.elim (C θ) X) F1 * aeval (fun v : Option P => v.elim (C θ) X) F2 *
        aeval (fun v : Option P => v.elim (C θ) X) F3 → Szd θ (C3 * s0 * κ ^ B) x := by
    intro x F1 F2 F3 h1 h2 h3 hx
    refine ⟨F1 * F2 * F3, ?_, by rw [hx]; simp⟩
    rw [mul_assoc C3]; exact hC3 _ F1 F2 F3 hs h1 h2 h3
  have hfpv := aeval_option_aeval_X_none_eq_C (P := P) f.derivative θ
  obtain ⟨FN, hFN, hFNe⟩ := hNs
  have hFN' := low_of_low_of_le hFN hsB
  have hX1 : 1 ≤ s0 * κ ^ B := hs
  refine ⟨fun u => ?_, fun i => ?_, ?_⟩
  · by_cases hu : u ∈ Set.range W
    · rw [← range_presentationVariable] at hu
      obtain ⟨j, rfl⟩ := hu
      rw [presentationValue_presentationVariable]
      rcases j with _ | ν | b | ⟨_ | v, u⟩ | b
      · exact key _ 0 1 1 (low_zero₂ _) h1 h1 (by simp [PresentationAssignmentValue])
      · exact key _ FN _ (X (some ν)) hFN' hfps (low_X₂ _ hX1)
          (by simp [PresentationAssignmentValue, ← hFNe, hfpv, smul_eq_C_mul] <;> ring)
      · cases b
        · exact key _ FN 1 1 hFN' h1 h1 (by
            rw [← hFNe]; simp only [PresentationAssignmentValue, cond_false, map_one, mul_one, smul_eq_C_mul, ← C_mul]
            congr 1; field_simp)
        · exact key _ FN _ (X none) hFN' hfps (low_X₂ _ hX1)
            (by simp [PresentationAssignmentValue, ← hFNe, hfpv, smul_eq_C_mul] <;> ring)
      · have hk : κ ^ (u.1 + 1) ≤ s0 * κ ^ B := (Nat.pow_le_pow_right hκ u.2).trans hsB
        exact key _ FN _ (C (2 ^ κ ^ (u.1 + 1))) hFN' hfps (low_C_two_pow hk)
          (by simp [PresentationAssignmentValue, ← hFNe, hfpv, smul_eq_C_mul] <;> ring)
      · have hk : κ ^ (u.1 + 1) ≤ s0 * κ ^ B := (Nat.pow_le_pow_right hκ u.2).trans hsB
        exact key _ FN _ (X v ^ κ ^ (u.1 + 1)) hFN' hfps (low_X_pow₂ _ hk)
          (by simp [PresentationAssignmentValue, ← hFNe, hfpv, smul_eq_C_mul] <;> ring)
      · cases b
        · exact key _ 0 1 1 (low_zero₂ _) h1 h1 (by simp [PresentationAssignmentValue])
        · exact key _ 1 _ 1 h1 hfps h1 (by
            rw [hfpv]; simp only [PresentationAssignmentValue, cond_true, map_one, one_mul, mul_one, smul_eq_C_mul, ← C_mul]
            congr 1; field_simp)
    · obtain ⟨Fa, hFa, hFae⟩ := has u hu
      rw [presentationValue_of_notMem_range W _ _ _ _ _ hu]
      exact key _ 1 _ Fa h1 hfps (low_of_low_of_le hFa hsB)
        (by rw [hfpv, ← hFae]; simp [smul_eq_C_mul] <;> ring)
  · obtain ⟨Fe, hFe, hFee⟩ := hεs i
    exact key _ FN _ Fe hFN' hfps (low_of_low_of_le hFe hsB) (by rw [hfpv, ← hFNe, ← hFee]; simp [smul_eq_C_mul] <;> ring)
  · exact key _ FN _ 1 hFN' hfps h1 (by rw [hfpv, ← hFNe]; simp)

end MumfordTateTateForms.LU
