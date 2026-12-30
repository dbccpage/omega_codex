import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AdaptedIntegralModel.ResidualTriangularForm
set_option autoImplicit false
set_option linter.unusedSectionVars false
open scoped Matrix
open AutomorphyLiftingStatement LocalLiftingRing
open scoped IntermediateField
noncomputable section
namespace ArtinGaloisProofs.SchurConjugationElimination
section adapt3
variable {p : ℕ} [Fact p.Prime] {Γ : Type} [Group Γ]

theorem mat_mem {E : Cf p} {M N : Matrix (Fin p) (Fin p) (Ql p)} (hM : ∀ i j, M i j ∈ E) (hN : ∀ i j, N i j ∈ E) :
    ∀ i j, (M * N) i j ∈ E := fun i j => by
  rw [Matrix.mul_apply]; exact sum_mem fun k _ => mul_mem (hM i k) (hN k j)

theorem ext_field (E : Cf p) (hE : FiniteDimensional ℚ_[p] E) (M N : Matrix (Fin p) (Fin p) (Ql p)) :
    ∃ E' : Cf p, FiniteDimensional ℚ_[p] E' ∧ E ≤ E' ∧ ∀ i j, M i j ∈ E' ∧ N i j ∈ E' := by
  let S : Set (Ql p) := Set.range (fun ij : Fin p × Fin p => M ij.1 ij.2) ∪
    Set.range (fun ij : Fin p × Fin p => N ij.1 ij.2)
  have hS : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  haveI : Finite S := hS.to_subtype
  haveI : FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] S) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  refine ⟨E ⊔ IntermediateField.adjoin ℚ_[p] S, inferInstance, le_sup_left, fun i j => ⟨?_, ?_⟩⟩
  · exact (le_sup_right : IntermediateField.adjoin ℚ_[p] S ≤ _)
      (IntermediateField.subset_adjoin _ _ (Or.inl ⟨(i, j), rfl⟩))
  · exact (le_sup_right : IntermediateField.adjoin ℚ_[p] S ≤ _)
      (IntermediateField.subset_adjoin _ _ (Or.inr ⟨(i, j), rfl⟩))

theorem adapt (hp2 : p ≠ 2) (H H' : Subgroup Γ) (hH' : H' ≤ H)
    (hflip : ∀ a ∈ H, ∀ b ∈ H, a ∉ H' → b ∉ H' → a * b ∈ H')
    (R : Γ → Matrix (Fin p) (Fin p) (Ql p)) (hR : ∀ a ∈ H, ∀ b ∈ H, R (a * b) = R a * R b) (hR1 : R 1 = 1)
    (hI : ∀ g ∈ H, Int (R g)) (E : Cf p) (hE : FiniteDimensional ℚ_[p] E) (hRE : ∀ g ∈ H, ∀ i j, R g i j ∈ E)
    (hu : ∀ g ∈ H', (rdM (R g) - 1) ^ p = 0) (g₁ : Γ) (hg₁ : g₁ ∈ H) (hg₁' : g₁ ∉ H') :
    ∃ (Y Y' : Matrix (Fin p) (Fin p) (Ql p)) (ε : Fin p → Ql p) (E' : Cf p), Y * Y' = 1 ∧
      (∀ i, ε i = 1 ∨ ε i = -1) ∧ FiniteDimensional ℚ_[p] E' ∧ E ≤ E' ∧ (∀ i j, Y i j ∈ E' ∧ Y' i j ∈ E') ∧
      (∀ g ∈ H, Int (Y' * R g * Y)) ∧ (∀ g ∈ H', IsNearIdentity (Y' * R g * Y)) ∧
      (∀ g ∈ H, g ∉ H' → IsNearIdentity (Matrix.diagonal ε * (Y' * R g * Y))) := by
  obtain ⟨Q, Q', ε, hQ, hQ', hQQ', hε, hlow, hd1, hdε⟩ :=
    adapt_res hp2 H H' hH' hflip R hR hR1 hI E hE hRE hu g₁ hg₁ hg₁'
  obtain ⟨E₂, hE₂, hEE₂, hQE⟩ := ext_field E hE Q Q'
  have hint : ∀ g ∈ H, Int (Q' * R g * Q) := fun g h => (hQ'.mul (hI g h)).mul hQ
  have hmem : ∀ g ∈ H, ∀ i j, (Q' * R g * Q) i j ∈ E₂ := fun g h =>
    mat_mem (mat_mem (fun i j => (hQE i j).2) fun i j => hEE₂ (hRE g h i j)) fun i j => (hQE i j).1
  obtain ⟨ϖ, hϖ0, hϖ1, hϖ⟩ := LocalLiftingRing.unif hE₂
  have key : ∀ x : Ql p, x ∈ E₂ → ‖x‖ < 1 → ‖x‖ ≤ ‖(ϖ : Ql p)‖ := fun x hx h1 =>
    LocalLiftingRing.norm_of_dvd (a := ϖ) (b := ⟨x, mem_coefficientRing_iff.2 ⟨hx, h1.le⟩⟩) (hϖ _ h1)
  have hlow' : ∀ g ∈ H, ∀ i j, j < i → ‖(Q' * R g * Q) i j‖ ≤ ‖(ϖ : Ql p)‖ := fun g h i j hij =>
    key _ (hmem g h i j) (hlow g h i j hij)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (ϖ : Ql p) (Fact.out : p.Prime).pos
  have ht0 : t ≠ 0 := fun e => hϖ0 (by rw [← ht, e, zero_pow (Fact.out : p.Prime).ne_zero])
  have htn : ‖t‖ ^ p = ‖(ϖ : Ql p)‖ := by rw [← norm_pow, ht]
  have ht1 : ‖t‖ < 1 := by
    rw [← htn] at hϖ1
    exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) (Fact.out : p.Prime).ne_zero).1 hϖ1
  haveI : FiniteDimensional ℚ_[p] (ℚ_[p]⟮t⟯) := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral t)
  have htE : t ∈ E₂ ⊔ ℚ_[p]⟮t⟯ := (le_sup_right : ℚ_[p]⟮t⟯ ≤ _) (IntermediateField.mem_adjoin_simple_self _ t)
  obtain ⟨hdd', hdd⟩ := dg_mul_inv (n := p) ht0
  have hre : ∀ g, (dg' t : Matrix (Fin p) (Fin p) (Ql p)) * Q' * R g * (Q * dg t) =
      dg' t * (Q' * R g * Q) * dg t := fun g => by
    simp only [Matrix.mul_assoc]
  have hoff : ∀ g ∈ H, ∀ i j, i ≠ j →
      ‖((dg' t : Matrix (Fin p) (Fin p) (Ql p)) * (Q' * R g * Q) * dg t : Matrix (Fin p) (Fin p) (Ql p)) i j‖ < 1 :=
    fun g h i j hij => scale_off ht0 ht1 (hint g h) (fun a b hab => htn ▸ hlow' g h a b hab) hij
  have hεn : ∀ i, ‖ε i‖ = 1 := fun i => by rcases hε i with e | e <;> simp [e]
  refine ⟨Q * dg t, dg' t * Q', ε, E₂ ⊔ ℚ_[p]⟮t⟯, ?_, hε, inferInstance, hEE₂.trans le_sup_left, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc (dg t), hdd, Matrix.one_mul, hQQ']
  · have hdg : ∀ i j, (dg t : Matrix (Fin p) (Fin p) (Ql p)) i j ∈ E₂ ⊔ ℚ_[p]⟮t⟯ ∧
        (dg' t : Matrix (Fin p) (Fin p) (Ql p)) i j ∈ E₂ ⊔ ℚ_[p]⟮t⟯ := fun i j => by
      by_cases hij : i = j
      · subst hij
        simp only [dg, dg', Matrix.diagonal_apply_eq]
        exact ⟨pow_mem htE _, inv_mem (pow_mem htE _)⟩
      · simp only [dg, dg', Matrix.diagonal_apply_ne _ hij]
        exact ⟨zero_mem _, zero_mem _⟩
    intro i j
    exact ⟨mat_mem (fun i j => (le_sup_left : E₂ ≤ _) (hQE i j).1) (fun i j => (hdg i j).1) i j,
      mat_mem (fun i j => (hdg i j).2) (fun i j => (le_sup_left : E₂ ≤ _) (hQE i j).2) i j⟩
  · intro g h i j
    rw [hre]
    by_cases hij : i = j
    · subst hij; rw [scale_diag t ht0]; exact hint g h i i
    · exact (hoff g h i j hij).le
  · intro g h' i j
    have h := hH' h'
    rw [hre, Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij; rw [scale_diag t ht0, Matrix.one_apply_eq]; exact hd1 g h' i
    · rw [Matrix.one_apply_ne hij, sub_zero]; exact hoff g h i j hij
  · intro g h hg' i j
    rw [hre, Matrix.sub_apply, Matrix.diagonal_mul]
    by_cases hij : i = j
    · subst hij
      rw [scale_diag t ht0, Matrix.one_apply_eq]
      have e : ε i * (Q' * R g * Q) i i - 1 = ε i * ((Q' * R g * Q) i i - ε i) := by
        rcases hε i with e | e <;> rw [e] <;> ring
      rw [e, norm_mul, hεn, one_mul]; exact hdε g h hg' i
    · rw [Matrix.one_apply_ne hij, sub_zero, norm_mul, hεn, one_mul]; exact hoff g h i j hij
end adapt3
end ArtinGaloisProofs.SchurConjugationElimination
