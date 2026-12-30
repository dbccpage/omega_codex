import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateForms.Rational

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι]
variable {V A : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup A]

theorem tateForms_rational_uniform (core : CoreStatement) [NumberField K] (u : V →+ A)
    (hu : Function.Surjective u) (b : Module.Basis (Fin n) ℤ u.ker) (L : (Fin n → ℝ) ≃ₗ[ℝ] V)
    (h₁ : ∀ x, u (L x) = 0 → ∀ a, ∃ m : ℤ, x a = m)
    {G : (ℂ ≃+* ℂ) → Prop} (φ : ∀ σ, G σ → A →+ A)
    (Θ : Klein K n g ι fun σ N U => ∃ h : G σ, ∀ m : Fin n → ℤ,
      φ σ h (u (L fun a => (m a : ℝ) / N)) = u (L fun a => ((U *ᵥ m) a : ℝ) / N)) (k : ℕ) :
    ∃ (W : Submodule ℚ ((Fin (2 * k) → Fin n) → ℚ)) (F₀ : IntermediateField ℚ ℂ),
      FiniteDimensional ℚ F₀ ∧ ∀ (l : ℕ) [Fact l.Prime],
        (padicSpan W l : Set _) = TateForms u (fun i => (b i : V)) φ l k ∧
        (padicSpan W l : Set ((Fin (2 * k) → Fin n) → ℚ_[l])) = {e | ∀ σ (h : G σ),
          (∀ z ∈ F₀, σ z = z) → ∀ R, IsTateMatrix u (fun i => (b i : V)) l (φ σ h) R →
            FormFixed (R.map (↑)) (((cyclotomicCharacter ℂ l σ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) e} := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨⊤, ⊥, inferInstance, fun l hl => ?_⟩
    have : padicSpan (⊤ : Submodule ℚ ((Fin (2 * k) → Fin 0) → ℚ)) l = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_padicSpan, finrank_top, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card]
    rw [this]
    suffices H : ∀ e, e ∈ finFix u (fun i => (b i : V)) φ l k ⊥ from
      ⟨Set.Subset.antisymm (fun e _ => ⟨⊥, inferInstance, H e⟩) fun _ _ => trivial,
        Set.Subset.antisymm (fun e _ => H e) fun _ _ => trivial⟩
    intro e σ h _ R _ j
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [Fintype.sum_subsingleton _ j, pow_zero, one_mul, Finset.prod_eq_one fun s _ => s.elim0,
        mul_one]
    · exact (j ⟨0, by omega⟩).elim0
  obtain ⟨K₁, nf, Θ₁, -, hJ⟩ := Θ.exists_jets
  have step : ∀ F : IntermediateField ℚ ℂ, FiniteDimensional ℚ F → K₁ ≤ F → I ∈ F →
      ∃ W : Submodule ℚ ((Fin (2 * k) → Fin n) → ℚ), ∀ (l : ℕ) [Fact l.Prime],
        (padicSpan W l : Set _) = finFix u (fun i => (b i : V)) φ l k F := by
    intro F hF hle hI
    haveI : NumberField F := { to_finiteDimensional := hF }
    obtain ⟨Θ', -, -, -, -, hj⟩ := Θ₁.extend hle
    exact fin_step core u hu b L h₁ φ Θ' k hn hI (hj hJ)
  let S : Set (Submodule ℚ ((Fin (2 * k) → Fin n) → ℚ)) := {W | ∃ F : IntermediateField ℚ ℂ,
    FiniteDimensional ℚ F ∧ K₁ ≤ F ∧ I ∈ F ∧ ∀ (l : ℕ) [Fact l.Prime],
        (padicSpan W l : Set _) = finFix u (fun i => (b i : V)) φ l k F}
  have hS : S.Nonempty := by
    have hi : IsIntegral ℚ I := by
      refine IsIntegral.of_pow two_pos ?_
      rw [I_sq]; exact isIntegral_one.neg
    haveI := IntermediateField.adjoin.finiteDimensional hi
    have hI : I ∈ K₁ ⊔ IntermediateField.adjoin ℚ {I} :=
      (le_sup_right : _ ≤ K₁ ⊔ _) (IntermediateField.mem_adjoin_simple_self ℚ I)
    obtain ⟨W, hW⟩ := step _ (IntermediateField.finiteDimensional_sup _ _) le_sup_left hI
    exact ⟨W, _, IntermediateField.finiteDimensional_sup _ _, le_sup_left, hI, hW⟩
  have hb : BddAbove ((fun W : Submodule ℚ ((Fin (2 * k) → Fin n) → ℚ) =>
      Module.finrank ℚ W) '' S) := ⟨_, by rintro _ ⟨W, -, rfl⟩; exact W.finrank_le⟩
  obtain ⟨W, ⟨F₀, hF₀, hle, hI, hW⟩, hmax⟩ := Nat.sSup_mem (hS.image _) hb
  refine ⟨W, F₀, hF₀, fun l hl => ⟨Set.Subset.antisymm ?_ ?_, hW l⟩⟩
  · rw [hW]
    exact fun e he => ⟨F₀, hF₀, he⟩
  · rintro e ⟨F, hF, he⟩
    have hI' : I ∈ F₀ ⊔ F := (le_sup_left : _ ≤ F₀ ⊔ F) hI
    obtain ⟨W', hW'⟩ := step _ (IntermediateField.finiteDimensional_sup F₀ F)
      (hle.trans le_sup_left) hI'
    have h1 : Module.finrank ℚ W' ≤ Module.finrank ℚ W := by
      refine le_of_le_of_eq (le_csSup hb ⟨W', ?_, rfl⟩) hmax.symm
      exact ⟨_, IntermediateField.finiteDimensional_sup F₀ F, hle.trans le_sup_left, hI', hW'⟩
    have h2 : padicSpan W l ≤ padicSpan W' l := by
      rw [← SetLike.coe_subset_coe, hW, hW']
      exact fun x hx σ h hσ => hx σ h fun z hz => hσ z ((le_sup_left : _ ≤ F₀ ⊔ F) hz)
    rw [Submodule.eq_of_le_of_finrank_le h2 (by rwa [finrank_padicSpan, finrank_padicSpan]), hW']
    exact fun σ h hσ => he σ h fun z hz => hσ z ((le_sup_right : _ ≤ F₀ ⊔ F) hz)

end MumfordTateTateForms
