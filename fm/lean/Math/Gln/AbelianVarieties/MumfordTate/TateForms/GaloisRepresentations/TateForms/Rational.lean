import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSystems.TorsionData
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.Jets
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.KleinSystems.ThetaSystemExistence
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateForms.PadicLimit
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.TateForms.LatticeComparison

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {n g : ℕ} {K : IntermediateField ℚ ℂ} {ι : Type} [Fintype ι] {X : GalRep K n}
  {Rel : (ℂ ≃+* ℂ) → ℕ → Matrix (Fin n) (Fin n) ℤ → Prop}

variable {V A : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup A]

def finKron {S : Type*} [CommRing S] (r : ℕ) (M : Matrix (Fin n) (Fin n) S) :
    Matrix (Fin r → Fin n) (Fin r → Fin n) S := Matrix.of fun i j => ∏ s, M (i s) (j s)

theorem finKron_mul {S : Type*} [CommRing S] (r : ℕ) (M N : Matrix (Fin n) (Fin n) S) :
    finKron r (M * N) = finKron r M * finKron r N := by
  ext i j
  simp only [finKron, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  simp only [Finset.prod_mul_distrib]

theorem finKron_one {S : Type*} [CommRing S] (r : ℕ) :
    finKron r (1 : Matrix (Fin n) (Fin n) S) = 1 := by
  ext i j
  simp only [finKron, Matrix.of_apply, Matrix.one_apply]
  by_cases h : i = j
  · simp [h]
  · obtain ⟨s, hs⟩ := Function.ne_iff.mp h
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ s) (if_neg hs)

theorem fin_fixed_iff {S : Type*} [CommRing S] {k : ℕ} (R : Matrix (Fin n) (Fin n) S) (c : S)
    (e : (Fin (2 * k) → Fin n) → S) :
    FormFixed R c e ↔ e ᵥ* finKron (2 * k) R = c ^ k • e := by
  rw [funext_iff]; rfl

theorem fin_transfer {S : Type*} [CommRing S] {k : ℕ} {R R' M : Matrix (Fin n) (Fin n) S} {c : S}
    {e : (Fin (2 * k) → Fin n) → S} (h : R' * M = M * R) (he : FormFixed R' c e) :
    FormFixed R c (e ᵥ* finKron (2 * k) M) := by
  rw [fin_fixed_iff] at he ⊢
  rw [vecMul_vecMul, ← finKron_mul, ← h, finKron_mul, ← vecMul_vecMul, he, smul_vecMul]

theorem fin_span_map (r : ℕ) (M : Matrix (Fin n) (Fin n) ℤ)
    (W : Submodule ℚ ((Fin r → Fin n) → ℚ)) (l : ℕ) [Fact l.Prime] :
    padicSpan (W.map (vecMulLinear (finKron r (M.map (Int.cast : ℤ → ℚ))))) l
      = (padicSpan W l).map (vecMulLinear (finKron r (M.map (Int.cast : ℤ → ℚ_[l])))) := by
  unfold padicSpan
  rw [Submodule.map_span, Submodule.map_coe, Set.image_image, Set.image_image]
  congr 2
  ext w j
  simp [vecMul, dotProduct, finKron]

def finFix (u : V →+ A) (b : Fin n → V) {G : (ℂ ≃+* ℂ) → Prop} (φ : ∀ σ, G σ → A →+ A) (l : ℕ)
    [Fact l.Prime] (k : ℕ) (F : IntermediateField ℚ ℂ) : Set ((Fin (2 * k) → Fin n) → ℚ_[l]) :=
  {e | ∀ σ (h : G σ), (∀ z ∈ F, σ z = z) →
    ∀ R, IsTateMatrix u b l (φ σ h) R →
      FormFixed (R.map (↑)) (((cyclotomicCharacter ℂ l σ : ℤ_[l]ˣ) : ℤ_[l]) : ℚ_[l]) e}

theorem fin_step (core : CoreStatement) [NumberField K] (u : V →+ A)
    (hu : Function.Surjective u) (b : Module.Basis (Fin n) ℤ u.ker) (L : (Fin n → ℝ) ≃ₗ[ℝ] V)
    (h₁ : ∀ x, u (L x) = 0 → ∀ a, ∃ m : ℤ, x a = m)
    {G : (ℂ ≃+* ℂ) → Prop} (φ : ∀ σ, G σ → A →+ A)
    (Θ : Klein K n g ι fun σ N U => ∃ h : G σ, ∀ m : Fin n → ℤ,
      φ σ h (u (L fun a => (m a : ℝ) / N)) = u (L fun a => ((U *ᵥ m) a : ℝ) / N)) (k : ℕ)
    (hn : n ≠ 0) (hI : I ∈ K) (hJ : Θ.Jets) :
    ∃ W : Submodule ℚ ((Fin (2 * k) → Fin n) → ℚ), ∀ (l : ℕ) [Fact l.Prime],
      (padicSpan W l : Set _) = finFix u (fun i => (b i : V)) φ l k K := by
  obtain ⟨X, ⟨T⟩, hrel⟩ := Θ.exists_thetaSystem_of_klein hn hJ
  obtain ⟨W, hW⟩ := span_fixed X
    (fun l l' hl hl' => core K hI n X l l' hl hl' (T.torsionData hI hl hl')) k
  obtain ⟨M, hM, hint⟩ := tate_intertwine u b L h₁
  refine ⟨W.map (vecMulLinear (finKron _ (M.map (Int.cast : ℤ → ℚ)))), fun l hl => ?_⟩
  choose R' hR' using exists_limit X l
  have key : ∀ (γ : ℂ ≃ₐ[K] ℂ) (h : G γ.toRingEquiv) R,
      IsTateMatrix u (fun i => (b i : V)) l (φ _ h) R →
      (R' γ).map ((↑) : ℤ_[l] → ℚ_[l]) * M.map (Int.cast : ℤ → ℚ_[l])
        = M.map (Int.cast : ℤ → ℚ_[l]) * R.map (↑) := by
    intro γ h R hR
    have := hint l (φ _ h) R (R' γ) hR fun ν => by
      obtain ⟨U, ⟨h', hU⟩, hU'⟩ := hrel γ (l ^ ν) (pow_ne_zero _ hl.out.ne_zero)
      exact ⟨U, hU'.trans (hR' γ ν).symm, hU⟩
    have h2 := congrArg (fun Z => Matrix.map Z (PadicInt.Coe.ringHom (p := l))) this
    simp only [Matrix.map_mul] at h2
    convert h2 using 2 <;> first | rfl | (ext i j; simp)
  have hdet : IsUnit (M.map (Int.cast : ℤ → ℚ_[l])).det := by
    rw [← Int.cast_det]
    exact (Int.cast_ne_zero.mpr hM).isUnit
  rw [fin_span_map, Submodule.map_coe, hW l R' hR']
  set Q := M.map (Int.cast : ℤ → ℚ_[l])
  ext e
  constructor
  · rintro ⟨e', he', rfl⟩ σ h hσ R hR
    let γ : ℂ ≃ₐ[K] ℂ := AlgEquiv.ofRingEquiv (f := σ) fun z => hσ z z.2
    exact fin_transfer (key γ h R hR) (he' γ)
  · intro he
    refine ⟨e ᵥ* finKron _ Q⁻¹, fun γ => ?_, ?_⟩
    · obtain ⟨U, ⟨h, -⟩, -⟩ := hrel γ 1 one_ne_zero
      obtain ⟨R, hR, -⟩ := existsUnique_tateMatrix u hu b l (φ _ h)
      refine fin_transfer ?_ (he _ h (fun z hz => γ.commutes ⟨z, hz⟩) R hR)
      have h3 := key γ h R hR
      calc _ = Q⁻¹ * (Q * R.map (↑)) * Q⁻¹ := by
            rw [← mul_assoc, nonsing_inv_mul _ hdet, one_mul]
        _ = _ := by rw [← h3, mul_assoc, mul_assoc, mul_nonsing_inv _ hdet, mul_one]
    · rw [vecMulLinear_apply, vecMul_vecMul, ← finKron_mul, nonsing_inv_mul _ hdet, finKron_one,
        vecMul_one]

theorem tateForms_rational (core : CoreStatement) [NumberField K] (u : V →+ A)
    (hu : Function.Surjective u) (b : Module.Basis (Fin n) ℤ u.ker) (L : (Fin n → ℝ) ≃ₗ[ℝ] V)
    (h₁ : ∀ x, u (L x) = 0 → ∀ a, ∃ m : ℤ, x a = m)
    {G : (ℂ ≃+* ℂ) → Prop} (φ : ∀ σ, G σ → A →+ A)
    (Θ : Klein K n g ι fun σ N U => ∃ h : G σ, ∀ m : Fin n → ℤ,
      φ σ h (u (L fun a => (m a : ℝ) / N)) = u (L fun a => ((U *ᵥ m) a : ℝ) / N)) (k : ℕ) :
    ∃ W : Submodule ℚ ((Fin (2 * k) → Fin n) → ℚ), ∀ (l : ℕ) [Fact l.Prime],
      (padicSpan W l : Set _) = TateForms u (fun i => (b i : V)) φ l k := by
  classical
  rcases eq_or_ne n 0 with rfl | hn
  · refine ⟨⊤, fun l hl => ?_⟩
    have : padicSpan (⊤ : Submodule ℚ ((Fin (2 * k) → Fin 0) → ℚ)) l = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_padicSpan, finrank_top, Module.finrank_fintype_fun_eq_card,
        Module.finrank_fintype_fun_eq_card]
    rw [this]
    refine Set.Subset.antisymm (fun e _ => ?_) fun _ _ => trivial
    refine ⟨⊥, inferInstance, fun σ h _ R _ j => ?_⟩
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
  refine ⟨W, fun l hl => Set.Subset.antisymm ?_ ?_⟩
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
