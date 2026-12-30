import Gln.ArtinConjecture.GaloisFields.Statements.ChainIndependence.ShortRemainder
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.HomologyChange
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble

variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem boundarySimplex_mono (X : Setup K N) {c₁ c : ℝ} (h : c₁ ≤ c) (s : Finset X.Z) (hs : X.Bdc c₁ s) : X.Bdc c s := by
  obtain ⟨a, ha, v, hv, hl, hy⟩ := hs
  exact ⟨a, ha, v, hv, hl, fun y hy' => lt_of_lt_of_le (hy y hy') h⟩

theorem short_mono (X : Setup K N) {c₁ c : ℝ} (h : c₁ ≤ c) (z : X.Z) (hs : X.Short c₁ z) : X.Short c z := by
  obtain ⟨v, hv, hl, hy⟩ := hs
  exact ⟨v, hv, hl, lt_of_lt_of_le hy h⟩

theorem isFund_mono (X : Setup K N) (o : Fin (Fintype.card X.ι) ≃ X.ι) {c₁ c : ℝ} (h : c₁ ≤ c)
    (ch : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ) (hf : X.IsFund o c₁ ch) : X.IsFund o c ch := by
  obtain ⟨h1, h2, h3⟩ := hf
  exact ⟨h1, fun e f hinv hb => h2 e f hinv (fun t ht => hb t (boundarySimplex_mono X h _ ht)),
    fun D hD f hcont hinv hs => h3 D hD f hcont hinv (fun z hz => hs z (short_mono X h z hz))⟩

theorem sum_sub {α γ : Type} [CommRing γ] (A B : α →₀ ℤ) (G : α → γ) :
    ∑ σ ∈ (A - B).support, ((A - B) σ : γ) * G σ =
      ∑ σ ∈ A.support, (A σ : γ) * G σ - ∑ σ ∈ B.support, (B σ : γ) * G σ := by
  have := Finsupp.sum_sub_index (f := A) (g := B) (h := fun σ (a : ℤ) => (a : γ) * G σ)
    (by intro a b₁ b₂; push_cast; ring)
  simpa [Finsupp.sum] using this

theorem homChg_of (h : ArtinGalois.FactorFourHomologousChains.RelZero4) : ArtinGalois.FactorFourHomologousChains.HomChgZ4 := by
  unfold ArtinGalois.FactorFourHomologousChains.HomChgZ4
  intro K _ _ N X o c ch c₁ ch' hs hc hc2 hf hsm _ hle hf₁ hsm'
  have hf' := isFund_mono X o hle ch' hf₁
  have hsupp : ∀ σ ∈ (ch - ch').support, σ ∈ ch.support ∨ σ ∈ ch'.support := by
    intro σ hσ
    have := Finsupp.support_sub hσ
    simpa [Finset.mem_union] using this
  obtain ⟨P, R, hP, hR, hPR⟩ := h K N X o c (ch - ch') hs hc hc2
    (by
      intro σ hσ
      rcases hsupp σ hσ with h1 | h1
      · exact ⟨(hf.1 σ h1).1, (hf.1 σ h1).2, hsm σ h1⟩
      · exact ⟨(hf'.1 σ h1).1, (hf'.1 σ h1).2, hsm' σ h1⟩)
    (by
      intro e f hinv hb
      have h1 := hf.2.1 e f hinv hb
      have h2 := hf'.2.1 e f hinv hb
      have := sum_sub (γ := ℤ) ch ch' (fun σ => ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (-1) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)))
      simp only [Int.cast_id] at this
      rw [this, h1, h2, sub_zero])
    (by
      intro D₀ hD f hcont hinv hsh
      have h1 := hf.2.2 D₀ hD f hcont hinv hsh
      have h2 := hf'.2.2 D₀ hD f hcont hinv hsh
      have := sum_sub (γ := ℂ) ch ch' (fun σ => (X.orient o σ : ℂ) *
        ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
          f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)))
      have e1 : ∀ A : (Fin (Fintype.card X.ι) → X.Z) →₀ ℤ,
          ∑ σ ∈ A.support, ((A σ * X.orient o σ : ℤ) : ℂ) *
            ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
              f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ)) =
          ∑ σ ∈ A.support, (A σ : ℂ) * ((X.orient o σ : ℂ) *
            ∫ y in X.openSimplexCone σ ∩ {y | 1 ≤ X.detProduct₂ y * Setup.adet (X.tag σ).out ∧ X.detProduct₂ y * Setup.adet (X.tag σ).out ≤ Real.exp 1},
              f (y, X.tag σ) * (X.detProduct₂ y : ℂ) ^ (-(N : ℂ))) := by
        intro A
        refine Finset.sum_congr rfl (fun σ _ => ?_)
        push_cast; ring
      rw [e1, this, ← e1, ← e1, h1, h2, sub_self])
  refine ⟨P, R, hP, hR, fun f hinv => ?_⟩
  have h1 := hPR f hinv
  have h2 := sum_sub (γ := ℂ) ch ch' f
  rw [h2] at h1
  linear_combination h1

end ArtinGaloisProofs.HomologyChange

theorem ArtinGalois.FactorFourHomologousChains.factorFourHomotopyOfRelZero_holds : ArtinGalois.FactorFourHomologousChains.FactorFourHomotopyOfRelZero := by
  unfold ArtinGalois.FactorFourHomologousChains.FactorFourHomotopyOfRelZero
  exact fun h => ArtinGaloisProofs.HomologyChange.homChg_of h
