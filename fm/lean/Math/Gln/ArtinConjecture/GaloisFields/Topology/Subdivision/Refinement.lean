import Gln.ArtinConjecture.GaloisFields.Statements.RelativeHomology.Subdivision
set_option autoImplicit false
open NumberField Matrix MeasureTheory
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.ChainRefinement
open ArtinGalois.Z ArtinGalois.FundamentalChainEigenclass ArtinSoluble ArtinGalois.FactorFourRefinement

theorem dd {Z : Type} (n m : ℕ) (e : n = m + 1) (τ : Fin (n + 1) → Z) (f : (Fin m → Z) → ℂ) :
    ∑ k : Fin (n + 1), (-1 : ℂ) ^ k.val * ∑ j : Fin (m + 1),
      (-1 : ℂ) ^ j.val * f (fun a => τ (k.succAbove (e ▸ j.succAbove a))) = 0 := by
  subst e
  simp only [Finset.mul_sum]
  rw [← Finset.sum_product']
  refine Finset.sum_involution (fun p _ => (p.1.succAbove p.2, p.2.predAbove p.1)) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    have hf : (fun a => τ ((i.succAbove j).succAbove ((j.predAbove i).succAbove a))) =
        fun a => τ (i.succAbove (j.succAbove a)) := by
      funext a; rw [Fin.succAbove_succAbove_succAbove_predAbove]
    simp only [hf]
    have hpar : (-1 : ℂ) ^ (i.succAbove j).val * (-1 : ℂ) ^ (j.predAbove i).val =
        -((-1 : ℂ) ^ i.val * (-1 : ℂ) ^ j.val) := by
      rcases Fin.lt_or_le j.castSucc i with h | h
      · rw [Fin.succAbove_of_castSucc_lt _ _ h, Fin.predAbove_of_castSucc_lt _ _ h]
        have hi : i.val ≠ 0 := by
          intro h0; have := Fin.lt_def.mp h; simp at this; omega
        rw [Fin.val_castSucc, Fin.val_pred]
        obtain ⟨t, ht⟩ : ∃ t, i.val = t + 1 := ⟨i.val - 1, by omega⟩
        rw [ht, Nat.add_sub_cancel, pow_succ]; ring
      · rw [Fin.succAbove_of_le_castSucc _ _ h, Fin.predAbove_of_le_castSucc _ _ h]
        rw [Fin.val_succ, Fin.coe_castPred, pow_succ]; ring
    linear_combination (f fun a => τ (i.succAbove (j.succAbove a))) * hpar
  · rintro ⟨i, j⟩ _ _ hfix
    simp only [Prod.mk.injEq] at hfix
    obtain ⟨h1, h2⟩ := hfix
    rcases Fin.lt_or_le j.castSucc i with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h] at h1
      exact absurd (h1 ▸ h) (lt_irrefl _)
    · rw [Fin.succAbove_of_le_castSucc _ _ h] at h1
      have := Fin.le_def.mp h; have h1' := congrArg Fin.val h1; simp at this h1'; omega
  · intros; exact Finset.mem_univ _
  · rintro ⟨i, j⟩ _
    simp only [Fin.succAbove_succAbove_predAbove, Fin.predAbove_predAbove_succAbove]

theorem sum_add {α : Type} (A B : α →₀ ℤ) (G : α → ℂ) :
    ∑ x ∈ (A + B).support, ((A + B) x : ℂ) * G x =
      ∑ x ∈ A.support, (A x : ℂ) * G x + ∑ x ∈ B.support, (B x : ℂ) * G x := by
  have := Finsupp.sum_add_index' (f := A) (g := B) (h := fun x (r : ℤ) => (r : ℂ) * G x)
    (by intro; simp) (by intros; push_cast; ring)
  simpa [Finsupp.sum] using this




theorem card_pos {K : Type} [Field K] [NumberField K] {N : ℕ} (X : Setup K N) : 0 < Fintype.card X.ι := by
  have hne : Nonempty (K →+* ℂ) := ⟨(IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := K)).toRingHom⟩
  obtain ⟨φ⟩ := hne
  have hmem : ∃ ψ : K →+* ℂ, ψ ∈ X.Φ := by
    by_cases hφ : φ ∈ X.Φ
    · exact ⟨φ, hφ⟩
    · refine ⟨(starRingEnd ℂ).comp φ, (X.typ _).mpr ?_⟩
      have : (starRingEnd ℂ).comp ((starRingEnd ℂ).comp φ) = φ := by ext x; simp
      rw [this]; exact hφ
  obtain ⟨ψ, hψ⟩ := hmem
  exact Fintype.card_pos_iff.mpr ⟨(⟨ψ, hψ⟩, ⟨0, X.pos⟩, ⟨0, X.pos⟩)⟩

theorem refine4_of (hF : FaceSplit) (hS : SubCore) : Refine4 := by
  intro K _ _ N X c D hstd hc hcN hD hZ P R hP hR hrel
  have e : Fintype.card X.ι = Fintype.card X.ι - 1 + 1 := (Nat.succ_pred_eq_of_pos (card_pos X)).symm
  obtain ⟨B, hB, hDB⟩ := hF K N X c D hstd hc hcN hD hZ e
  have hRB : ∀ f : (Fin (Fintype.card X.ι - 1) → X.Z) → ℂ, (∀ g t, f (ArtinGalois.SmallTriangulationOrientation.tr X g t) = f t) →
      ∑ σ ∈ R.support, (R σ : ℂ) * ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (-1 : ℂ) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)) = ∑ τ ∈ B.support, (B τ : ℂ) * f τ := by
    intro f hf
    have h1 := hrel (fun σ => ∑ k : Fin (Fintype.card X.ι - 1 + 1),
        (-1 : ℂ) ^ k.val * f (fun a => σ (e ▸ k.succAbove a)))
      (by
        intro g σ
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        exact hf g (fun a => σ (e ▸ k.succAbove a)))
    beta_reduce at h1
    have h0 : ∑ τ ∈ P.support, (P τ : ℂ) * ∑ k : Fin (Fintype.card X.ι + 1), (-1 : ℂ) ^ k.val *
        ∑ j : Fin (Fintype.card X.ι - 1 + 1), (-1 : ℂ) ^ j.val *
          f (fun a => τ (k.succAbove (e ▸ j.succAbove a))) = 0 :=
      Finset.sum_eq_zero fun τ _ => by rw [dd _ _ e τ f, mul_zero]
    rw [← hDB f hf]
    linear_combination -h1 - h0
  obtain ⟨Q, R', hQ, hR', hQR⟩ := hS K N X c hstd hc e R B hR hB hRB
  refine ⟨P + Q, R', ?_, hR', ?_⟩
  · intro τ hτ
    rcases Finset.mem_union.mp (Finsupp.support_add hτ) with h | h
    · exact hP τ h
    · exact hQ τ h
  · intro f hf
    rw [hrel f hf, hQR f hf, sum_add]
    ring


end ArtinGaloisProofs.ChainRefinement

theorem ArtinGalois.FactorFourRefinement.refine4J_holds : ArtinGalois.FactorFourRefinement.Refine4J := by
  unfold ArtinGalois.FactorFourRefinement.Refine4J
  exact ArtinGaloisProofs.ChainRefinement.refine4_of
