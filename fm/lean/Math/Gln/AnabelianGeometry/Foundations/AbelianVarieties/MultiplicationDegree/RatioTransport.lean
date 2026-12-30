import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.RatioField

noncomputable section

open Classical

namespace PadicSections.G.SectionQuotientSetAction

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree IntermediateField

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem map_k0 (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ a ∈ k0 K k Ω, σ a = a) :
    (k0 K k Ω).map σ.toAlgHom = k0 K k Ω := by
  ext x
  constructor
  · rintro ⟨c, hc, rfl⟩
    show σ c ∈ k0 K k Ω
    rw [hσ c hc]; exact hc
  · intro hx
    exact ⟨x, hx, hσ x hx⟩

theorem qs_smul_eq_image (T : ThetaVarietyData K Ω) (hS : ∀ (N : ℕ) (F : Finset T.M), 2 ≤ N →
      ∃ B : Fin N → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 0 ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0)
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ a ∈ k0 K k Ω, σ a = a) (X : T.M) :
    SectionRatiosAt K k Ω T (σ • X) = σ '' SectionRatiosAt K k Ω T X := by
  ext a
  constructor
  · rintro ⟨N, f, g, hN, hf, hg, hgY, rfl⟩
    obtain ⟨B, hB, hBs, hBY⟩ := hS N {X, σ • X} hN
    have d1 := hBY X (by simp)
    have d2 := hBY (σ • X) (by simp)
    have ef := ((hf B hB hBs).1 X d1).2.2 σ hσ
    have eg := ((hg B hB hBs).1 X d1).2.2 σ hσ
    beta_reduce at ef eg
    have hgX : g X ≠ 0 := by
      intro h0
      apply hgY
      have : g (σ • X) / T.ThetaTranslateProduct B (σ • X) = 0 := by rw [eg, h0, zero_div, map_zero]
      rcases div_eq_zero_iff.1 this with h1 | h1
      · exact h1
      · exact absurd h1 d2
    refine ⟨f X / g X, ⟨N, f, g, hN, hf, hg, hgX, rfl⟩, ?_⟩
    have e1 : f X / g X = (f X / T.ThetaTranslateProduct B X) / (g X / T.ThetaTranslateProduct B X) := by field_simp
    have e2 : f (σ • X) / g (σ • X) =
        (f (σ • X) / T.ThetaTranslateProduct B (σ • X)) / (g (σ • X) / T.ThetaTranslateProduct B (σ • X)) := by field_simp
    rw [e1, e2, map_div₀, ef, eg]
  · rintro ⟨b, ⟨N, f, g, hN, hf, hg, hgX, rfl⟩, rfl⟩
    obtain ⟨B, hB, hBs, hBY⟩ := hS N {X, σ • X} hN
    have d1 := hBY X (by simp)
    have d2 := hBY (σ • X) (by simp)
    have ef := ((hf B hB hBs).1 X d1).2.2 σ hσ
    have eg := ((hg B hB hBs).1 X d1).2.2 σ hσ
    beta_reduce at ef eg
    have hgY : g (σ • X) ≠ 0 := by
      intro h0
      have : σ (g X / T.ThetaTranslateProduct B X) = 0 := by rw [← eg, h0, zero_div]
      rw [map_eq_zero] at this
      rcases div_eq_zero_iff.1 this with h1 | h1
      · exact hgX h1
      · exact d1 h1
    refine ⟨N, f, g, hN, hf, hg, hgY, ?_⟩
    have e1 : f X / g X = (f X / T.ThetaTranslateProduct B X) / (g X / T.ThetaTranslateProduct B X) := by field_simp
    have e2 : f (σ • X) / g (σ • X) =
        (f (σ • X) / T.ThetaTranslateProduct B (σ • X)) / (g (σ • X) / T.ThetaTranslateProduct B (σ • X)) := by field_simp
    rw [e1, e2, map_div₀, ef, eg]

theorem ratioSet_add_of_mem_lattice (T : ThetaVarietyData K Ω) (hS : ∀ (N : ℕ) (F : Finset T.M), 2 ≤ N →
      ∃ B : Fin N → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 0 ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0)
    (X : T.M) (y : T.M) (hy : y ∈ T.Λ) :
    SectionRatiosAt K k Ω T (X + y) = SectionRatiosAt K k Ω T X := by
  have key : ∀ (N : ℕ) (f g : T.M → Ω), 2 ≤ N → f ∈ T.Sec (k0 K k Ω) N 0 →
      g ∈ T.Sec (k0 K k Ω) N 0 →
      (g (X + y) ≠ 0 ↔ g X ≠ 0) ∧ f (X + y) / g (X + y) = f X / g X := by
    intro N f g hN hf hg
    obtain ⟨B, hB, hBs, hBY⟩ := hS N {X, X + y} hN
    have d1 := hBY X (by simp)
    have d2 := hBY (X + y) (by simp)
    have ef := ((hf B hB hBs).1 X d1).2.1 y hy
    have eg := ((hg B hB hBs).1 X d1).2.1 y hy
    beta_reduce at ef eg
    refine ⟨?_, ?_⟩
    · constructor
      · intro h1 h0
        apply h1
        have : g (X + y) / T.ThetaTranslateProduct B (X + y) = 0 := by rw [eg, h0, zero_div]
        rcases div_eq_zero_iff.1 this with h2 | h2
        · exact h2
        · exact absurd h2 d2
      · intro h1 h0
        apply h1
        have : g X / T.ThetaTranslateProduct B X = 0 := by rw [← eg, h0, zero_div]
        rcases div_eq_zero_iff.1 this with h2 | h2
        · exact h2
        · exact absurd h2 d1
    · have e1 : f X / g X = (f X / T.ThetaTranslateProduct B X) / (g X / T.ThetaTranslateProduct B X) := by field_simp
      have e2 : f (X + y) / g (X + y) =
          (f (X + y) / T.ThetaTranslateProduct B (X + y)) / (g (X + y) / T.ThetaTranslateProduct B (X + y)) := by field_simp
      rw [e1, e2, ef, eg]
  ext a
  constructor
  · rintro ⟨N, f, g, hN, hf, hg, hgY, rfl⟩
    obtain ⟨k1, k2⟩ := key N f g hN hf hg
    exact ⟨N, f, g, hN, hf, hg, k1.1 hgY, k2⟩
  · rintro ⟨N, f, g, hN, hf, hg, hgY, rfl⟩
    obtain ⟨k1, k2⟩ := key N f g hN hf hg
    exact ⟨N, f, g, hN, hf, hg, k1.2 hgY, k2.symm⟩

end PadicSections.G.SectionQuotientSetAction
