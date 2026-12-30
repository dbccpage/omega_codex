import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.RatioField
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.AlgebraicCompositum

noncomputable section

open Classical

namespace PadicSections.G.SectionRatioAlgebraic

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeQuotientField IntermediateField

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem ratio_smul (T : ThetaVarietyData K Ω) (hS : ∀ (N : ℕ) (F : Finset T.M), 2 ≤ N →
      ∃ B : Fin N → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 0 ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0)
    (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ a ∈ k0 K k Ω, σ a = a) (X : T.M) (N : ℕ) (f g : T.M → Ω) (hN : 2 ≤ N)
    (hf : f ∈ T.Sec (k0 K k Ω) N 0) (hg : g ∈ T.Sec (k0 K k Ω) N 0) (hgX : g X ≠ 0) :
    g (σ • X) ≠ 0 ∧ f (σ • X) / g (σ • X) = σ (f X / g X) := by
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
  refine ⟨hgY, ?_⟩
  have e1 : f X / g X = (f X / T.ThetaTranslateProduct B X) / (g X / T.ThetaTranslateProduct B X) := by field_simp
  have e2 : f (σ • X) / g (σ • X) =
      (f (σ • X) / T.ThetaTranslateProduct B (σ • X)) / (g (σ • X) / T.ThetaTranslateProduct B (σ • X)) := by field_simp
  rw [e1, e2, map_div₀, ef, eg]

theorem m_cop {p : ℕ} (hp : p.Prime) : ∃ m ∈ ({2, 3} : Finset ℕ), ¬ p ∣ m := by
  by_cases h2 : p = 2
  · subst h2; exact ⟨3, by simp, by decide⟩
  · refine ⟨2, by simp, fun hd => h2 ?_⟩
    exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 hd

theorem isAlgebraic_ratioField_of_mem_pointField (hPp : MultiplicationByIntegerProperty) (hPs : ThetaFunctionFourthStatement) (hS0a : S0a) (hC0 : C0) {p : ℕ} (hp : p.Prime)
    (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (Y : T.M) :
    ∀ a ∈ T.fl Y, IsAlgebraic (SectionRatioField K k Ω T Y) a := by
  have hc0 := hC0 p K k Ω hp hU
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hc0.1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hS : ∀ (N : ℕ) (F : Finset T.M), 2 ≤ N →
      ∃ B : Fin N → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 0 ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0 :=
    fun N F hN => (hS0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.2.2 N 0 F hN hF0
  set F := SectionRatioField K k Ω T Y with hFdef
  have hFE : F ≤ PointFieldOverBase K k Ω T Y := (dgQ_of hPp p K k Ω hp hU h T hT Y).1
  have htr2 : Algebra.trdeg K (T.fl Y) < Cardinal.aleph0 :=
    lt_of_le_of_lt (hT.o5b _) Cardinal.natCast_lt_aleph0
  obtain ⟨L1, hL1, hle1, -⟩ := hc0.2.2.1 (k0 K k Ω) (T.fl Y) hC.2 htr2
  have htrF : Algebra.trdeg K F < Cardinal.aleph0 :=
    lt_of_le_of_lt (PadicSections.G.TranscendenceDegreeSupBound.trdeg_mono (hFE.trans hle1)) hL1.2
  obtain ⟨L2, hL2, hle2, halg2⟩ := hc0.2.2.1 F F htrF htrF
  rw [sup_idem] at hle2 halg2
  obtain ⟨m, hm, hmp⟩ := m_cop hp
  obtain ⟨N, ψ, hψ, hψ0, hψi⟩ := hPs p K k Ω hp hU h T hT m hm hmp
  have hm2 : 2 ≤ m ^ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl <;> norm_num
  obtain ⟨j0, hj0⟩ := hψ0 Y
  intro a ha
  have haL : a ∈ L2 := by
    apply (hc0.2.1 L2 hL2).2
    intro σ hσL
    have hσF : ∀ c ∈ F, σ c = c := fun c hc => hσL c (hle2 hc)
    have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσF c (le_sup_left (b := adjoin K _) hc)
    have hd : σ • Y - Y ∈ T.Λ := by
      obtain ⟨hne, -⟩ := ratio_smul T hS σ hσk Y (m ^ 2) (ψ j0) (ψ j0) hm2 (hψ j0) (hψ j0) hj0
      apply hψi Y (σ • Y) (ψ j0 (σ • Y) / ψ j0 Y)
      intro j
      obtain ⟨-, hr⟩ := ratio_smul T hS σ hσk Y (m ^ 2) (ψ j) (ψ j0) hm2 (hψ j) (hψ j0) hj0
      have hmem : ψ j Y / ψ j0 Y ∈ F := by
        apply le_sup_right (a := k0 K k Ω)
        apply subset_adjoin
        exact ⟨m ^ 2, ψ j, ψ j0, hm2, hψ j, hψ j0, hj0, rfl⟩
      rw [hσF _ hmem] at hr
      field_simp at hr ⊢
      linear_combination hr
    exact hT.o5f Y σ hd a ha
  exact PadicSections.G.ThetaVarieties.isAlgebraic_of_intermediateField_subset F F (fun x hx => hx) (halg2 a haL)

end PadicSections.G.SectionRatioAlgebraic
