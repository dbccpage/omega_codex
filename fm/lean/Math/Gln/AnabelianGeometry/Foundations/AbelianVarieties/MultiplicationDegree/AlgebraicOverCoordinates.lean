import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.MultiplicationDegree.AlgebraicOverRatioField

noncomputable section

open Classical

namespace PadicSections.G.PointFieldAlgebraic

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.SectionQuotientFieldDegree PadicSections.G.DegreeQuotientField PadicSections.G.SectionRatioAlgebraic IntermediateField

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem isAlgebraic_of_mem_fl_of_ratios_mem {p : ℕ} (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {h : ℕ} (T : ThetaVarietyData K Ω)
    (hT : T.IsThetaVariety p k h) (Y : T.M) {N L0 : ℕ} (hL0 : 2 ≤ L0) (ψ : Fin N → T.M → Ω)
    (hψ : ∀ j, ψ j ∈ T.Sec (k0 K k Ω) L0 0)
    (hψi : ∀ X Y (a : Ω), (∀ j, ψ j Y = a * ψ j X) → Y - X ∈ T.Λ) (j0 : Fin N)
    (hj0 : ψ j0 Y ≠ 0) (F : IntermediateField K Ω) (hkF : k0 K k Ω ≤ F)
    (hψF : ∀ j, ψ j Y / ψ j0 Y ∈ F) (htrF : Algebra.trdeg K F < Cardinal.aleph0) :
    ∀ a ∈ T.fl Y, IsAlgebraic F a := by
  have hc0 := Products₂.c0 p K k Ω hp hU
  have hC : IsAlgClosedFiniteTrdeg (k0 K k Ω) := hc0.1
  have hF0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hS : ∀ (N : ℕ) (F : Finset T.M), 2 ≤ N →
      ∃ B : Fin N → T.M, (∀ i, T.IsFixedOverSubfield (k0 K k Ω) (B i)) ∧ ∑ i, B i = 0 ∧ ∀ X ∈ F, T.ThetaTranslateProduct B X ≠ 0 :=
    fun N F hN => (Products₂.s0a p K k Ω hp hU h T hT (k0 K k Ω) hC).2.2.2 N 0 F hN hF0
  obtain ⟨L2, hL2, hle2, halg2⟩ := hc0.2.2.1 F F htrF htrF
  rw [sup_idem] at hle2 halg2
  intro a ha
  have haL : a ∈ L2 := by
    apply (hc0.2.1 L2 hL2).2
    intro σ hσL
    have hσF : ∀ c ∈ F, σ c = c := fun c hc => hσL c (hle2 hc)
    have hσk : ∀ c ∈ k0 K k Ω, σ c = c := fun c hc => hσF c (hkF hc)
    have hd : σ • Y - Y ∈ T.Λ := by
      obtain ⟨hne, -⟩ := ratio_smul T hS σ hσk Y L0 (ψ j0) (ψ j0) hL0 (hψ j0) (hψ j0) hj0
      apply hψi Y (σ • Y) (ψ j0 (σ • Y) / ψ j0 Y)
      intro j
      obtain ⟨-, hr⟩ := ratio_smul T hS σ hσk Y L0 (ψ j) (ψ j0) hL0 (hψ j) (hψ j0) hj0
      rw [hσF _ (hψF j)] at hr
      field_simp at hr ⊢
      linear_combination hr
    exact hT.o5f Y σ hd a ha
  exact PadicSections.G.ThetaVarieties.isAlgebraic_of_intermediateField_subset F F (fun x hx => hx) (halg2 a haL)

end PadicSections.G.PointFieldAlgebraic
