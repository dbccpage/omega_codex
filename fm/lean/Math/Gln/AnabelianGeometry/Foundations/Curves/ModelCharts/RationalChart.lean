import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Covers
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
section PXB
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem gk_of_field_le {k k' : FinitePadicSubfield l} (hk : k.1 ≤ k'.1) {σ : Au l} (h : IsIsometryFixingField k' σ) : IsIsometryFixingField k σ :=
  ⟨h.1, fun c hc => h.2 c (hk hc)⟩
theorem sr_of_field_le {M : GaussModel b F} {k k' : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hk : k.1 ≤ k'.1) (h : M.ActsWithinComponentClasses k τ) : M.ActsWithinComponentClasses k' τ :=
  fun σ hσ Q => h σ (gk_of_field_le hk hσ) Q
theorem bl_of_field_le {M : GaussModel b F} {k k' : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {a : κ} {n : Fin M.n → ℕ}
    {u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)} {N : ℕ} (hk : k.1 ≤ k'.1) (h : IsRationalDualBasisFamily M k τ a u u' N) : IsRationalDualBasisFamily M k' τ a u u' N := by
  intro i
  refine ⟨(h i).1, fun s => ?_⟩
  obtain ⟨x, h0, h1, h2, h3⟩ := (h i).2 s
  exact ⟨x, h0, h1, fun σ hσ => h2 σ (gk_of_field_le hk hσ), h3⟩
theorem sr_of_range_V_subset (h8 : M8) {M M' : GaussModel b F} {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hV : Set.range M.V ⊆ Set.range M'.V)
    (h : M.ActsWithinComponentClasses k τ) : M'.ActsWithinComponentClasses k τ :=
  fun σ hσ Q => (h8 l Ω κ F b M M' hV).2 (h σ hσ Q)
theorem exists_model_param_mem_closure_and_sr (hSR : SR) (h5 : M5) (h0 : M0) (h8 : M8) {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} {t₀ : F}
    (hA : Ac b.j k τ) (ht : Transcendental Ω t₀) :
    ∃ (M : GaussModel b F) (k₁ : FinitePadicSubfield l), M.t ∈ Subfield.closure (insert t₀ (algebraMap Ω F '' {c | b.j c ∈ k.1})) ∧
      k.1 ≤ k₁.1 ∧ M.ActsWithinComponentClasses k₁ τ := by
  obtain ⟨M₁, k₁, hk, hs⟩ := hSR l Ω κ F b k τ hA
  obtain ⟨t', ht'c, ht'T, ht'G⟩ := h5 l Ω κ F b k t₀ (Set.range M₁.V) hA.ff.2.1 ht (Set.finite_range _)
    (by rintro V ⟨i, rfl⟩; exact ⟨M₁.t, (M₁.ff.2.2.2 _).2 ⟨i, rfl⟩⟩)
  obtain ⟨M, hMt, -⟩ := (h0 l Ω F).2 κ b |>.2.2 t' hA.ff.2.1 ht'T
  refine ⟨M, k₁, hMt ▸ ht'c, hk, sr_of_range_V_subset h8 ?_ hs⟩
  rintro V ⟨i, rfl⟩
  have := ht'G (M₁.V i) ⟨i, rfl⟩
  rw [← hMt] at this
  exact (M.ff.2.2.2 _).1 this
end PXB
end PadicSections.G.LocalCurveModels
