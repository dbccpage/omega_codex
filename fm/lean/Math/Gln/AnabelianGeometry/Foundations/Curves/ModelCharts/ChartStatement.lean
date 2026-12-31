import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.OnGenerators
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.RationalChart
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def ExistsChartAvoidingPoles : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) ε (M : GaussModel b F) (T : Set M.SpecialFibrePlace),
  Ac b.j k τ → IsSupersingularParameter l ε a → T.Finite → ∃ t ∈ Subfield.closure (insert M.t (algebraMap Ω F '' {c | b.j c ∈ k.1})), ∃ h, (∀ w ∈ T, M.red w.1 t ∈ w.2.1) ∧
    (∀ w, (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧ (GaussModel.Gd {M with t := t, ff := h} w ↔ M.Gd w)) ∧
    ∃ (n : Fin M.n → ℕ) (u u' : ∀ i, Fin (n i) → PtL a (M.Fb i)) (N : ℕ) (k₀ : FinitePadicSubfield l), ∀ k' : FinitePadicSubfield l, k₀.1 ≤ k'.1 → IsRationalDualBasisFamily {M with t := t, ff := h} k' τ a u u' N
def ChartsReadGeneratorsInto : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (a : κ) ε a' (M : GaussModel b F) (k₁ : FinitePadicSubfield l),
  Ac b.j k τ → IsSupersingularParameter l ε a → ArtinSchreierPicard.Cor a' → k.1 ≤ k₁.1 → M.ActsWithinComponentClasses k₁ τ →
  ∃ T : Set M.SpecialFibrePlace, T.Finite ∧ ∀ t h, (∀ w ∈ T, M.red w.1 t ∈ w.2.1) → (∀ w, (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧ (GaussModel.Gd {M with t := t, ff := h} w ↔ M.Gd w)) →
    ∃ k₀ : FinitePadicSubfield l, k₁.1 ≤ k₀.1 ∧ ∀ (k' : FinitePadicSubfield l) (ρ : ℝ) (f : ℕ) (R : Type) [NormedCommRing R] (P : HeightTwoPeriodRing k' ρ f R) (E : El P b a ε), k₀.1 ≤ k'.1 →
      ∃ (r : ℕ) (S : Sv P r) (X : ModelInDiscsAtInfinity {M with t := t, ff := h} τ S.C), ∀ i u J, IsInducedByPoint X E i u J → ∃ j' ∈ InducedHomLattice X E, ∃ N ≠ (0 : ℤ), ∀ y z z', X.PicardSequenceMapsTo y z → X.PicardSequenceMapsTo (a' ∘ y) z' → j' z = N • J z'
section PXC1
variable {l : ℕ} [Fact l.Prime] {Ω κ F : Type} [Field Ω] [Field κ] [Field F] [Algebra Ω F] {b : ConstantFieldWithResidueMap l Ω κ}
theorem sr_model_with_param {M : GaussModel b F} {t : F} {h : (IsFunField Ω F ∧ Transcendental Ω t ∧ Function.Injective M.V ∧ ∀ U, LiesOverGaussPoint₂ b t U ↔ ∃ i, M.V i = U)}
    (hs : ∀ w, (∀ Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w) ∧ (GaussModel.Gd {M with t := t, ff := h} w ↔ M.Gd w))
    {k : FinitePadicSubfield l} {τ : Au l → ConstantPreservingAut₃ Ω F} (hM : M.ActsWithinComponentClasses k τ) : GaussModel.ActsWithinComponentClasses {M with t := t, ff := h} k τ := by
  have h1 : ∀ w Q, GaussModel.PlaceReducesTo₂ {M with t := t, ff := h} Q w ↔ M.PlaceReducesTo₂ Q w := fun w => (hs w).1
  have h2 : ∀ w, GaussModel.Gd {M with t := t, ff := h} w ↔ M.Gd w := fun w => (hs w).2
  have e : GaussModel.SameComponentClasses {M with t := t, ff := h} = M.SameComponentClasses := by
    unfold GaussModel.SameComponentClasses
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, h1, h2]
  intro σ hσ Q
  rw [e]
  exact hM σ hσ Q
end PXC1
theorem pxg_of_existsChartAvoidingPoles (hSR : SR) (h5 : M5) (h0 : M0) (h8 : M8) (hC : ExistsChartAvoidingPoles) (hR : ChartsReadGeneratorsInto) : PXg := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε t₀ a' hA hS hT hCo
  obtain ⟨M, k₁, hMt, hk, hs⟩ := exists_model_param_mem_closure_and_sr hSR h5 h0 h8 hA hT
  obtain ⟨T, hTf, hR'⟩ := hR l Ω κ F b k τ a ε a' M k₁ hA hS hCo hk hs
  obtain ⟨t, htc, h, hav, hsame, n, u, u', N, k₂, hbl⟩ := hC l Ω κ F b k τ a ε M T hA hS hTf
  obtain ⟨k₃, hk13, hR''⟩ := hR' t h hav hsame
  have := k₂.2
  have := k₃.2
  refine ⟨{M with t := t, ff := h}, ⟨k₂.1 ⊔ k₃.1, inferInstance⟩, ?_, le_trans hk (le_trans hk13 le_sup_right), ?_⟩
  · refine Subfield.closure_le.mpr ?_ htc
    refine Set.insert_subset_iff.mpr ⟨hMt, fun x hx => Subfield.subset_closure (Set.mem_insert_of_mem _ hx)⟩
  · intro k' ρ f R _ P E hk'
    have e2 : k₂.1 ≤ k'.1 := le_trans le_sup_left hk'
    have e3 : k₃.1 ≤ k'.1 := le_trans le_sup_right hk'
    exact ⟨sr_of_field_le (le_trans hk13 e3) (sr_model_with_param hsame hs), ⟨n, u, u', N, hbl k' e2⟩, hR'' k' ρ f R P E e3⟩
theorem px_of_existsChartAvoidingPoles (hSR : SR) (h5 : M5) (h0 : M0) (h8 : M8) (hC : ExistsChartAvoidingPoles) (hR : ChartsReadGeneratorsInto) : GoodChartStatement :=
  px_of_pxg (pxg_of_existsChartAvoidingPoles hSR h5 h0 h8 hC hR)
end PadicSections.G.LocalCurveModels
