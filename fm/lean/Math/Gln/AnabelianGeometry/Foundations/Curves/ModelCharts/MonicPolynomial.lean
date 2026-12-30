import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ModelCharts.ChartStatement
noncomputable section
open Classical Filter
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory
open ArtinSchreierPicard (Val IsPrincipalDivisorOf Ac OnK PicardTorsionBasis)
def ExistsMonicChartPolynomial : Prop := ∀ (l : ℕ) [Fact l.Prime] (Ω κ F : Type) [Field Ω] [Field κ] [Field F] [Algebra Ω F] (b : ConstantFieldWithResidueMap l Ω κ) (k : FinitePadicSubfield l) (τ : Au l → ConstantPreservingAut₃ Ω F) (M : GaussModel b F) (T : Set M.SpecialFibrePlace),
  Ac b.j k τ → T.Finite → ∃ T₁ : Set M.SpecialFibrePlace, T₁.Finite ∧ ∀ T' : Set M.SpecialFibrePlace, T'.Finite → Disjoint T₁ T' →
    ∃ m : Polynomial b.O, m.Monic ∧ 0 < m.natDegree ∧ (∀ n, b.j (m.coeff n : Ω) ∈ k.1) ∧
      (∀ w ∈ T, M.red w.1 (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ ∈ w.2.1) ∧ ∀ w ∈ T', M.red w.1 (m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹ ∉ w.2.1
theorem existsChartAvoidingPoles_of (h3 : U3) (h6 : M6) (hM : ExistsMonicChartPolynomial) : ExistsChartAvoidingPoles := by
  intro l _ Ω κ F _ _ _ _ b k τ a ε M T hA hS hT
  obtain ⟨T₁, hT₁, hm⟩ := hM l Ω κ F b k τ M T hA hT
  obtain ⟨T', hT'f, hdis, hU⟩ := h3 l Ω κ F b M k τ a ε T₁ hA hS hT₁
  obtain ⟨m, hmon, hdeg, hco, hreg, hpole⟩ := hm T' hT'f hdis
  obtain ⟨h, hsame⟩ := h6 l Ω κ F b M m hmon hdeg
  obtain ⟨n, u, u', N, k₀, hbl⟩ := hU _ h hpole
  refine ⟨(m.eval₂ (ArtinSchreierPicard.up b.O) M.t)⁻¹, ?_, h, hreg, hsame, n, u, u', N, k₀, hbl⟩
  refine Subfield.inv_mem _ ?_
  rw [Polynomial.eval₂_eq_sum_range]
  refine Subfield.sum_mem _ fun i _ => Subfield.mul_mem _ ?_ (Subfield.pow_mem _ (Subfield.subset_closure (Set.mem_insert _ _)) _)
  exact Subfield.subset_closure (Set.mem_insert_of_mem _ ⟨_, hco i, rfl⟩)
theorem px_of_existsMonicChartPolynomial (hSR : SR) (h5 : M5) (h0 : M0) (h8 : M8) (h3 : U3) (h6 : M6) (hM : ExistsMonicChartPolynomial) (hR : ChartsReadGeneratorsInto) : GoodChartStatement :=
  px_of_existsChartAvoidingPoles hSR h5 h0 h8 (existsChartAvoidingPoles_of h3 h6 hM) hR
end PadicSections.G.LocalCurveModels
