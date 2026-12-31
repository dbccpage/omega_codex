import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.SenTheory.SenOperatorFamily
noncomputable section
open Classical Polynomial IntermediateField
namespace PadicSections.G.SectionDatumSenTheory

theorem exists_aut_apply_eq_of_mem_aroots_minpoly (hG0 : G0) {l : ℕ} [Fact l.Prime] (K : IntermediateField ℚ_[l] ℂ_[l])
    (hK : Algebra.IsAlgebraic ℚ_[l] K) (x : ℂ_[l]) (hx : IsIntegral K x) (z : ℂ_[l])
    (hz : z ∈ (minpoly K x).aroots ℂ_[l]) :
    ∃ σ : Au l, Iso σ ∧ (∀ a ∈ K, σ a = a) ∧ σ x = z := by
  let φ : K⟮x⟯ →ₐ[K] ℂ_[l] := (algHomAdjoinIntegralEquiv K hx).symm ⟨z, hz⟩
  have hφx : φ (AdjoinSimple.gen K x) = z := algHomAdjoinIntegralEquiv_symm_apply_gen K hx _
  let L : IntermediateField ℚ_[l] ℂ_[l] := (K⟮x⟯).restrictScalars ℚ_[l]
  let φ' : L →ₐ[ℚ_[l]] ℂ_[l] := φ.restrictScalars ℚ_[l]
  haveI : Algebra.IsAlgebraic K K⟮x⟯ := isAlgebraic_adjoin_simple hx
  have halg : Algebra.IsAlgebraic ℚ_[l] L := Algebra.IsAlgebraic.trans ℚ_[l] K K⟮x⟯
  obtain ⟨σ, hσ, hσf⟩ := (hG0 l).2.1 L φ' halg
  refine ⟨σ, hσ, fun a ha => ?_, ?_⟩
  · have hmem : a ∈ L := (mem_restrictScalars _).mpr (by
      have := IntermediateField.algebraMap_mem (K⟮x⟯) (⟨a, ha⟩ : K)
      simpa using this)
    rw [show a = ((⟨a, hmem⟩ : L) : ℂ_[l]) from rfl, hσf]
    have e : (⟨a, hmem⟩ : L) = (algebraMap K K⟮x⟯ ⟨a, ha⟩ : K⟮x⟯) := rfl
    show φ _ = _
    rw [e, φ.commutes]
    rfl
  · have hmem : x ∈ L := (mem_restrictScalars _).mpr (mem_adjoin_simple_self K x)
    rw [show x = ((⟨x, hmem⟩ : L) : ℂ_[l]) from rfl, hσf]
    exact hφx

end PadicSections.G.SectionDatumSenTheory
