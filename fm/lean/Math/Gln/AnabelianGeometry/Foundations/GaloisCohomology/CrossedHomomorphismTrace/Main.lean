import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphismTrace.TraceRelation
import Gln.AnabelianGeometry.Foundations.LFunctions.LefschetzRationality.OpenSubgroupStatements

noncomputable section

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open B CurveTraceFormula CrossedHomGroupAction CrossedHomQuotientAction CrossedHomTraceRelation

theorem equivariantTraceFormula_holds : EquivariantTraceFormula := by
  intro hR k L A _ _ _ _ _ l _ S O _ _ _ _ _ G _ act ρ Ψ hk hCI hFL hA hAlg hl hHyp hNe hker
    hcomp hconj hinv
  by_cases hex : ∃ (σ : G) (Q : ℕ), twFrob Q (act σ)
  · obtain ⟨σ0, Q0, hF0⟩ := hex
    obtain ⟨-, ⟨hfree, hfin⟩, -⟩ := hR k L A l S O (Fin 2 → O) Q0 (act σ0) ρ (Ψ σ0) hk hCI hFL hA
      hAlg hl hHyp hNe hF0 hker (hcomp σ0)
    obtain ⟨r, ta, hta1, hta2⟩ := exists_matrix_trace_eq_cohomologyQuotientEnd hAlg act ρ Ψ hcomp hconj hker
    refine ⟨r, ta, fun σ g0 h1 h2 =>
      hta1 σ (cohomologyQuotientEnd_eq_one_of_inner hAlg act ρ Ψ hcomp hconj hker σ g0 h1 h2), fun σ Q hF => ?_⟩
    obtain ⟨hfinx, -, -, hWg, hsum⟩ := hR k L A l S O (Fin 2 → O) Q (act σ) ρ (Ψ σ) hk hCI hFL hA
      hAlg hl hHyp hNe hF hker (hcomp σ)
    refine ⟨hfinx, hWg, fun Wp gx hWp => ?_⟩
    rw [hsum (crossedHomEnd hAlg act ρ Ψ hcomp hconj σ)
      (fun z g g' hg => crossedHomEnd_conj hAlg act ρ Ψ hcomp hconj σ z g g' hg) Wp gx hWp,
      trace_crossedHomEnd_eq_add hAlg act ρ Ψ hcomp hconj hker hinv σ, hta2 σ]
    ring
  · simp only [not_exists] at hex
    exact ⟨0, 1, fun _ _ _ _ => rfl, fun σ Q hF => absurd hF (hex σ Q)⟩

end FunctionFieldLFunctionRoots
end G
end PadicSections
