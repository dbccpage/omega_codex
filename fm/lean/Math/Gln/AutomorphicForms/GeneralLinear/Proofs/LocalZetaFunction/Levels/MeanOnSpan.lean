import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.LocalFunctionalEquation.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.PoleOrders.Sesquilinearity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelMeanOnSpan
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.Proofs₂.LocalFunctionalEquationCore GeneralLinearForms.Proofs₂.LocalZetaSesquilinearForm

variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem translateSpan_le_of_mem (S : Finset (Pl k)) (φ ψ : G k n → ℂ) (h : ψ ∈ spn S φ) : spn S ψ ≤ spn S φ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨y, hy, rfl⟩
  exact translate_mem_translateSpan S φ ψ y hy h

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → ClassClosedUnderSpan → TranslatesPreserveClass := by
  intro _ hcmp hclsp k _ _ _ v f φ ψ M hCl hLev hSmp hψ hψ0
  have hClψ := hclsp k f φ ψ {v} hCl hψ.1 hψ0
  have h1 : spn {v} ψ ≤ spn {v} φ := translateSpan_le_of_mem {v} φ ψ hψ.1
  have h2 : spn {v} φ ≤ spn {v} ψ := translateSpan_le_of_mem {v} ψ φ (hSmp.2 ψ hψ hψ0)
  have hE : LevelPartOfTranslateSpan v M ψ = LevelPartOfTranslateSpan v M φ := by
    ext x; exact ⟨fun hx => ⟨h1 hx.1, hx.2⟩, fun hx => ⟨h2 hx.1, hx.2⟩⟩
  have hLu : ∀ u, Lev {u} M φ := fun u y g hy => hLev y g ⟨hy.1, fun w hw => absurd (Set.mem_univ w) hw, hy.2.2⟩
  refine ⟨hClψ, ?_, ⟨hψ.2, fun ψ' hψ' h0 => ?_⟩, hE⟩
  · obtain ⟨hcf, -, -⟩ := id hClψ
    refine (hcmp k f.n).lev Set.univ M ψ hcf.cont fun u _ => ?_
    by_cases hu : u = v
    · subst hu; exact hψ.2
    · exact level_of_mem_span_translates_of_ne hcmp v u hu M φ ψ (hLu u) hψ.1
  · rw [hE] at hψ'
    exact translateSpan_le_of_mem {v} ψ' φ (hSmp.2 ψ' hψ' h0) hψ.1

end GeneralLinearForms.Proofs₂.LevelMeanOnSpan
