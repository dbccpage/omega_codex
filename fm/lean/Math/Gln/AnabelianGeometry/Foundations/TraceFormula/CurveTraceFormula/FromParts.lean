import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.PartStatements
import Gln.AnabelianGeometry.Foundations.TraceFormula.CurveTraceFormula.AdicSeparated

noncomputable section

namespace PadicSections
namespace G
namespace TraceFormulaAssembly

open B PadicSections.G.CurveTraceFormula

theorem curveTraceFormula_of_parts : PadicSections.G.TraceFormulaParts.FirstPartProposition → PadicSections.G.TraceFormulaParts.SecondPartProposition → PadicSections.G.TraceFormulaParts.ThirdPartProposition →
    PadicSections.G.FiniteLevelTraceAlgebra.Stmt → PadicSections.G.CurveTraceFormula.Stmt := by
  intro hA hB hC hAlg k L A _ _ _ _ _ l _ S O _ _ _ _ _ R _ _ _ _ Q ph ρ Φ h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  have H : PadicSections.G.TraceFormulaParts.Hyps k L A l S O R Q ph ρ Φ :=
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩
  obtain ⟨hfin, W0, gx0, hW0⟩ := hA k L A l S O R Q ph ρ Φ H
  obtain ⟨⟨hfree, hfinZ⟩, T0, hT0⟩ := hB k L A l S O R Q ph ρ Φ H
  refine ⟨hfin, ⟨hfree, hfinZ⟩, ⟨T0, hT0⟩, ⟨W0, gx0, hW0⟩, ?_⟩
  intro T hT W gx hW
  rw [← sub_eq_zero]
  apply PadicSections.G.AdicSeparatedness.eq_zero_of_mem_span_pow l O
  intro c hc
  obtain ⟨Aa, _, _, _, _, G, _, P, N, M, _, _, _, _, _, _, _, _, _, _, _, _, Γ, _, hΓ,
    ρP, ρN, ρM, σ, n, S', hP, hT2, hT4, hS', htrM, htrC, hsum⟩ :=
    hC k L A l S O R Q ph ρ Φ H hfree hfinZ T hT W gx hW c hc
  have key := hAlg Aa (O ⧸ Ideal.span {(l : O) ^ c}) G P N M Γ hΓ ρP ρN ρM σ Q n hP hT2 hT4 S' hS'
  rw [htrM, htrC, hsum] at key
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← key, map_mul, map_sub, map_natCast, sub_self]

end TraceFormulaAssembly
end G
end PadicSections
