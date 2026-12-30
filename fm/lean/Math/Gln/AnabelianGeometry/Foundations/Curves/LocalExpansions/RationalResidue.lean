import Gln.AnabelianGeometry.Foundations.Statements.UnitRootCharacters.TestData

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂
namespace DegreeOnePlaceResidue

theorem res_of_deg_one {ka K : Type} [Field ka] [Field K] [Algebra ka K] (V : B.HPlace ka K) (hV : V.deg = 1)
    (w : K) (hw : w ∈ V.1) : ∃ c : ka, V.1.valuation (w - algebraMap ka K c) < 1 := by
  let Q := V.ring ⧸ (V.max).comap V.ring.subtype
  let o : V.ring := ⟨1, V.1.one_mem⟩
  have ho : (Submodule.Quotient.mk o : Q) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    change ¬ V.1.valuation 1 < 1
    simp
  have h1 : Module.finrank ka Q = 1 := hV
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ ho).1 h1 (Submodule.Quotient.mk ⟨w, hw⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, eq_comm, Submodule.Quotient.eq, Submodule.mem_comap] at hc
  change V.1.valuation (w - c • (1 : K)) < 1 at hc
  rwa [Algebra.smul_def, mul_one] at hc

end DegreeOnePlaceResidue
end FunctionFieldLFunctionRoots₂
end G
end PadicSections
