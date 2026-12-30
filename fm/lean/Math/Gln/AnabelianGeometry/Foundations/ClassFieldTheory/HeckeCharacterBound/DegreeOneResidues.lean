import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.HeckeCharacterBound.EmptyModulus

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace DegreeOneResidueConstant

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

theorem cst_of_deg1 (V : B.HPlace ka K) (hV : V.deg = 1) (x : K) (hx : V.1.valuation x ≤ 1) :
    ∃ c : ka, V.1.valuation (x - algebraMap ka K c) < 1 := by
  set Q := V.ring ⧸ (V.max).comap V.ring.subtype
  have h1 : (1 : K) ∈ V.ring := V.1.one_mem
  have hxr : x ∈ V.ring := (V.1.valuation_le_one_iff x).1 hx
  have hnz : (Submodule.Quotient.mk ⟨1, h1⟩ : Q) ≠ 0 := by
    rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
    show ¬ V.1.valuation (1 : K) < 1
    simp
  have hr : Module.finrank ka Q = 1 := hV
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hnz).1 hr (Submodule.Quotient.mk ⟨x, hxr⟩)
  refine ⟨c, ?_⟩
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq, Submodule.mem_comap] at hc
  have e : ((c • (⟨1, h1⟩ : V.ring) - ⟨x, hxr⟩ : V.ring) : K) = -(x - algebraMap ka K c) := by
    simp [Algebra.smul_def]
  have hc' : V.1.valuation ((c • (⟨1, h1⟩ : V.ring) - ⟨x, hxr⟩ : V.ring) : K) < 1 := hc
  rwa [e, Valuation.map_neg] at hc'

end DegreeOneResidueConstant
end FunctionFieldLFunctionRoots
end G
end PadicSections
