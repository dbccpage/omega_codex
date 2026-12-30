import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FiniteConstants
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.ClosedConstants
import Gln.AnabelianGeometry.Foundations.Curves.ChebotarevTwist.FunctionField
import Gln.AnabelianGeometry.Foundations.Statements.ProLReconstruction.AbsoluteGaloisGroup

noncomputable section

namespace PadicSections
namespace G
namespace FiniteExtensionFunctionField

open IntermediateField

theorem funField (p : ℕ) (F K : Type) [Field F] [Finite F] [CharP F p] [Field K] [Algebra F K]
    (hK : B.IsFunField F K) (M : IntermediateField K (HE.Cl K)) (hMfd : FiniteDimensional K M) :
    ∃ (ka : Type) (_ : Field ka) (_ : Finite ka) (_ : CharP ka p) (_ : Algebra ka M),
      B.IsFunField ka M := by
  set c := algebraicClosure F M with hc
  have hcl := hK.2.2
  have hcf : Finite c := ConstantFieldFinite.const_finite (ka := F) (E := K) (E₁ := M) hcl
  have : CharP c p := charP_of_injective_algebraMap (algebraMap F c).injective p
  refine ⟨c, inferInstance, hcf, this, inferInstance, ?_⟩
  have hgen : Algebra.adjoin c (Set.range (AlgHom.id c M)) = ⊤ := by
    rw [AlgHom.coe_id, Set.range_id, Algebra.adjoin_univ]
  obtain ⟨t, ht, htA⟩ := hK.2.1
  refine ⟨ConstantExtensionClosed.fg (c := c) (k := c) hK (AlgHom.id c M) hgen,
    ⟨_, ConstantExtensionClosed.transc (c := c) (k := c) (E₁ := M) ht (AlgHom.id c M),
      ConstantExtensionFunctionField.alg (c := c) (k := c) htA (AlgHom.id c M) hgen⟩, ?_⟩
  intro x hx
  exact ⟨⟨x, mem_algebraicClosure_iff.2
    (isIntegral_trans (A := c) x hx.isIntegral).isAlgebraic⟩, rfl⟩

end FiniteExtensionFunctionField
end G
end PadicSections
