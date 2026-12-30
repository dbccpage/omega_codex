import Gln.AnabelianGeometry.Foundations.AutomorphicForms.WhittakerZetaSums.IdeleDivisors
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldStatements.Statement
import Gln.AnabelianGeometry.Foundations.Curves.FunctionFieldStatements.DivisorInverseFiniteness


noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace IdeleDivisorFiniteness

variable {ka K : Type} [Field ka] [Field K] [Algebra ka K]

end IdeleDivisorFiniteness
end FunctionFieldLFunctionRoots
end G
end PadicSections
namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots
namespace IdeleDivisorFiniteness
theorem ideleDivisor₂_holds : IdeleDivisorProperties := by
  intro l _ ka K _ _ _ d hok
  obtain ⟨-, -, -, -, -, -, -, -, hpi, hx0, -, -, -, hB⟩ := hok
  obtain ⟨hu, -, -, -, hdivex, hdeg0, -, -, hidv⟩ := hB
  have hadd : ∀ x y : Ide ka K, (ideleDivisor₂ (x * y)).deg = (ideleDivisor₂ x).deg + (ideleDivisor₂ y).deg := by
    intro x y
    obtain ⟨Dx, hx⟩ := hidv x
    obtain ⟨Dy, hy⟩ := hidv y
    rw [ideleDivisor₂_eq hu (ideleDivisor₂_isMul hx hy), ideleDivisor₂_eq hu hx, ideleDivisor₂_eq hu hy, PadicSections.K.RiemannRochDimensionChain.deg_add]
  refine ⟨fun x D h => ⟨ideleDivisor₂_eq hu h, ideleDivisor₂_eq hu (ideleDivisor₂_isInv h)⟩, hadd, ?_, ?_⟩
  · rw [basePointIdele, ideleDivisor₂_eq hu (ideleDivisor₂_isPiE hpi _), PadicSections.K.RiemannRochDimensionChain.deg_single _ hx0]
  · intro M h hh
    induction hh using Subgroup.closure_induction with
    | mem x hx =>
      rcases hx with ⟨a, ha⟩ | ⟨hunit, -⟩
      · obtain ⟨Da, hDa⟩ := hdivex (a : K) a.ne_zero
        have hI : IsIdDiv x Da := by
          intro V t ht; rw [ha V]; exact hDa V t ht
        rw [ideleDivisor₂_eq hu hI]; exact hdeg0 _ _ a.ne_zero hDa
      · have hI : IsIdDiv x 0 := by
          intro V t ht; rw [hunit V]; simp
        rw [ideleDivisor₂_eq hu hI]; exact ideleDivisor₂_deg0
    | one =>
      have hI : IsIdDiv (1 : Ide ka K) 0 := by
        intro V t ht; simp
      rw [ideleDivisor₂_eq hu hI]; exact ideleDivisor₂_deg0
    | mul x y _ _ ihx ihy => rw [hadd, ihx, ihy, add_zero]
    | inv x _ ih =>
      obtain ⟨D, hD⟩ := hidv x
      rw [ideleDivisor₂_eq hu hD] at ih
      rw [ideleDivisor₂_eq hu (ideleDivisor₂_isInv hD)]
      have := PadicSections.K.RiemannRochDimensionChain.deg_add D (-D)
      rw [add_neg_cancel, ideleDivisor₂_deg0, ih] at this
      linarith

end IdeleDivisorFiniteness
end FunctionFieldLFunctionRoots
end G
end PadicSections
