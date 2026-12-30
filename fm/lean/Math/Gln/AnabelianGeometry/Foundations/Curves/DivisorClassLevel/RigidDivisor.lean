import Gln.AnabelianGeometry.Foundations.Curves.UltraproductPicard.DivisorLemmas
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.PoleDivisibility
import Gln.AnabelianGeometry.Foundations.Curves.PoleNumbers.PoleOrderDivisors
import Gln.AnabelianGeometry.Foundations.Curves.DivisorDescent.AutomorphismAction

noncomputable section
open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots₂

theorem effective_divisor_eq_of_finrank_eq_one {k L : Type} [Field k] [IsAlgClosed k] [Field L] [Algebra k L] (hL : B.IsFunField k L)
    {P D : B.HDiv k L} (hP : ∀ V, 0 ≤ P V) (hD : ∀ V, 0 ≤ D V) (h1 : Module.finrank k (B.LSp D) = 1)
    (hPD : P - D ∈ B.Prin k L) : P = D := by
  obtain ⟨h, hh, hdiv⟩ := hPD
  have hinL : B.InL D h := by
    have := (DivisorDegreeElementary.inRiemannRoch_of_isDivOf hdiv).1
    exact inL_mono₂ (fun W => by simp; linarith [hP W]) this
  have h10 : B.InL (0 : B.HDiv k L) (1 : L) := by intro V t ht; simp
  have h1m : (1 : L) ∈ B.LSp D := Submodule.subset_span (inL_mono₂ (fun W => by simpa using hD W) h10)
  have hhm : h ∈ B.LSp D := Submodule.subset_span hinL
  have hv : (⟨1, h1m⟩ : B.LSp D) ≠ 0 := by
    intro e; have := congrArg Subtype.val e; simp at this
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ hv).1 h1 ⟨h, hhm⟩
  have hc' : c • (1 : L) = h := congrArg Subtype.val hc
  have hc0 : c ≠ 0 := by rintro rfl; apply hh; rw [← hc']; simp
  have hconst : B.IsDivOf k L h 0 := by
    intro V t ht
    rw [← hc', Algebra.smul_def, mul_one, PoleOrderDivisor.val_const V hc0]; simp
  have := DivisorAutomorphismAction.isDivOf_unique hL hdiv hconst
  exact sub_eq_zero.1 this

end FunctionFieldLFunctionRoots₂
end G
end PadicSections
