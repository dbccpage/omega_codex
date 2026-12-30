import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Existence02

noncomputable section

namespace PadicSections
namespace G

open B

theorem exists_isDivOf_pullback_dvd {k F K₁ : Type} [Field k] [Field F] [Field K₁] [Algebra k F] [Algebra k K₁]
    [IsAlgClosed k] (hF : IsFunField k F) (hK : IsFunField k K₁) (z : F →ₐ[k] K₁) {f : F}
    {D : HDiv k F} (hD : IsDivOf k F f D) {l : ℤ} (hl : ∀ V, l ∣ D V) :
    ∃ D' : HDiv k K₁, IsDivOf k K₁ (z f) D' ∧ ∀ P, l ∣ D' P := by
  refine ⟨PullbackExistsPrincipal.pull hF hK z D, PullbackExistsPrincipal.isDivOf_pullback_principal hF hK z f D _ hD (PullbackExistsPrincipal.pull_spec hF hK z D), ?_⟩
  intro P
  simp only [PullbackExistsPrincipal.pull, Finsupp.onFinset_apply]
  exact dvd_mul_of_dvd_right (hl _) _

end G
end PadicSections
