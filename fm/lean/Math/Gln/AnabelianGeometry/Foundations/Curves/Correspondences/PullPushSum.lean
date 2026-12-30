import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurveModels.Part08
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.DivisorClasses
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pullback
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.Pushforward
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullbackPushforward.PushforwardPrincipal
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.PullbackExistence
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
open PadicSections.B
theorem isCorrespondence_sum_push_comp_pull {Ω F F' : Type} [Field Ω] [IsAlgClosed Ω] [Field F] [Field F'] [Algebra Ω F] [Algebra Ω F']
    (hF : IsFunField Ω F) (hF' : IsFunField Ω F') (n : ℕ) (L : Fin n → Type) [∀ i, Field (L i)] [∀ i, Algebra Ω (L i)]
    (hL : ∀ i, IsFunField Ω (L i)) (p : ∀ i, F →ₐ[Ω] L i) (q : ∀ i, F' →ₐ[Ω] L i) (c : Fin n → ℤ) :
    IsCorrespondence₂ (∑ i, c i • (PadicSections.G.Mv.ph (q i)).comp (PadicSections.G.Mv.pu (p i))) := by
  refine ⟨n, L, inferInstance, inferInstance, hL, p, q, c, fun D D' D'' h => ?_⟩
  rw [AddMonoidHom.finsetSum_apply]
  simp only [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply]
  rw [QuotientAddGroup.mk_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PadicSections.G.Mv.pullbackClass_mk ‹IsAlgClosed Ω› hF (hL i) ZarhinThetaJacobians.exists_divisor_pullback
      PadicSections.G.Mv.divisorPullbackUnique_holds PadicSections.G.Mv.divisorPullbackAdditive_holds PadicSections.G.Mv.divisorPullbackOfPrincipal_holds (p i) D (D' i) (h i).1,
    PadicSections.G.Mv.pushforwardClass_mk ‹IsAlgClosed Ω› hF' (hL i) PadicSections.G.Mv.divisorPushforwardAdditive_holds
      PadicSections.G.Mv.divisorPushforwardPrincipal_holds (q i) (D' i) (D'' i) (h i).2]
  rw [QuotientAddGroup.mk_zsmul]
end PadicSections.G.LocalCurveModels
