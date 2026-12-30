import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.ConjugatePlaces
import Gln.AnabelianGeometry.Foundations.Curves.Correspondences.OrbitSum
noncomputable section
open Classical
namespace PadicSections.G.LocalCurveModels
namespace PushforwardOfPoint
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)
variable {Ω F F' K L : Type} [Field Ω] [Field F] [Field F'] [Field K] [Field L] [Algebra Ω F] [Algebra F K] [Algebra Ω K]
  [IsScalarTower Ω F K] [Algebra Ω F'] [Algebra K L] [Algebra F' L]
theorem push_pt [Algebra.IsAlgebraic F K] [IsAlgClosed K] (hL : IsFunField K L)
    (hX3 : ∀ (s : F' ≃+* F') (g : K ≃+* K), (∀ c, ∃ c', s (algebraMap Ω F' c) = algebraMap Ω F' c' ∧ g (algebraMap Ω K c) = algebraMap Ω K c') →
      (∀ c', ∃ c, g (algebraMap Ω K c) = algebraMap Ω K c') →
      ∃ s' : ConstantPreservingAut₃ K L, ArtinSchreierPicard.OnK s' g ∧ ∀ z, s'.σ (algebraMap F' L z) = algebraMap F' L (s z))
    (σ : K →ₐ[F] K) (R : HPlace K L) (τ : F' →ₐ[Ω] K) (hR : ∀ z, Val R (algebraMap F' L z) (τ z)) :
    ∃ R' : HPlace K L, (∀ z, Val R' (algebraMap F' L z) (((σ.restrictScalars Ω).comp τ) z)) ∧
      ∀ {m : ℕ} (a : Fin m → F) (g : Fin m → F') (D : HDiv K L),
        IsDivOf K L (∑ q, algebraMap F K (a q) • algebraMap F' L (g q)) D → D R' = D R := by
  obtain ⟨s', hs, hz⟩ := AutomorphismExtensionDivisor.ext_aut hX3 σ
  exact ⟨HPlace.push s' R, fun z => AutomorphismExtensionDivisor.val_push s' σ hs hz R (hR z),
    fun a g D hD => AutomorphismExtensionDivisor.div_fix hL s' hD (AutomorphismExtensionDivisor.fix_f s' σ hs hz a g) R⟩
end PushforwardOfPoint
end PadicSections.G.LocalCurveModels
