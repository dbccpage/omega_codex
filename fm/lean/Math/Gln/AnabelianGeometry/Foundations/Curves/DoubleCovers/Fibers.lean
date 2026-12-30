import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DoubleCovers.GaloisInvolution
import Gln.AnabelianGeometry.Foundations.Curves.DivisorPullback.Degree02
import Gln.AnabelianGeometry.Foundations.Valuations.ExtensionsOfValuationRings.ConjugacyAndApproximation
import Gln.AnabelianGeometry.Foundations.Families.ArtinSchreier.GenericCurveStatement

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticCoverFibre

open PadicSections.B

variable {k C Y : Type} [Field k] [Field C] [Field Y] [Algebra k C] [Algebra k Y]
  [Algebra C Y] [IsScalarTower k C Y]

abbrev doubleCoverInclusion : C →ₐ[k] Y := IsScalarTower.toAlgHom k C Y

def tK (τ : Y ≃ₐ[C] Y) : ConstantPreservingAut₃ k Y := ConstAutOfAlgEquiv (τ.restrictScalars k)

variable [IsAlgClosed k] (hC : IsFunField k C) (hY : IsFunField k Y)

theorem res_push (τ : Y ≃ₐ[C] Y) (W : HPlace k Y) :
    VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion (HPlace.push (tK τ) W) = VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W := by
  apply Subtype.ext
  ext x
  change τ.symm (algebraMap C Y x) ∈ W.1 ↔ algebraMap C Y x ∈ W.1
  rw [AlgEquiv.commutes]

theorem res_over (W : HPlace k Y) :
    W.1.comap (algebraMap C Y) = (VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W).1 := rfl

theorem fib (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) (W W' : HPlace k Y)
    (h : VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W' = VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W) :
    W' = W ∨ W' = HPlace.push (tK τ) W := by
  have := QuadraticCoverGalois.fd h2
  have := QuadraticCoverGalois.galois h2 τ hτ
  obtain ⟨σ, hσ⟩ := PlaceCenterApproximation.trans (VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W).1 W.1 W'.1 (res_over hC hY W)
    ((res_over hC hY W').trans (congrArg Subtype.val h))
  rcases QuadraticCoverGalois.eq_or h2 τ hτ σ with rfl | rfl
  · left; apply Subtype.ext; rw [hσ]; ext x; rfl
  · right; apply Subtype.ext; rw [hσ]; rfl

omit [IsAlgClosed k] in
theorem idx_two (h2 : Module.finrank C Y = 2) : VDegTow.idx (doubleCoverInclusion : C →ₐ[k] Y) = 2 := by
  unfold VDegTow.idx
  have e : (doubleCoverInclusion : C →ₐ[k] Y).toRingHom.toAlgebra = ‹Algebra C Y› :=
    Algebra.algebra_ext _ _ (fun _ => rfl)
  rw [e]
  exact h2

end QuadraticCoverFibre
end G
end PadicSections

namespace PadicSections
namespace G
namespace QuadraticCoverFibre

open PadicSections.B

variable {k C Y : Type} [Field k] [Field C] [Field Y] [Algebra k C] [Algebra k Y]
  [Algebra C Y] [IsScalarTower k C Y] [IsAlgClosed k] (hC : IsFunField k C) (hY : IsFunField k Y)

theorem pull_apply (D : HDiv k C) (W : HPlace k Y) :
    PullbackExistsPrincipal.pull hC hY doubleCoverInclusion D W = PullbackExistsPrincipal.eP hC hY doubleCoverInclusion W * D (VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W) := by
  simp [PullbackExistsPrincipal.pull, Finsupp.onFinset_apply]

theorem deg_two_pts (hY : IsFunField k Y) (W W' : HPlace k Y) (a b : ℤ) :
    HDiv.deg (a • Finsupp.single W (1 : ℤ) + b • Finsupp.single W' 1 : HDiv k Y) = a + b := by
  rw [VDegPull.deg_add, VDegPull.deg_zsmul, VDegPull.deg_zsmul, VDegPull.deg_single,
    VDegPull.deg_single, PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hY W, PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hY W']
  push_cast; ring

theorem pull_pt (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) (W : HPlace k Y) :
    PullbackExistsPrincipal.pull hC hY doubleCoverInclusion (Finsupp.single (VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W) 1) =
      Finsupp.single W 1 + Finsupp.single (HPlace.push (tK τ) W) 1 := by
  classical
  set P := VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W with hP
  set E := PullbackExistsPrincipal.pull hC hY doubleCoverInclusion (Finsupp.single P 1) with hE
  have hdeg : HDiv.deg E = 2 := by
    rw [hE, VDegMain.single_deg hC hY doubleCoverInclusion P, idx_two h2]; rfl
  have hval : ∀ W', E W' = if VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W' = P then PullbackExistsPrincipal.eP hC hY doubleCoverInclusion W' else 0 := by
    intro W'
    rw [hE, pull_apply]
    by_cases h : VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W' = P
    · rw [h, Finsupp.single_eq_same, if_pos rfl, mul_one]
    · rw [Finsupp.single_apply, if_neg (Ne.symm h), if_neg h, mul_zero]
  have hpos := VDegPull.pullback_eP_pos hC hY doubleCoverInclusion
  have hr := res_push hC hY τ W
  by_cases hw : HPlace.push (tK τ) W = W
  · have hEq : E = PullbackExistsPrincipal.eP hC hY doubleCoverInclusion W • Finsupp.single W 1 + (0 : ℤ) • Finsupp.single W 1 := by
      ext W'
      rw [hval]
      split_ifs with h1
      · rcases fib hC hY h2 τ hτ W W' h1 with rfl | rfl
        · simp
        · rw [hw]; simp
      · have : W' ≠ W := fun e => h1 (e ▸ rfl)
        simp [Finsupp.single_apply, Ne.symm this]
    have he : PullbackExistsPrincipal.eP hC hY doubleCoverInclusion W = 2 := by
      have := hdeg; rw [hEq, deg_two_pts hY] at this; omega
    rw [hEq, he, hw]
    ext W'; simp [Finsupp.single_apply]; split_ifs <;> simp
  · have hEq : E = PullbackExistsPrincipal.eP hC hY doubleCoverInclusion W • Finsupp.single W 1 +
        PullbackExistsPrincipal.eP hC hY doubleCoverInclusion (HPlace.push (tK τ) W) • Finsupp.single (HPlace.push (tK τ) W) 1 := by
      ext W'
      rw [hval]
      split_ifs with h1
      · rcases fib hC hY h2 τ hτ W W' h1 with rfl | rfl
        · simp [Finsupp.single_apply, Ne.symm hw]
        · simp [Finsupp.single_apply, hw]
      · have h3 : W' ≠ W := fun e => h1 (e ▸ rfl)
        have h4 : W' ≠ HPlace.push (tK τ) W := fun e => h1 (e ▸ hr)
        simp [Finsupp.single_apply, Ne.symm h3, Ne.symm h4]
    have h5 := hpos W
    have h6 := hpos (HPlace.push (tK τ) W)
    have hs := hdeg
    rw [hEq, deg_two_pts hY] at hs
    have e1 : PullbackExistsPrincipal.eP hC hY doubleCoverInclusion W = 1 := by omega
    have e2 : PullbackExistsPrincipal.eP hC hY doubleCoverInclusion (HPlace.push (tK τ) W) = 1 := by omega
    rw [hEq, e1, e2, one_smul, one_smul]

end QuadraticCoverFibre
end G
end PadicSections
