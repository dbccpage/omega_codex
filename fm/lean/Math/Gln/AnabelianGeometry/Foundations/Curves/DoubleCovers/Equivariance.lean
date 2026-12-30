import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DoubleCovers.DivisorPullPush

noncomputable section

namespace PadicSections
namespace G
namespace QuadraticCoverEquivariance

open PadicSections.B QuadraticCoverFibre QuadraticCoverDivisor

variable {k C Y : Type} [Field k] [Field C] [Field Y] [Algebra k C] [Algebra k Y]
  [Algebra C Y] [IsScalarTower k C Y]

theorem symm_algebraMap_comm_of_equivariant (sC : ConstantPreservingAut₃ k C) (sY : ConstantPreservingAut₃ k Y)
    (hs : ∀ c : C, sY.σ (algebraMap C Y c) = algebraMap C Y (sC.σ c)) (c : C) :
    sY.σ.symm (algebraMap C Y c) = algebraMap C Y (sC.σ.symm c) := by
  rw [RingEquiv.symm_apply_eq, hs, RingEquiv.apply_symm_apply]

def conj (sC : ConstantPreservingAut₃ k C) (sY : ConstantPreservingAut₃ k Y)
    (hs : ∀ c : C, sY.σ (algebraMap C Y c) = algebraMap C Y (sC.σ c)) (τ : Y ≃ₐ[C] Y) :
    Y ≃ₐ[C] Y :=
  AlgEquiv.ofRingEquiv (f := sY.σ.symm.trans (τ.toRingEquiv.trans sY.σ)) (fun c => by
    change sY.σ (τ (sY.σ.symm (algebraMap C Y c))) = algebraMap C Y c
    rw [symm_algebraMap_comm_of_equivariant sC sY hs, AlgEquiv.commutes, hs, RingEquiv.apply_symm_apply])

theorem comm (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) (sC : ConstantPreservingAut₃ k C)
    (sY : ConstantPreservingAut₃ k Y) (hs : ∀ c : C, sY.σ (algebraMap C Y c) = algebraMap C Y (sC.σ c)) (y : Y) :
    sY.σ (τ y) = τ (sY.σ y) := by
  have hc : ∀ x, conj sC sY hs τ x = sY.σ (τ (sY.σ.symm x)) := fun _ => rfl
  rcases QuadraticCoverGalois.eq_or h2 τ hτ (conj sC sY hs τ) with h | h
  · exfalso; apply hτ
    ext x
    have := hc (sY.σ x)
    rw [h, RingEquiv.symm_apply_apply] at this
    exact sY.σ.injective (by simpa using this.symm)
  · have := hc (sY.σ y)
    rw [h, RingEquiv.symm_apply_apply] at this
    exact this.symm

variable [IsAlgClosed k] (hC : IsFunField k C) (hY : IsFunField k Y)

theorem res_s (sC : ConstantPreservingAut₃ k C) (sY : ConstantPreservingAut₃ k Y)
    (hs : ∀ c : C, sY.σ (algebraMap C Y c) = algebraMap C Y (sC.σ c)) (W : HPlace k Y) :
    VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion (HPlace.push sY W) = HPlace.push sC (VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W) := by
  apply Subtype.ext
  ext x
  change sY.σ.symm (algebraMap C Y x) ∈ W.1 ↔ algebraMap C Y (sC.σ.symm x) ∈ W.1
  rw [symm_algebraMap_comm_of_equivariant sC sY hs]

theorem push_comm (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) (sC : ConstantPreservingAut₃ k C)
    (sY : ConstantPreservingAut₃ k Y) (hs : ∀ c : C, sY.σ (algebraMap C Y c) = algebraMap C Y (sC.σ c))
    (W : HPlace k Y) :
    HPlace.push sY (HPlace.push (tK τ) W) = HPlace.push (tK τ) (HPlace.push sY W) := by
  apply Subtype.ext
  ext x
  change τ.symm (sY.σ.symm x) ∈ W.1 ↔ sY.σ.symm (τ.symm x) ∈ W.1
  have e : τ.symm (sY.σ.symm x) = sY.σ.symm (τ.symm x) := by
    apply sY.σ.injective
    apply τ.injective
    rw [← comm h2 τ hτ sC sY hs, AlgEquiv.apply_symm_apply, RingEquiv.apply_symm_apply,
      RingEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  rw [e]

theorem pull_equiv (h2 : Module.finrank C Y = 2) (τ : Y ≃ₐ[C] Y) (hτ : τ ≠ 1) (sC : ConstantPreservingAut₃ k C)
    (sY : ConstantPreservingAut₃ k Y) (hs : ∀ c : C, sY.σ (algebraMap C Y c) = algebraMap C Y (sC.σ c))
    (D : HDiv k C) :
    divisorPullbackHom hC hY (HDiv.push sC D) = HDiv.push sY (divisorPullbackHom hC hY D) := by
  have e : (divisorPullbackHom hC hY).comp (HDiv.push sC) = (HDiv.push sY).comp (divisorPullbackHom hC hY) := by
    apply Finsupp.addHom_ext
    intro V b
    obtain ⟨W, rfl⟩ := VBelowMap.zP_surjective hC hY doubleCoverInclusion V
    simp only [AddMonoidHom.comp_apply]
    change PullbackExistsPrincipal.pull hC hY doubleCoverInclusion (Finsupp.mapDomain _ (Finsupp.single _ b)) =
      Finsupp.mapDomain _ (PullbackExistsPrincipal.pull hC hY doubleCoverInclusion (Finsupp.single _ b))
    rw [Finsupp.mapDomain_single, VDegPull.pull_single,
      VDegPull.pull_single hC hY doubleCoverInclusion (VBelowMap.placeBelowAlongEmbedding hC hY doubleCoverInclusion W) b, ← res_s hC hY sC sY hs, pull_pt hC hY h2 τ hτ, pull_pt hC hY h2 τ hτ,
      Finsupp.mapDomain_smul, Finsupp.mapDomain_add, Finsupp.mapDomain_single,
      Finsupp.mapDomain_single, push_comm h2 τ hτ sC sY hs]
  exact DFunLike.congr_fun e D

theorem deg_push (D : HDiv k Y) : HDiv.deg (divisorPushforwardHom hC hY D) = HDiv.deg D := by
  induction D using Finsupp.induction with
  | zero => simp [HDiv.deg, divisorPushforwardHom]
  | single_add W b D _ _ ih =>
    rw [map_add, VDegPull.deg_add, VDegPull.deg_add, ih]
    congr 1
    change HDiv.deg (Finsupp.mapDomain _ (Finsupp.single W b)) = _
    rw [Finsupp.mapDomain_single, VDegPull.deg_single, VDegPull.deg_single,
      PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hC, PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hY]

theorem deg_pull (h2 : Module.finrank C Y = 2) (D : HDiv k C) :
    HDiv.deg (divisorPullbackHom hC hY D) = 2 * HDiv.deg D := by
  have := VDegPull.deg_pull hC hY doubleCoverInclusion (VDegTow.idx doubleCoverInclusion) (PadicSections.K.place_deg_eq_one_of_isAlgClosed₄ hC)
    (fun V => VDegMain.single_deg hC hY doubleCoverInclusion V) D
  rw [idx_two h2] at this
  exact_mod_cast this

end QuadraticCoverEquivariance
end G
end PadicSections
