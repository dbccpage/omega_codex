import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.Statement
import Gln.AnabelianGeometry.Foundations.RepresentationTheory.CommutatorSubmodule.ClosedEmbedding

noncomputable section

open Matrix

namespace PadicSections
namespace G
namespace Hzk

section stab
variable {Mo W : Type} [Monoid Mo] [CommRing W] {r : ℕ} (Rt : Mo →* Matrix (Fin r) (Fin r) W)

theorem mulVec_mem_commutator_submodule (B : Mo) : ∀ y ∈ N0M Rt, (Rt B).mulVec y ∈ N0M Rt := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨B₁, C, C', B₂, x, rfl⟩ := hy
    apply Submodule.subset_span
    refine ⟨B * B₁, C, C', B₂, x, ?_⟩
    rw [Matrix.mulVec_mulVec, Rt.map_mul B B₁]
    simp only [Matrix.mul_assoc]
  | zero => simp
  | add x y _ _ hx hy => rw [Matrix.mulVec_add]; exact add_mem hx hy
  | smul a x _ hx => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ _ hx

theorem rep_apply_mem_commutator_submodule {G : Type} [Group G] (ρ : Representation W G (Fin r → W))
    (ch : G → Mo →* Wˣ)
    (hρ : ∀ g B x, ρ g ((Rt B).mulVec x) = ((ch g B : Wˣ) : W) • (Rt B).mulVec (ρ g x)) (g : G) :
    ∀ y ∈ N0M Rt, ρ g y ∈ N0M Rt := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨B₁, C, C', B₂, x, rfl⟩ := hy
    have hc : ((ch g (C * C') : Wˣ) : W) = ((ch g (C' * C) : Wˣ) : W) := by
      rw [map_mul, map_mul, mul_comm]
    have e : ρ g ((Rt B₁ * (Rt (C * C') - Rt (C' * C)) * Rt B₂).mulVec x) =
        (((ch g B₁ : Wˣ) : W) * ((ch g (C * C') : Wˣ) : W) * ((ch g B₂ : Wˣ) : W)) •
          (Rt B₁ * (Rt (C * C') - Rt (C' * C)) * Rt B₂).mulVec (ρ g x) := by
      simp only [← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.mulVec_sub, map_sub]
      rw [hρ, hρ, hρ, hρ, hρ, hρ, hc]
      simp only [Matrix.mulVec_smul, smul_sub, smul_smul]
      ring_nf
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨B₁, C, C', B₂, ρ g x, rfl⟩)
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

end stab

section basis
variable {W : Type} [CommRing W] [IsDomain W] [IsPrincipalIdealRing W] {r : ℕ}
  (N : Submodule W (Fin r → W))

def SubmodulePidRank : ℕ := (Submodule.basisOfPid (Pi.basisFun W (Fin r)) N).1

def SubmodulePidBasis : Module.Basis (Fin (SubmodulePidRank N)) W N :=
  (Submodule.basisOfPid (Pi.basisFun W (Fin r)) N).2

def SubmoduleCoordEmbedding : (Fin (SubmodulePidRank N) → W) →ₗ[W] (Fin r → W) :=
  N.subtype ∘ₗ (SubmodulePidBasis N).equivFun.symm.toLinearMap

theorem submoduleCoordEmbedding_inj : Function.Injective (SubmoduleCoordEmbedding N) := by
  exact Subtype.val_injective.comp (SubmodulePidBasis N).equivFun.symm.injective

theorem submoduleCoordEmbedding_mem (v) : SubmoduleCoordEmbedding N v ∈ N :=
  ((SubmodulePidBasis N).equivFun.symm v).2

theorem submoduleCoordEmbedding_surj (y) (hy : y ∈ N) : ∃ v, SubmoduleCoordEmbedding N v = y :=
  ⟨(SubmodulePidBasis N).equivFun ⟨y, hy⟩, by simp [SubmoduleCoordEmbedding]⟩

def RestrictedEndMatrix (T : Module.End W (Fin r → W)) (hT : ∀ y ∈ N, T y ∈ N) :
    Matrix (Fin (SubmodulePidRank N)) (Fin (SubmodulePidRank N)) W :=
  LinearMap.toMatrix' ((SubmodulePidBasis N).equivFun.toLinearMap ∘ₗ T.restrict hT ∘ₗ
    (SubmodulePidBasis N).equivFun.symm.toLinearMap)

theorem restrictedEndMatrix_spec (T : Module.End W (Fin r → W)) (hT : ∀ y ∈ N, T y ∈ N) (v) :
    SubmoduleCoordEmbedding N ((RestrictedEndMatrix N T hT).mulVec v) = T (SubmoduleCoordEmbedding N v) := by
  simp [RestrictedEndMatrix, SubmoduleCoordEmbedding, LinearMap.toMatrix'_mulVec, LinearMap.restrict_apply]

theorem restrictedEndMatrix_uniq (T : Module.End W (Fin r → W)) (hT : ∀ y ∈ N, T y ∈ N)
    (M : Matrix (Fin (SubmodulePidRank N)) (Fin (SubmodulePidRank N)) W)
    (hM : ∀ v, SubmoduleCoordEmbedding N (M.mulVec v) = T (SubmoduleCoordEmbedding N v)) :
    RestrictedEndMatrix N T hT = M := by
  have : ∀ v, (RestrictedEndMatrix N T hT).mulVec v = M.mulVec v := fun v =>
    submoduleCoordEmbedding_inj N (by rw [restrictedEndMatrix_spec, hM])
  ext i j
  have := congrFun (this (Pi.single j 1)) i
  simpa [Matrix.mulVec_single_one] using this

end basis

end Hzk
end G
end PadicSections
