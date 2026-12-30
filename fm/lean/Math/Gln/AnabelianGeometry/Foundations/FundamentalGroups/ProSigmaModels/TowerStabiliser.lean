import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.Conjugation
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaModels.StrongForm

noncomputable section

namespace PadicSections
namespace G
namespace ModelTowerLiftSubgroup

open TowerLiftExistence TowerLiftSubgroup ModelTowerLift B HR

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
variable {n : ℕ} {l : ℕ} {π : E →* HE.GK K} {F : Subgroup E} {S : Fin n → HPlace (HE.Cl K) L}
  {al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F}

def TowerLiftStabilizer (l : ℕ) (π : E →* HE.GK K) (F : Subgroup E) (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) (T : Set (twT (HE.Cl K) L A l (Set.range S))) :
    Subgroup E where
  carrier := {e | ∃ th, IsCompatibleTowerAutomorphism l π F S al e th ∧ ∀ y, y ∈ T ↔ th y ∈ T}
  one_mem' := ⟨_, thOK_one_refl, fun y => Iff.rfl⟩
  mul_mem' := fun ⟨_, h₁, k₁⟩ ⟨_, h₂, k₂⟩ => ⟨_, thOK_mul_trans h₁ h₂, fun y => (k₂ y).trans (k₁ _)⟩
  inv_mem' := fun {e} ⟨th, h, k⟩ => ⟨_, thOK_inv_symm h, fun y => by
    have := k (th.symm y); rw [RingEquiv.apply_symm_apply] at this; exact this.symm⟩

theorem mem_towerLiftStabilizer {T : Set (twT (HE.Cl K) L A l (Set.range S))} {e : E} :
    e ∈ TowerLiftStabilizer l π F S al T ↔ ∃ th, IsCompatibleTowerAutomorphism l π F S al e th ∧ ∀ y, y ∈ T ↔ th y ∈ T := Iff.rfl

theorem le_towerLiftStabilizer (hF : F ≤ π.ker) {T : Set (twT (HE.Cl K) L A l (Set.range S))}
    (hT : ∀ (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) y, y ∈ T ↔ σ y ∈ T) : F ≤ TowerLiftStabilizer l π F S al T := by
  intro f hf
  obtain ⟨th, hth⟩ := le_conjugationGroup (al := al) hF hf
  refine ⟨(al.symm ⟨f, hf⟩).toRingEquiv, ?_, fun y => hT _ y⟩
  have h2 := le_conjugationGroup (S := S) (al := al) hF hf
  clear h2 th hth
  refine ⟨fun x => ⟨x, by simp⟩, fun x => ⟨x, ?_⟩, fun x => ?_, ?_⟩
  · rw [AlgEquiv.toRingEquiv_symm]; simp
  · have h1 : π f = 1 := hF hf
    simp [h1]
  · intro σ σ' h
    have hs : σ' = al.symm ⟨f, hf⟩ * σ * (al.symm ⟨f, hf⟩)⁻¹ := AlgEquiv.ext fun x => by
      rw [h x]; simp [AlgEquiv.aut_inv]
    rw [hs, map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
    simp

theorem t0_keep {L₁ : Type} [Field L₁] (jL : L₁ →+* L) (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (y) :
    y ∈ T0 (A := A) (l := l) S jL ↔ σ y ∈ T0 S jL := by
  have hc : ∀ (τ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (P : Polynomial L₁) z,
      P.eval₂ ((algebraMap L (twT (HE.Cl K) L A l (Set.range S))).comp jL) (τ z) =
        τ (P.eval₂ ((algebraMap L (twT (HE.Cl K) L A l (Set.range S))).comp jL) z) := by
    intro τ P z
    rw [show τ (P.eval₂ ((algebraMap L (twT (HE.Cl K) L A l (Set.range S))).comp jL) z) =
      (τ : twT (HE.Cl K) L A l (Set.range S) →+* twT (HE.Cl K) L A l (Set.range S))
        (P.eval₂ ((algebraMap L (twT (HE.Cl K) L A l (Set.range S))).comp jL) z) from rfl,
      Polynomial.hom_eval₂]
    congr 1
    ext x; simp
  constructor
  · rintro ⟨P, hP, h0⟩; exact ⟨P, hP, by rw [hc, h0, map_zero]⟩
  · rintro ⟨P, hP, h0⟩
    refine ⟨P, hP, ?_⟩
    apply σ.injective
    rw [← hc, h0, map_zero]

end ModelTowerLiftSubgroup
end G
end PadicSections
