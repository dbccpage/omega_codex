import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.ProSigmaLevels.PermutationStatement

noncomputable section

namespace PadicSections
namespace G
namespace TowerLiftSubgroup

open TowerLiftExistence B HR

variable {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
variable {K : Type} [Field K] {L A : Type} [Field L] [Field A] [Algebra (HE.Cl K) L] [Algebra L A]
variable {n : ℕ} {l : ℕ} {π : E →* HE.GK K} {F : Subgroup E} {S : Fin n → HPlace (HE.Cl K) L}
  {al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F}

def conjTowerAut (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))
    (h : ∀ x : L, ∃ y : L, th.symm (algebraMap L _ x) = algebraMap L _ y)
    (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) :=
  AlgEquiv.ofRingEquiv (f := (th.symm.trans σ.toRingEquiv).trans th) (fun x => by
    obtain ⟨y, hy⟩ := h x
    have h1 : th (algebraMap L _ y) = algebraMap L _ x := by rw [← hy]; simp
    simp only [RingEquiv.coe_trans, Function.comp_apply, hy, AlgEquiv.coe_ringEquiv, AlgEquiv.commutes, h1])

theorem conjTowerAut_apply (th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S))
    (h : ∀ x : L, ∃ y : L, th.symm (algebraMap L _ x) = algebraMap L _ y)
    (σ : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S)) (x : twT (HE.Cl K) L A l (Set.range S)) :
    conjTowerAut th h σ x = th (σ (th.symm x)) := rfl

theorem thOK_one_refl : IsCompatibleTowerAutomorphism l π F S al 1 (RingEquiv.refl _) := by
  refine ⟨fun x => ⟨x, rfl⟩, fun x => ⟨x, rfl⟩, fun x => by simp, ?_⟩
  intro σ σ' h
  have : σ' = σ := AlgEquiv.ext fun x => by simpa using h x
  subst this
  simp

theorem thOK_mul_trans {e₁ e₂ : E} {th₁ th₂ : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)}
    (h₁ : IsCompatibleTowerAutomorphism l π F S al e₁ th₁) (h₂ : IsCompatibleTowerAutomorphism l π F S al e₂ th₂) :
    IsCompatibleTowerAutomorphism l π F S al (e₁ * e₂) (th₂.trans th₁) := by
  obtain ⟨a₁, b₁, c₁, r₁⟩ := h₁
  obtain ⟨a₂, b₂, c₂, r₂⟩ := h₂
  refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := a₂ x
    obtain ⟨z, hz⟩ := a₁ y
    exact ⟨z, by simp [hy, hz]⟩
  · obtain ⟨y, hy⟩ := b₁ x
    obtain ⟨z, hz⟩ := b₂ y
    exact ⟨z, by simp [RingEquiv.symm_trans_apply, hy, hz]⟩
  · simp only [RingEquiv.coe_trans, Function.comp_apply, c₂, c₁, map_mul, AlgEquiv.mul_apply]
  · intro σ σ' h
    have e2 := r₂ σ (conjTowerAut th₂ b₂ σ) (fun x => rfl)
    have e1 := r₁ (conjTowerAut th₂ b₂ σ) σ' (fun x => by
      rw [h x, conjTowerAut_apply]; simp [RingEquiv.symm_trans_apply])
    rw [e1, e2]; group

theorem thOK_inv_symm {e : E} {th : twT (HE.Cl K) L A l (Set.range S) ≃+* twT (HE.Cl K) L A l (Set.range S)}
    (h : IsCompatibleTowerAutomorphism l π F S al e th) : IsCompatibleTowerAutomorphism l π F S al e⁻¹ th.symm := by
  obtain ⟨a, b, c, r⟩ := h
  refine ⟨b, fun x => by simpa using a x, fun x => ?_, ?_⟩
  · apply th.injective
    rw [RingEquiv.apply_symm_apply, c]
    have : (π e) ((π e⁻¹) x) = x := by
      have h0 := congrArg (fun g : HE.GK K => g x)
        (show π e * π e⁻¹ = 1 by rw [← map_mul, mul_inv_cancel, map_one])
      simpa using h0
    rw [this]
  · intro σ σ' h
    have := r σ' σ (fun x => by rw [h (th.symm x)]; simp)
    rw [this]; group

def GG (l : ℕ) (π : E →* HE.GK K) (F : Subgroup E) (S : Fin n → HPlace (HE.Cl K) L)
    (al : towerGaloisGroup₂ (HE.Cl K) L A l (Set.range S) ≃ₜ* F) : Subgroup E where
  carrier := {e | ∃ th, IsCompatibleTowerAutomorphism l π F S al e th}
  one_mem' := ⟨_, thOK_one_refl⟩
  mul_mem' := fun ⟨_, h₁⟩ ⟨_, h₂⟩ => ⟨_, thOK_mul_trans h₁ h₂⟩
  inv_mem' := fun ⟨_, h⟩ => ⟨_, thOK_inv_symm h⟩

theorem mem_conjugation_subgroup_iff {e : E} : e ∈ GG l π F S al ↔ ∃ th, IsCompatibleTowerAutomorphism l π F S al e th := Iff.rfl

theorem le_conjugationGroup (hF : F ≤ π.ker) : F ≤ GG l π F S al := by
  intro f hf
  refine ⟨(al.symm ⟨f, hf⟩).toRingEquiv, fun x => ⟨x, by simp⟩, fun x => ⟨x, ?_⟩, fun x => ?_, ?_⟩
  · rw [AlgEquiv.toRingEquiv_symm]; simp
  · have h1 : π f = 1 := hF hf
    simp [h1]
  · intro σ σ' h
    have hs : σ' = al.symm ⟨f, hf⟩ * σ * (al.symm ⟨f, hf⟩)⁻¹ := AlgEquiv.ext fun x => by
      rw [h x]; simp [AlgEquiv.aut_inv, AlgEquiv.toRingEquiv_symm]
    rw [hs, map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]
    simp

end TowerLiftSubgroup
end G
end PadicSections
