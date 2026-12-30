import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.Statement

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def ptCuspA_act (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap (g.symm.toRingEquiv : twT k L A l S →+* twT k L A l S), by
    refine ⟨fun h => W.2.1 ?_, fun c => ?_⟩
    · rw [eq_top_iff]
      intro a _
      have h1 : g a ∈ W.1.comap (g.symm.toRingEquiv : twT k L A l S →+* twT k L A l S) :=
        by rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      simpa using h1
    · rw [ValuationSubring.mem_comap]
      have : (g.symm.toRingEquiv : twT k L A l S →+* twT k L A l S)
          (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) :=
        g.symm.commutes _
      rw [this]
      exact W.2.2 c⟩

theorem ptCuspA_mem_act (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (a : twT k L A l S) :
    a ∈ (ptCuspA_act g W).1 ↔ g.symm a ∈ W.1 := Iff.rfl

theorem ptCuspA_stab_act (g σ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (h : σ ∈ twStab W) :
    g * σ * g⁻¹ ∈ twStab (ptCuspA_act g W) := by
  intro a
  rw [ptCuspA_mem_act, ptCuspA_mem_act]
  have e : g.symm ((g * σ * g⁻¹) a) = σ (g.symm a) := by
    simp [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  rw [e]
  exact h (g.symm a)

theorem ptCuspA_stab_act_inv (g τ : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S)
    (h : τ ∈ twStab (ptCuspA_act g W)) : g⁻¹ * τ * g ∈ twStab W := by
  intro a
  have h1 := h (g a)
  rw [ptCuspA_mem_act, ptCuspA_mem_act] at h1
  have e : (g⁻¹ * τ * g) a = g.symm (τ (g a)) := by
    simp [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  rw [e, h1]
  simp

theorem ptCuspA_overS_act (g : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    twOverSet k L S _ (ptCuspA_act g W).1 ↔ twOverSet k L S _ W.1 := by
  have e : ((ptCuspA_act g W).1).comap (algebraMap L (twT k L A l S)) =
      W.1.comap (algebraMap L (twT k L A l S)) := by
    ext x
    show g.symm (algebraMap L _ x) ∈ W.1 ↔ algebraMap L _ x ∈ W.1
    rw [AlgEquiv.commutes]
  unfold twOverSet
  rw [e]

def towerPlaceComap₂ (ph : twT k L A l S ≃+* twT k L A l S) (Q : ℕ)
    (hQ : ∀ c : k, ph (algebraMap L _ (algebraMap k L c)) = algebraMap L _ (algebraMap k L c) ^ Q)
    (W : towerPlace k L A l S) : towerPlace k L A l S :=
  ⟨W.1.comap ph.toRingHom, by
    refine ⟨fun h => W.2.1 ?_, fun c => ?_⟩
    · rw [eq_top_iff]
      intro a _
      have h1 : ph.symm a ∈ W.1.comap ph.toRingHom := by rw [h]; exact ValuationSubring.mem_top _
      rw [ValuationSubring.mem_comap] at h1
      simpa using h1
    · rw [ValuationSubring.mem_comap]
      show ph (algebraMap L _ (algebraMap k L c)) ∈ W.1
      rw [hQ]
      exact W.1.pow_mem (W.2.2 c) Q⟩

theorem mem_towerPlaceComap_iff (ph : twT k L A l S ≃+* twT k L A l S) (Q : ℕ) hQ (W : towerPlace k L A l S)
    (a : twT k L A l S) : a ∈ (towerPlaceComap₂ ph Q hQ W).1 ↔ ph a ∈ W.1 := Iff.rfl

theorem conj_mem_stab_of_mem_stab_towerPlaceComap (ph : twT k L A l S ≃+* twT k L A l S) (Q : ℕ) hQ (W : towerPlace k L A l S)
    (τ τ' : towerGaloisGroup₂ k L A l S) (hc : twIsConj ph τ τ') (h : τ ∈ twStab (towerPlaceComap₂ ph Q hQ W)) :
    τ' ∈ twStab W := by
  intro a
  have h1 := h (ph.symm a)
  rw [mem_towerPlaceComap_iff, mem_towerPlaceComap_iff] at h1
  rw [hc a, h1]
  simp

theorem mem_stab_towerPlaceComap_of_conj_mem_stab (ph : twT k L A l S ≃+* twT k L A l S) (Q : ℕ) hQ
    (W : towerPlace k L A l S) (τ τ' : towerGaloisGroup₂ k L A l S) (hc : twIsConj ph τ τ') (h : τ' ∈ twStab W) :
    τ ∈ twStab (towerPlaceComap₂ ph Q hQ W) := by
  intro a
  rw [mem_towerPlaceComap_iff, mem_towerPlaceComap_iff]
  have e : ph (τ a) = τ' (ph a) := by rw [hc (ph a)]; simp
  rw [e]
  exact h (ph a)

def ptCuspA_res (N : Subgroup (towerGaloisGroup₂ k L A l S)) (W : towerPlace k L A l S) :
    ValuationSubring (towerLayerField N) :=
  W.1.comap (algebraMap (towerLayerField N) (twT k L A l S))

theorem ptCuspA_res_act (N : Subgroup (towerGaloisGroup₂ k L A l S)) (n : towerGaloisGroup₂ k L A l S) (hn : n ∈ N)
    (W : towerPlace k L A l S) : ptCuspA_res N (ptCuspA_act n W) = ptCuspA_res N W := by
  ext x
  show n.symm (x : twT k L A l S) ∈ W.1 ↔ (x : twT k L A l S) ∈ W.1
  have hx : n⁻¹ (x : twT k L A l S) = x :=
    (IntermediateField.mem_fixedField_iff N _).1 x.2 _ (N.inv_mem hn)
  rw [← AlgEquiv.aut_inv, hx]

end G
end PadicSections

end
