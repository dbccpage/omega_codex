import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.RestrictedFrobenius
import Gln.AnabelianGeometry.Foundations.Curves.FrobeniusFixedPlaces.TwistedConjugacy
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerPlaces.CuspFibres
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Transitivity
import Gln.AnabelianGeometry.Foundations.Curves.UnramifiedExtensions.Main

noncomputable section

namespace PadicSections
namespace G
namespace LayerPlacesOver

open B FiniteLevelTraceDefs LayerFrobenius TwistedConjugacySolutions

attribute [local instance] layerConstantAlgebra

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem act_mul (a b : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) :
    ptCuspA_act (a * b) W = ptCuspA_act a (ptCuspA_act b W) := by
  apply Subtype.ext
  ext y
  rw [ptCuspA_mem_act, ptCuspA_mem_act, ptCuspA_mem_act]
  rfl

theorem act_one (W : towerPlace k L A l S) : ptCuspA_act 1 W = W := by
  apply Subtype.ext
  ext y
  rw [ptCuspA_mem_act]
  rfl

theorem stab_of_act (a : towerGaloisGroup₂ k L A l S) (W : towerPlace k L A l S) (h : ptCuspA_act a W = W) :
    a ∈ twStab W := by
  intro x
  have := congrArg (fun V : towerPlace k L A l S => a x ∈ V.1) h
  simp only [ptCuspA_mem_act] at this
  rw [← this]
  simp

theorem act_inj {W : towerPlace k L A l S} (hW : twStab W = ⊥) {a b : towerGaloisGroup₂ k L A l S}
    (h : ptCuspA_act a W = ptCuspA_act b W) : a = b := by
  have h1 : ptCuspA_act (b⁻¹ * a) W = W := by
    rw [act_mul, h, ← act_mul, inv_mul_cancel, act_one]
  have h2 := stab_of_act _ _ h1
  rw [hW, Subgroup.mem_bot] at h2
  rw [← mul_inv_cancel_left b a, h2, mul_one]

theorem res_act_iff (hG : IsGalois L (twT k L A l S)) {U : Subgroup (towerGaloisGroup₂ k L A l S)}
    [hN : U.Normal] (hU : IsOpen (U : Set (towerGaloisGroup₂ k L A l S))) {W : towerPlace k L A l S}
    (hW : twStab W = ⊥) (a b : towerGaloisGroup₂ k L A l S) :
    ptCuspA_res U (ptCuspA_act a W) = ptCuspA_res U (ptCuspA_act b W) ↔
      (a : towerGaloisGroup₂ k L A l S ⧸ U) = (b : towerGaloisGroup₂ k L A l S ⧸ U) := by
  rw [QuotientGroup.eq]
  constructor
  · intro h
    obtain ⟨n, hn, hnW⟩ := ptCuspB_fiber hG U hU _ _ h
    rw [← act_mul] at hnW
    have e := act_inj hW hnW
    rw [e]
    have := hN.conj_mem _ hn a⁻¹
    simpa [mul_assoc] using this
  · intro h
    have e : b = (a * (a⁻¹ * b) * a⁻¹) * a := by group
    rw [e, act_mul]
    exact (ptCuspA_res_act U _ (hN.conj_mem _ h a) _).symm

end LayerPlacesOver
end G
end PadicSections
