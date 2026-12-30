import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CuspGroups.ClassAction

noncomputable section

namespace PadicSections
namespace G

open B

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

theorem stabilizer_cuspClass {Γ : Type} [Group Γ] (φ : Γ →* towerGaloisGroup₂ k L A l S)
    {H : Subgroup (towerGaloisGroup₂ k L A l S)} (hH : H.Normal) (W : CuspPlace k L A l S) :
    letI := cuspClassMulAction φ hH
    MulAction.stabilizer Γ (Quot.mk (cuspPlaceConjugate H) W) = (twStab W.1 ⊔ H).comap φ := by
  letI := cuspClassMulAction φ hH
  ext γ
  rw [MulAction.mem_stabilizer_iff, cuspClass_smul_mk, quot_mk_eq_iff_cuspPlaceConjugate, Subgroup.mem_comap]
  change (∃ h ∈ H, W.1 = ConjugatePlaceStabilizer.placeComap h (ConjugatePlaceStabilizer.placeComap (φ γ)⁻¹ W.1)) ↔ _
  have key : ∀ h : towerGaloisGroup₂ k L A l S, W.1 = ConjugatePlaceStabilizer.placeComap h (ConjugatePlaceStabilizer.placeComap (φ γ)⁻¹ W.1) ↔
      h⁻¹ * φ γ ∈ twStab W.1 := by
    intro h
    rw [placeComap_placeComap]
    have e := placeComap_eq_iff 1 ((φ γ)⁻¹ * h) W.1
    rw [placeConj_one] at e
    rw [e, one_mul, mul_inv_rev, inv_inv]
  simp_rw [key]
  haveI := hH
  constructor
  · rintro ⟨h, hh, hs⟩
    rw [Subgroup.mem_sup_of_normal_right]
    refine ⟨h⁻¹ * φ γ, hs, (h⁻¹ * φ γ)⁻¹ * h * (h⁻¹ * φ γ), ?_, by group⟩
    have := hH.conj_mem h hh (h⁻¹ * φ γ)⁻¹
    simpa using this
  · intro hm
    obtain ⟨s, hs, z, hz, e⟩ := Subgroup.mem_sup_of_normal_right.1 hm
    refine ⟨s * z * s⁻¹, hH.conj_mem z hz s, ?_⟩
    rw [← e]
    have : (s * z * s⁻¹)⁻¹ * (s * z) = s := by group
    rw [this]; exact hs

theorem cuspClassStabilizer_ram {Γ : Type} [Group Γ] (φ : Γ →* towerGaloisGroup₂ k L A l S)
    {H : Subgroup (towerGaloisGroup₂ k L A l S)} (hH : H.Normal) (Y : Subgroup Γ) (X : Subgroup (towerGaloisGroup₂ k L A l S))
    (hYX : ∀ W : CuspPlace k L A l S, Y ≤ (twStab W.1 ⊔ H).comap φ ↔ X ≤ twStab W.1 ⊔ H) :
    letI := cuspClassMulAction φ hH
    Nat.card {q : Quot (cuspPlaceConjugate H) // Y ≤ MulAction.stabilizer Γ q} = fixedCuspClassCount H X := by
  letI := cuspClassMulAction φ hH
  unfold fixedCuspClassCount
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro q
  induction q using Quot.ind with
  | mk W0 =>
    rw [stabilizer_cuspClass φ hH W0]
    constructor
    · intro h; exact ⟨W0, rfl, (hYX W0).1 h⟩
    · rintro ⟨W, hW, hX⟩
      have e1 := stabilizer_cuspClass φ hH W
      rw [hW, stabilizer_cuspClass φ hH W0] at e1
      rw [e1]; exact (hYX W).2 hX

end G
end PadicSections
