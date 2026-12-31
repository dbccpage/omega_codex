import Gln.ArtinConjecture.GaloisFields.Statements.ResidualImage.PadicRank
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.DihedralCocycle.CharacterLocalData
set_option autoImplicit false

open scoped Classical
open DworkFamily.St (Fld AbsGaloisRat Gal Qb)
open ArtinGalois.Data (sqrtF)
noncomputable section

theorem ArtinGalois.BNodes21.anticyclotomicRankOneOfRankTwo_holds : ArtinGalois.BNodes21.AnticyclotomicRankOneOfRankTwo := by
  unfold ArtinGalois.BNodes21.AnticyclotomicRankOneOfRankTwo ArtinGalois.BNodes18.AntiCycRank1
  intro h2 hc p _ a ha hns lam mu hl1 hl2 hl3 hm1 hm2 hm3
  obtain ⟨κ, hk1, hk2, ⟨h0, hh0, hk0⟩, hk3⟩ := hc p a ha hns
  obtain ⟨α, β, γ, hne, hrel⟩ := h2 p a ha hns lam mu κ hl1 hl2 hm1 hm2 hk1 hk2
  obtain ⟨c, hcc⟩ := ArtinGaloisProofs.DihedralCharacterConstruction.exists_cc
  have hγ : γ = 0 := by
    have e1 := hrel h0 hh0
    have e2 := hrel (c * h0 * c⁻¹) (ArtinGaloisProofs.DihedralCharacterConstruction.fix_conj_sqrt hh0)
    rw [hl3 c hcc h0 hh0, hm3 c hcc h0 hh0, hk3 c hcc h0 hh0] at e2
    have e3 : (2 : ℚ_[p]) * (γ * κ h0) = 0 := by linear_combination e1 + e2
    exact (mul_eq_zero.1 ((mul_eq_zero.1 e3).resolve_left two_ne_zero)).resolve_right hk0
  refine ⟨α, -β, ?_, fun h hh => ?_⟩
  · rcases hne with h | h | h
    · exact Or.inl h
    · exact Or.inr (neg_ne_zero.2 h)
    · exact absurd hγ h
  · have e := hrel h hh
    rw [hγ] at e
    linear_combination e
