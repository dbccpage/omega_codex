import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.DiagonalVanishingOrder.RegularFunctions
import Gln.AnabelianGeometry.Foundations.Curves.PlaceSpecialization.Extension
import Gln.AnabelianGeometry.Foundations.Curves.ConstantReduction.Main04
import Gln.AnabelianGeometry.Foundations.Curves.GenericTuples.Part01

noncomputable section

open Classical

namespace PadicSections.G

open PadicSections.G.ThetaVarieties PadicSections.G.Mv PadicSections.G.ThetaVarieties.SpecializationComposition PadicSections.G.ThetaVarieties.GenericPairOverField

def SpecializationCompAutInv {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) : Sp Ω where
  w := s.w
  ρ := (σ.symm.toRingEquiv.toRingHom).comp s.ρ
  loc := by haveI := s.loc; infer_instance

theorem specializationCompAutInv_to_iff {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (s : Sp Ω) (σ : Ω ≃ₐ[K] Ω) (a b : Ω) :
    (SpecializationCompAutInv s σ).SpecializesTo₂ a b ↔ s.SpecializesTo₂ a (σ b) := by
  constructor
  · rintro ⟨h, hb⟩
    refine ⟨h, ?_⟩
    rw [← hb]
    show s.ρ ⟨a, h⟩ = σ (σ.symm (s.ρ ⟨a, h⟩))
    rw [AlgEquiv.apply_symm_apply]
  · rintro ⟨h, hb⟩
    refine ⟨h, ?_⟩
    show σ.symm (s.ρ ⟨a, h⟩) = b
    rw [hb, AlgEquiv.symm_apply_apply]

theorem red_specializationCompAutInv_sub_mem_lattice {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {p : ℕ} {k : Type} [Field k]
    [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}
    (hPs : ThetaFunctionFourthStatement) (hS0a : S0a) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h)
    (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) (σ : Ω ≃ₐ[K] Ω) (hσ : ∀ c ∈ k0 K k Ω, σ c = c) (Y : T.M) :
    T.red (SpecializationCompAutInv s σ) Y - σ.symm • T.red s Y ∈ T.Λ := by
  obtain ⟨m, hm, hpm, hm2⟩ := SpecializationChain.exists_m hp
  obtain ⟨N, ψ, hψ, -, hinj⟩ := hPs p K k Ω hp hU h T hT m hm hpm
  have hk0 : IsAlgClosedFiniteTrdeg (k0 K k Ω) := (c0_of p K k Ω hp hU).1
  have hσi : ∀ c ∈ k0 K k Ω, σ.symm c = c := fun c hc => by
    rw [AlgEquiv.symm_apply_eq]; exact (hσ c hc).symm
  set s' := SpecializationCompAutInv s σ
  have hs' : s'.IsSpecializationOver (k0 K k Ω) := fun c hc => by
    rw [specializationCompAutInv_to_iff, hσ c hc]; exact hs c hc
  set P1 := T.red s Y
  set Q := T.red s' Y
  set Q' := σ.symm • P1
  obtain ⟨-, -, -, c4⟩ := hS0a p K k Ω hp hU h T hT (k0 K k Ω) hk0
  have h0 : T.IsFixedOverSubfield (k0 K k Ω) 0 := fun σ _ => smul_zero σ
  have hm2' : 2 ≤ m ^ 2 := le_trans hm2 (Nat.le_self_pow (by norm_num) m)
  obtain ⟨B, hBf, hBs, hBnz⟩ := c4 (m ^ 2) 0 {P1, Q, Q'} hm2' h0
  have d1 : T.ThetaTranslateProduct B P1 ≠ 0 := hBnz P1 (by simp)
  have dQ : T.ThetaTranslateProduct B Q ≠ 0 := hBnz Q (by simp)
  have dQ' : T.ThetaTranslateProduct B Q' ≠ 0 := hBnz Q' (by simp)
  have key : ∀ j, ψ j Q = (T.ThetaTranslateProduct B Q / T.ThetaTranslateProduct B Q') * ψ j Q' := by
    intro j
    have hR := hψ j B hBf hBs
    have t1 := hR.2 s Y hs d1
    have tQ := (specializationCompAutInv_to_iff s σ _ _).1 (hR.2 s' Y hs' dQ)
    have e1 := to_unique s tQ t1
    have eq2 := (hR.1 P1 d1).2.2 σ.symm hσi
    have e : ψ j Q / T.ThetaTranslateProduct B Q = ψ j Q' / T.ThetaTranslateProduct B Q' := by
      change ψ j Q' / T.ThetaTranslateProduct B Q' = σ.symm (ψ j P1 / T.ThetaTranslateProduct B P1) at eq2
      have e1' : σ (ψ j Q / T.ThetaTranslateProduct B Q) = ψ j P1 / T.ThetaTranslateProduct B P1 := e1
      rw [eq2, ← e1', AlgEquiv.symm_apply_apply]
    rw [div_eq_div_iff dQ dQ'] at e
    rw [div_mul_eq_mul_div, eq_div_iff dQ']
    linear_combination e
  exact hinj Q' Q _ key

end PadicSections.G
