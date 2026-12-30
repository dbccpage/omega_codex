import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ArithmeticHomologyFiniteness.Parabolic.Defs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
open CategoryTheory Limits

namespace ArtinAllFieldsProofs.NeatLevelResolution
open ArtinAllFields.EF.Sh ArtinAllFields.Cx ArtinAllFields.Ch

variable {p N : ℕ} [Fact p.Prime] {K : Type} [Field K] [NumberField K] (X : Side p K)

theorem unip_normal {S : Set (Pl K)} (J : Subgroup (GA K N)) (σ : Set (CoordSubspace K N)) (g : GA K N) :
    ((flagUnipotentRadical σ).comap ((flagStabilizer σ).subtype.comp (lvl X S J (flagStabilizer σ) g).subtype)).Normal := by
  have conj_unip : ∀ {γ u : GeneralLinearOver K N}, γ ∈ flagStabilizer σ → u ∈ flagUnipotentRadical σ → γ * u * γ⁻¹ ∈ flagUnipotentRadical σ := by
    intro γ u hγ hu
    obtain ⟨hu1, hu2⟩ := hu
    refine ⟨mul_mem (mul_mem hγ hu1) (inv_mem hγ), fun F hF x hx => ?_⟩
    set gm : Matrix (Fin N) (Fin N) K := (γ : Matrix (Fin N) (Fin N) K)
    set gi : Matrix (Fin N) (Fin N) K := ((γ⁻¹ : GeneralLinearOver K N) : Matrix (Fin N) (Fin N) K)
    set m : Matrix (Fin N) (Fin N) K := (u : Matrix (Fin N) (Fin N) K)
    have ggi : gm * gi = 1 := by simp [gm, gi]
    have hy : gi.mulVec x ∈ F := by
      rcases hF with rfl | hF
      · exact Submodule.mem_top
      · rw [← (mem_flagStabilizer.1 (inv_mem hγ)) F hF]; exact ⟨x, hx, rfl⟩
    have st : ∀ y ∈ below σ F, gm.mulVec y ∈ below σ F := by
      intro y hy
      have e : (below σ F).map gm.mulVecLin ≤ below σ F := by
        simp only [below, Submodule.map_iSup]
        refine iSup₂_le fun F' hF' => iSup_le fun lt => ?_
        rw [(mem_flagStabilizer.1 hγ) F' hF']
        exact le_iSup₂_of_le F' hF' (le_iSup_of_le lt le_rfl)
      exact e ⟨y, hy, rfl⟩
    have : ((γ * u * γ⁻¹ : GeneralLinearOver K N) : Matrix (Fin N) (Fin N) K).mulVec x - x =
        gm.mulVec (m.mulVec (gi.mulVec x) - gi.mulVec x) := by
      have e1 : ((γ * u * γ⁻¹ : GeneralLinearOver K N) : Matrix (Fin N) (Fin N) K) = gm * m * gi := by simp [gm, m, gi]
      rw [e1, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ggi, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec]
    rw [this]
    exact st _ (hu2 F hF _ hy)
  constructor
  intro n hn h
  simp only [Subgroup.mem_comap, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    Subgroup.coe_mul, Subgroup.coe_inv] at hn ⊢
  exact conj_unip (h : flagStabilizer σ).2 hn

end ArtinAllFieldsProofs.NeatLevelResolution
