import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.FiniteCharacters
set_option autoImplicit false
set_option linter.unusedVariables false
open NumberField Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SplitPlacesMass
open ArtinGalois.EllipticWhittakerLocal

section loc
variable {x : LocalCorrespondence.LF}

theorem norm_le_of_val (D : LocalCorrespondence.Ms x) (e : ℕ) {y : x.K} (h : Valued.v y ≤ Valued.v ((D.ϖ : x.K) ^ (e + 1))) :
    ‖y‖ ≤ (x.q : ℝ) ^ (-(e : ℤ)) := by
  have hq : (1 : ℝ) ≤ (x.q : ℝ) := le_of_lt (SymplecticTransfer.one_lt_residueCard₇ x.v)
  by_cases hy : y = 0
  · rw [hy, norm_zero]; positivity
  have hv : Valued.v y ≠ 0 := by simpa using hy
  obtain ⟨k, hk⟩ : ∃ k : ℤ, Valued.v y = WithZero.exp k := ⟨WithZero.log (Valued.v y), (WithZero.exp_log hv).symm⟩
  have hϖ : Valued.v ((D.ϖ : x.K) ^ (e + 1)) = WithZero.exp (-((e : ℤ) + 1)) := by
    have h : Valued.v (D.ϖ : x.K) = WithZero.exp (-1 : ℤ) := D.unif
    rw [map_pow, h, ← WithZero.exp_nsmul]
    congr 1; push_cast; ring
  rw [hk, hϖ, WithZero.exp_le_exp] at h
  rw [SymplecticTransfer.norm_of_val x.v hk]
  exact zpow_le_zpow_right₀ hq (by omega)

theorem val_one_of_close (D : LocalCorrespondence.Ms x) (e : ℕ) {z : x.K} (h : Valued.v (z - 1) ≤ Valued.v ((D.ϖ : x.K) ^ (e + 1))) :
    Valued.v z = 1 := by
  have hlt : Valued.v (z - 1) < 1 := by
    refine lt_of_le_of_lt h ?_
    have hh : Valued.v (D.ϖ : x.K) = WithZero.exp (-1 : ℤ) := D.unif
    rw [map_pow, hh, ← WithZero.exp_nsmul, ← WithZero.exp_zero, WithZero.exp_lt_exp]
    simp <;> omega
  have e1 : z = (z - 1) + 1 := by ring
  rw [e1, Valuation.map_add_eq_of_lt_right _ (by rw [map_one]; exact hlt), map_one]

theorem cc_near_one (D : LocalCorrespondence.Ms x) {n : ℕ} (σ : LocalCorrespondence.Irr x n) (e : ℕ) (hf : WeilDeligneDictionary.fixed σ e ≠ ⊥) {ω : x.Kˣ →* ℂˣ}
    (hω : σ.IsCentralCharacter ω) (z : x.Kˣ) (hz : Valued.v ((z : x.K) - 1) ≤ Valued.v ((D.ϖ : x.K) ^ (e + 1))) : ω z = 1 := by
  obtain ⟨a, ha, ha0⟩ := (Submodule.ne_bot_iff _).1 hf
  have hv := val_one_of_close D e hz
  have hK : (RamanujanSelberg.blockScalarDiagonal n z : x.G n) ∈ WeilDeligneDictionary.MirabolicCongruenceSubgroup x n e := by
    refine ⟨ArtinGaloisProofs.FamilyCount.scalar_mem_maximalCompact z hv, fun a' b _ => ?_⟩
    have hn := norm_le_of_val D e hz
    simp only [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs with h1 h2
    · exact hn
    · exfalso; have := h1 ▸ a'.isLt; omega
    · rw [sub_self, norm_zero]; positivity
  have hfix : σ.π (RamanujanSelberg.blockScalarDiagonal n z) a = a := by
    unfold WeilDeligneDictionary.fixed at ha
    simp only [Submodule.mem_iInf] at ha
    have := ha _ hK
    rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero] at this
    exact this
  rw [hω z a] at hfix
  have h2 : ((ω z : ℂ) - 1) • a = 0 := by rw [sub_smul, hfix, one_smul, sub_self]
  rcases smul_eq_zero.1 h2 with h3 | h3
  · exact Units.ext (by rw [Units.val_one]; exact sub_eq_zero.1 h3)
  · exact absurd h3 ha0

end loc

end ArtinGaloisProofs.SplitPlacesMass
