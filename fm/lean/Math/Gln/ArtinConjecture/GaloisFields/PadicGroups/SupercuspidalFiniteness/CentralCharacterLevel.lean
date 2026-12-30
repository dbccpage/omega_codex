import Gln.ArtinConjecture.GaloisFields.Statements.SpectralMembers.SupercuspidalDual
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.LocalCount
import Gln.ArtinConjecture.GaloisFields.Families.FamilyCount.CentralCharacterConductor
import Gln.ArtinConjecture.GaloisFields.PadicGroups.FormalDegreeBounds.UnramifiedTwists
import Gln.ArtinConjecture.GaloisFields.LocalFields.CharacterFiniteness.Main
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.ParahoricEigenline.UnramifiedCharacters
set_option autoImplicit false
open NumberField
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.SupercuspidalFinitenessMain

variable {x : LocalCorrespondence.LF}

theorem char_eq {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {ω ω' : x.Kˣ →* ℂˣ} (h1 : ω ϖ = ω' ϖ)
    (h2 : ∀ z : x.Kˣ, Valued.v (z : x.K) = 1 → ω z = ω' z) : ω = ω' := by
  ext1 a
  set k : ℤ := ArtinGaloisProofs.f43.valuationOrder (a : x.K) with hk
  have ha : Valued.v (a : x.K) = WithZero.exp (-k) := by
    have h0 : Valued.v (a : x.K) ≠ 0 := by simp
    rw [← WithZero.exp_log h0, hk, ArtinGaloisProofs.f43.valuationOrder, neg_neg]
  have hu : Valued.v ((a * ϖ ^ (-k) : x.Kˣ) : x.K) = 1 := by
    rw [Units.val_mul, map_mul, Units.val_zpow_eq_zpow_val, map_zpow₀, ha]
    have h3 : Valued.v (ϖ : x.K) = WithZero.exp (-1) := hϖ
    rw [h3, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have e : a = (a * ϖ ^ (-k)) * ϖ ^ k := by group
  rw [e, map_mul ω (a * ϖ ^ (-k)) (ϖ ^ k), map_mul ω' (a * ϖ ^ (-k)) (ϖ ^ k), map_zpow, map_zpow, h2 _ hu, h1]

theorem unr1_of_unrC {χ : x.Kˣ →* ℂˣ} (h : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter χ) : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ :=
  fun z hz => h z (ArtinGaloisProofs.f43.norm_one_iff.2 hz)

theorem unrC_of_unr1 {χ : x.Kˣ →* ℂˣ} (h : ArtinGalois.AutomorphicHeckeAnalysis.IsUnramifiedCharacter₂ χ) : ArtinGalois.EllipticWhittakerLocal.IsUnramifiedLocalCharacter χ :=
  fun z hz => h z (ArtinGaloisProofs.f43.norm_one_iff.1 hz)

theorem cc_small {n e : ℕ} {σ : LocalCorrespondence.Irr x n} {ω : x.Kˣ →* ℂˣ} (hc : σ.IsCentralCharacter ω) (hf : WeilDeligneDictionary.fixed σ e ≠ ⊥)
    (z : x.Kˣ) (hz1 : ‖(z : x.K)‖ = 1) (hz2 : ‖(z : x.K) - 1‖ < (x.q : ℝ) ^ (-(e : ℤ))) : ω z = 1 := by
  have hq : (1 : ℝ) < x.q := by exact_mod_cast ArtinGaloisProofs.f43.one_lt_q x
  have hk : (RamanujanSelberg.blockScalarDiagonal n z : x.G n) ∈ WeilDeligneDictionary.MirabolicCongruenceSubgroup x n e := by
    refine ⟨ArtinGaloisProofs.FamilyCount.scalar_mem_maximalCompact z (ArtinGaloisProofs.f43.norm_one_iff.1 hz1), fun a b _ => ?_⟩
    by_cases hab : a = b
    · subst hab
      simp only [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply_eq, a.isLt, if_true, Matrix.one_apply_eq]
      exact hz2.le
    · simp only [RamanujanSelberg.blockScalarDiagonal, Matrix.diagonal_apply_ne _ hab, Matrix.one_apply_ne hab, sub_zero, norm_zero]
      positivity
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
  simp only [WeilDeligneDictionary.fixed, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply,
    sub_eq_zero] at hv
  have e := hv _ hk
  rw [hc z v] at e
  have e2 : ((ω z : ℂ) - 1) • v = 0 := by rw [sub_smul, e, one_smul, sub_self]
  rcases smul_eq_zero.mp e2 with h | h
  · exact Units.ext (sub_eq_zero.mp h)
  · exact absurd h hv0

end ArtinGaloisProofs.SupercuspidalFinitenessMain
