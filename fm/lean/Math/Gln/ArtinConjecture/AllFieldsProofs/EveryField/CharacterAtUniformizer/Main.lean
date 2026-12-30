import Gln.ArtinConjecture.AllFields.EveryField.Analysis.Continuation.Rules
import Gln.ArtinConjecture.AllFields.EveryField.Companions.GlobalTwistDefs
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TorusCharacterAtP
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing MC
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)

theorem eta_p {p : ℕ} [Fact p.Prime] {K : PField p} [FiniteDimensional ℚ_[p] K] (𝒯₂ : An.Torus K) {R : Type} [CommRing R]
    [PComplete p R] {e : ℤ} (a₂ : 𝒯₂.G →* Rˣ)
    (loc : ∀ s : Blk.weil K, a₂ (𝒯₂.S.π (recip s)) = padicIntHom p R ↑(fixingCyclotomicCharacter (weilToGalois s) ^ e))
    (z : (↥K)ˣ) (hz : (z : ↥K) = (p : ↥K)) : a₂ (𝒯₂.S.π z) = 1 := by
  obtain ⟨s, hs⟩ := Blk.recip_surjective (K := K) z
  have hn := Blk.algNorm_recip s
  rw [hs, hz] at hn
  have hp : ((p : ℕ) : ↥K) = algebraMap ℚ_[p] ↥K (p : ℚ_[p]) := by simp
  rw [hp, Algebra.norm_algebraMap] at hn
  have hu : ‖((Blk.cyc s.1 : ℤ_[p]) : ℚ_[p])‖ = 1 := by
    rw [PadicInt.padic_norm_e_of_padicInt]; exact (PadicInt.isUnit_iff).1 (Blk.cyc s.1).isUnit
  have hnorm := congrArg norm hn
  rw [norm_mul, hu, one_mul, norm_pow, norm_zpow, Padic.norm_p] at hnorm
  have hd : Blk.deg s.1 = (Module.finrank ℚ_[p] ↥K : ℤ) := by
    have h1 : (0 : ℝ) < (p : ℝ)⁻¹ := by have := (Fact.out : p.Prime).pos; positivity
    have h2 : (p : ℝ)⁻¹ ≠ 1 := by
      have := (Fact.out : p.Prime).one_lt
      exact inv_ne_one.2 (by exact_mod_cast this.ne')
    rw [← zpow_natCast] at hnorm
    exact ((zpow_right_injective₀ h1 h2) hnorm).symm
  rw [hd, zpow_natCast] at hn
  have hpne : ((p : ℚ_[p]) ^ Module.finrank ℚ_[p] ↥K) ≠ 0 := pow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hc1 : ((Blk.cyc s.1 : ℤ_[p]) : ℚ_[p]) = 1 := by
    have := hn.symm
    rwa [mul_eq_right₀ hpne] at this
  have hc : Blk.cyc s.1 = 1 := by
    refine Units.ext (Subtype.ext ?_)
    rw [Units.val_one]
    exact hc1.trans PadicInt.coe_one.symm
  have hk : fixingCyclotomicCharacter (weilToGalois s) = 1 := hc
  have h := loc s
  rw [hs, hk, one_zpow] at h
  ext
  simpa using h

end ArtinAllFieldsProofs.TorusCharacterAtP
