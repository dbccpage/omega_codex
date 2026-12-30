import Gln.ArtinConjecture.GaloisFields.PadicGroups.EllipticRepresentations.TateConductor
set_option autoImplicit false
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MonomialDeterminesConductor

theorem two_le_q (y : LocalCorrespondence.LF) : 2 ≤ y.q := by
  show 1 < y.q
  rw [LocalCorrespondence.LF.q, Nat.one_lt_iff_ne_zero_and_ne_one]
  exact ⟨fun h => y.v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h),
    fun h => y.v.isPrime.ne_top (Ideal.absNorm_eq_one_iff.mp h)⟩

theorem exponent_eq {q : ℕ} (hq : 2 ≤ q) {c c' : ℂ} {f f' : ℕ} (hc : c ≠ 0)
    (h : ∀ s : ℂ, c * ((q : ℂ) ^ (-s)) ^ f = c' * ((q : ℂ) ^ (-s)) ^ f') : f = f' := by
  have h0 := h 0
  have h1 := h (-1)
  simp at h0 h1
  subst h0
  have h2 : ((q ^ f : ℕ) : ℂ) = ((q ^ f' : ℕ) : ℂ) := by
    push_cast
    simpa [hc] using h1
  exact Nat.pow_right_injective hq (Nat.cast_injective h2)

theorem character_conductor_of_tate_ramified (hE : ArtinGalois.EllipticWhittakerLocal.CondExSt) (hT : ArtinGalois.EllipticWhittakerLocal.TateRamSt) : ArtinGalois.EllipticWhittakerLocal.CharCondSt := by
  intro a εf rr hL y D χ Φ ϖ f hϖ hψ hΦ hram ⟨c, hc, hmon⟩
  obtain ⟨f', hf', htriv, hne⟩ := hE a εf rr hL y χ ϖ hϖ hram
  obtain ⟨c', -, h'⟩ := hT a εf rr hL y D χ Φ ϖ f' hϖ hψ hΦ hf' htriv hne
  have he : f = f' := exponent_eq (two_le_q y) hc fun s => (hmon s).symm.trans (h' s)
  subst he
  exact ⟨hf', htriv, hne⟩

end ArtinGaloisProofs.MonomialDeterminesConductor

theorem ArtinGalois.EllipticWhittakerLocal.e6CharJoin_holds : ArtinGalois.EllipticWhittakerLocal.E6CharJoin := by
  unfold ArtinGalois.EllipticWhittakerLocal.E6CharJoin
  exact ArtinGaloisProofs.MonomialDeterminesConductor.character_conductor_of_tate_ramified
