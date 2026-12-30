import Gln.ArtinConjecture.GaloisFields.LFunctions.ShellIntegrals.IteratedIntegral
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding ArtinGalois.ShellFunctionIntegrals
open scoped Classical ENNReal
noncomputable section

theorem ArtinGalois.ShellFunctionIntegrals.shellIntegral_finiteness_holds : ArtinGalois.ShellFunctionIntegrals.ShellIntegralFinite := by
  unfold ArtinGalois.ShellFunctionIntegrals.ShellIntegralFinite
  intro x n D W f m Φ s a hc
  obtain ⟨hn, hE, hW, hK⟩ := hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact ArtinGaloisProofs.ShellIntegralContinuity.finT_ne_top_and_lintegral_ne_top s a hE hW hK

theorem ArtinGalois.ShellFunctionIntegrals.shellIntegralUnfolding_holds : ArtinGalois.ShellFunctionIntegrals.ShellIntegralUnfolding := by
  unfold ArtinGalois.ShellFunctionIntegrals.ShellIntegralUnfolding
  intro x n D W f m Φ s a hc _
  obtain ⟨hn, hE, hW, hK⟩ := hc
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  exact ArtinGaloisProofs.ShellIntegralContinuity.shellIntegralUnfolding_main s a hE hW hK

theorem ArtinGalois.ShellFunctionIntegrals.equivariantShellOfSwap_holds : ArtinGalois.ShellFunctionIntegrals.EquivariantShellOfSwap := by
  unfold ArtinGalois.ShellFunctionIntegrals.EquivariantShellOfSwap
  intro h1 h2 h3 h4 h5
  intro hU hS x n D W f m Φ hn hE hW hK s a
  have hc : Ctx D W f m Φ := ⟨hn, hE, hW, hK⟩
  obtain ⟨hfin, hint⟩ := h1 x n D W f m Φ s a hc
  rw [h2 x n D W f m Φ s a hc hint]
  have key : ∀ t : x.K, t ≠ 0 → ShellUnipotentIntegral₂ D W Φ s a t = cc D n m * ShellQuotientIntegral D W Φ s a t ∧
      ‖cc D n m‖ₑ * QtE D W Φ s a t = ENNReal.ofReal (wtR x a) * shellAbsoluteLintegral D W Φ s a t := by
    intro t ht
    obtain ⟨e1, e2⟩ := h3 hU hS x n D W f m Φ s a hc t ht (hfin t ht)
    obtain ⟨e3, e4⟩ := h4 hU hS x n D W f m Φ s a hc t ht
    refine ⟨e1.trans (e4 ?_), e3.symm.trans e2⟩
    rw [e2]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin t ht)
  rw [integral_congr_ae ((ArtinGaloisProofs.ShellIntegralContinuity.ae_ne_zero D).mono fun t ht => (key t ht).1), integral_const_mul]
  change cc D n m * _ = cc D n m * _
  by_cases h0 : cc D n m = 0
  · rw [h0, zero_mul, zero_mul]
  congr 1
  apply h5 x n D W f m Φ s a hc
  have c0 : ‖cc D n m‖ₑ ≠ 0 := enorm_ne_zero.2 h0
  have c1 : ‖cc D n m‖ₑ ≠ ∞ := enorm_ne_top
  have e : ∀ᵐ t ∂D.dx, QtE D W Φ s a t = ‖cc D n m‖ₑ⁻¹ * (ENNReal.ofReal (wtR x a) * shellAbsoluteLintegral D W Φ s a t) :=
    (ArtinGaloisProofs.ShellIntegralContinuity.ae_ne_zero D).mono fun t ht => by
      rw [← (key t ht).2, ← mul_assoc, ENNReal.inv_mul_cancel c0 c1, one_mul]
  rw [lintegral_congr_ae e, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 c0),
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 c0) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hint)
