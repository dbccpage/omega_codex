import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.FrobeniusAnnulus.AxSenTate
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.CyclotomicDescent.BinomialCongruences
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology ArtinGalois.FrobeniusAnnulusCircle

namespace ArtinGaloisProofs.theta178
variable {p : ℕ} [hp : Fact p.Prime]

lemma norm_logZ {γ : Γ p} {m : ℕ} (hm : 2 ≤ m) (h : ArtinGalois.CyclotomicTiltDescent.EpsNear m γ) (h' : ¬ ArtinGalois.CyclotomicTiltDescent.EpsNear (m + 1) γ) :
    ‖ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ‖ = ((p : ℝ)⁻¹) ^ m := by
  have hn : ‖(((ArtinGalois.CyclotomicTiltDescent.padicCyclotomicCharacter₄ γ : ℤ_[p]) : ℚ_[p])) - 1‖ = ((p : ℝ)⁻¹) ^ m := by
    rw [← PadicInt.coe_one, ← PadicInt.coe_sub, ← PadicInt.norm_def]
    exact norm_eq_of_mem h h'
  have q1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.out.one_lt.le)
  have hl : ‖logEps γ‖ = ((p : ℝ)⁻¹) ^ m := by
    rw [← hn]
    exact norm_padicLog₄ (hn.le.trans (pow_le_pow_of_le_one (by positivity) q1 hm))
  have h1 : ‖logEps γ‖ ≤ 1 := hl.le.trans (pow_le_one₀ (by positivity) q1)
  have e : ArtinGalois.CyclotomicKernelCohomology.logCyclotomicInt₂ γ = (⟨logEps γ, h1⟩ : ℤ_[p]) := dif_pos h1
  rw [e]
  exact hl

end ArtinGaloisProofs.theta178

theorem ArtinGalois.PadicHodgeTateDualityStatements.theta178C_holds : ArtinGalois.PadicHodgeTateDualityStatements.Theta178C := by
  unfold ArtinGalois.PadicHodgeTateDualityStatements.Theta178C ArtinGalois.CyclotomicTiltDescent.Theta178
  intro p hp γ m c hm hmc h h'
  obtain ⟨M, hM, hpM⟩ := ArtinGaloisProofs.theta178.nat_of_norm (ArtinGaloisProofs.theta178.norm_appr hmc (ArtinGaloisProofs.theta178.norm_logZ hm h h'))
  refine ⟨fun k _ hk => ?_, ?_⟩
  · rw [hM, ArtinGaloisProofs.theta178.choose_pow_mul, if_neg hk]
  · rw [hM, ArtinGaloisProofs.theta178.choose_pow_mul, if_pos dvd_rfl, Nat.div_self (pow_pos hp.out.pos m),
      Nat.choose_one_right]
    exact fun e => hpM ((ZMod.natCast_eq_zero_iff M p).1 e)
