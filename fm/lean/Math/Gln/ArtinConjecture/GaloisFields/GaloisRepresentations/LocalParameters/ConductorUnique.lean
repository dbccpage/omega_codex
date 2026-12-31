import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.WeilGroupCharacters
import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.EllipticParameterShape
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.InducingCharacterConductor
import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.UnramifiedInduction
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.NormTwist
import Gln.ArtinConjecture.GaloisFields.LocalFields.WeilGroupCharacters.InducedTrivialCharacter
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.TraceCharacter
import Gln.ArtinConjecture.GaloisFields.LocalFields.UnramifiedExtensions.UnramifiedAdditiveCharacter
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligne.WeilCharacterEigenvector
import Gln.ArtinConjecture.GaloisFields.PadicGroups.CompactInduction.EllipticSupercuspidal
set_option autoImplicit false
open Complex
noncomputable section
namespace ArtinGaloisProofs.WeilGroupCharacters

theorem unr_q {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {r : LocalCorrespondence.Rec} (hLLC : LocalCorrespondence.LLC) (hL : LocalCorrespondence.IsLocalLanglandsData a ε r) {x y : LocalCorrespondence.LF}
    (j : LocalCorrespondence.Ext x y) {n : ℕ} (hd : j.deg = n) {ϖ : x.Kˣ} (hϖ : RamanujanSelberg.Unif x.v ϖ) {ϖ' : y.Kˣ}
    (he : (ϖ' : y.K) = j.f ϖ) (hϖ' : RamanujanSelberg.Unif y.v ϖ') : y.q = x.q ^ n := by
  obtain ⟨f, hq, him⟩ := ArtinGaloisProofs.LocalParameterResInd.im_ex j
  have hnat := (hLLC.2.2.2.2.2.2 a ε r hL).2 x y j
  obtain ⟨w', hw'⟩ := (hL.1 y).1 ϖ'
  have hy1 : (1 : ℝ) < y.q := by exact_mod_cast ArtinGaloisProofs.a5e_cond.one_lt_q y
  have hx1 : (1 : ℝ) < x.q := by exact_mod_cast ArtinGaloisProofs.a5e_cond.one_lt_q x
  have hdw' : LocalCorrespondence.LF.deg w' = -1 := by
    have h1 := (hL.1 y).2.1 w'
    rw [hw', ArtinGaloisProofs.l4.norm_unif ϖ' hϖ'] at h1
    exact (zpow_right_injective₀ (by linarith) hy1.ne' h1).symm
  obtain ⟨w, hIm, hdw⟩ := him w'
  have h2 := hnat.1 w' w hIm
  have h3 : j.nm (j.f (ϖ : x.K)) = (ϖ : x.K) ^ j.deg := by
    unfold LocalCorrespondence.Ext.nm LocalCorrespondence.Ext.deg
    letI := j.f.toAlgebra
    exact Algebra.norm_algebraMap (ϖ : x.K)
  have h4 := (hL.1 x).2.1 w
  rw [h2, hw', he, h3, norm_pow, ArtinGaloisProofs.l4.norm_unif ϖ hϖ, hdw, hdw', hd, ← zpow_natCast, ← zpow_mul] at h4
  have h5 := zpow_right_injective₀ (by linarith) hx1.ne' h4
  rw [hq]
  congr 1
  omega

theorem mono_eq {q : ℕ} (hq : 1 < q) {c c' : ℂ} {a b : ℕ} (hc : c ≠ 0)
    (h : ∀ s : ℂ, c * (q : ℂ) ^ (-((a : ℂ) * s)) = c' * ((q : ℂ) ^ (-s)) ^ b) : a = b := by
  have h0 := h 0
  simp only [mul_zero, neg_zero, cpow_zero, mul_one, one_pow] at h0
  have h1 := h 1
  rw [← h0, mul_one] at h1
  have h2 := mul_left_cancel₀ hc h1
  rw [cpow_neg, cpow_natCast, cpow_neg_one, inv_pow] at h2
  have h3 : ((q ^ a : ℕ) : ℂ) = ((q ^ b : ℕ) : ℂ) := by
    push_cast
    exact inv_injective h2
  exact Nat.pow_right_injective hq (by exact_mod_cast h3)

theorem cond_uniq {x : LocalCorrespondence.LF} {n : ℕ} {V : LocalCorrespondence.WD x n} {f g : ℕ} (hf : WeilDeligneDictionary.IsCond V f) (hg : WeilDeligneDictionary.IsCond V g) :
    f = g := by
  obtain ⟨L, hL⟩ := hf.1
  have := (hf.2 L hL).symm.trans (hg.2 L hL)
  exact_mod_cast this

theorem level0 {x : LocalCorrespondence.LF} {D : LocalCorrespondence.Ms x} (h : ArtinGalois.EllipticWhittakerLocal.PsiUnr D.ψ) :
    IsGreatest {d : ℤ | ∀ a : x.K, ‖a‖ ≤ (x.q : ℝ) ^ d → D.ψ a = 1} 0 := by
  refine ⟨fun a ha => h.1 a (by simpa using ha), fun d hd => ?_⟩
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hb, hb1⟩ := h.2
  apply hb1
  apply hd b
  have hx1 : (1 : ℝ) ≤ x.q := by exact_mod_cast (ArtinGaloisProofs.a5e_cond.one_lt_q x).le
  calc ‖b‖ ≤ x.q := hb
    _ = (x.q : ℝ) ^ (1 : ℤ) := (zpow_one _).symm
    _ ≤ (x.q : ℝ) ^ d := zpow_le_zpow_right₀ hx1 (by omega)

end ArtinGaloisProofs.WeilGroupCharacters
