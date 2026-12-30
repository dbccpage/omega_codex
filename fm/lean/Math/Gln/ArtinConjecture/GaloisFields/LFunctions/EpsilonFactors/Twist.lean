import Gln.ArtinConjecture.GaloisFields.LFunctions.EpsilonFactors.MonomialForm
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField Complex
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.EpsilonOfTwist
open DworkFamily.St (Fld)

theorem rankinSelbergEpsilon_of {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec} (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) {x : LocalCorrespondence.LF} (D : LocalCorrespondence.Ms x) {m : ℕ}
    (σ : LocalCorrespondence.Irr x m) (hσ : σ.Generic) (hm : 0 < m) {B : ℂ} {F : ℤ} (hB : B ≠ 0)
    (hX : ∀ Φ : x.W, LocalCorrespondence.LF.deg Φ = -1 → ∀ s, (rr x m σ).eps ε Φ D.ψ s = B * ((x.q : ℂ) ^ (-s)) ^ F)
    (N : ℕ) (τ : LocalCorrespondence.Irr x N) (ts : Multiset ℂ) (hmN : m ≤ N) (hτ : τ.Generic) (hc : ts.card = N)
    (hts : ∀ z ∈ ts, z ≠ 0) (hU : ArtinGalois.SliceCentralCharacter.IsUnramifiedWithPowerSums τ (ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.psum ts)) (s : ℂ) :
    ArtinGalois.AutomorphicHeckeAnalysis.FamilyMeanLocalValue.rankinSelbergEpsilon D τ σ s = B ^ N * ts.prod ^ F * ((x.q : ℂ) ^ (-s)) ^ ((N : ℤ) * F) := by
  obtain ⟨Φ₀, hΦ₀⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob x
  obtain ⟨hUnr, htr⟩ := hU a ε rr hL
  obtain ⟨U, hTen⟩ := ArtinGaloisProofs.LocalParameterResInd.exists_isTensor₃ (rr x N τ) (rr x m σ)
  obtain ⟨U', hD⟩ := ArtinGaloisProofs.LocalParameterResInd.dual_ex U
  have hE := ArtinGaloisProofs.UnramifiedTwistGammaFactor.eps_num hL.2.1 D hUnr hTen hΦ₀ ts hc htr (hX Φ₀ hΦ₀)
  have hprod : ts.prod ≠ 0 := Multiset.prod_ne_zero fun h0 => hts 0 h0 rfl
  have hLE := hL.2.2.pair x D N m τ σ U U' Φ₀ hm hτ hσ hTen hD hΦ₀
  have hNF : ArtinGalois.EllipticWhittakerLocal.IsNormalizedLocalFactors x (U.WeilDeligneLFactorInv Φ₀) (U'.WeilDeligneLFactorInv Φ₀) (U.eps ε Φ₀ D.ψ) :=
    ⟨ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U Φ₀, ArtinGaloisProofs.a5_fac.exists_polynomial_eq_inv_lFactor U' Φ₀, B ^ N * ts.prod ^ F, (N : ℤ) * F,
      mul_ne_zero (pow_ne_zero _ hB) (zpow_ne_zero _ hprod), fun s => hE s⟩
  rw [(ArtinGaloisProofs.UnramifiedTwistGammaFactor.eps_gam D hmN hm τ σ hLE hNF).1 s, hE s]

theorem epsilonForm_of_epsilon_eq {k : Fld} [NumberField k] {w : RamanujanSelberg.Pl k} {a : LocalCorrespondence.ArtinMapFamily} {ε : LocalCorrespondence.EpsilonFactorFunction} {rr : LocalCorrespondence.Rec}
    (hL : LocalCorrespondence.IsLocalLanglandsData a ε rr) (D : LocalCorrespondence.Ms (LocalCorrespondence.lf w)) {r : ℕ} (σ : LocalCorrespondence.Irr (LocalCorrespondence.lf w) r) (hσ : σ.Generic) (hr : 0 < r)
    {c₀ : ℂ} {F : ℤ} {u : ℝ} (hc : c₀ ≠ 0)
    (hX : ∀ Φ : (LocalCorrespondence.lf w).W, LocalCorrespondence.LF.deg Φ = -1 → ∀ s, (rr _ r σ).eps ε Φ D.ψ s =
      c₀ * Complex.exp ((u : ℂ) * I) * (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)) ^ F) :
    ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.UnramifiedTwistEpsilonFormula rr D σ c₀ F (-F) u := by
  intro N τ ts hrN hτ hcard hts _ hU s
  rw [rankinSelbergEpsilon_of hL D σ hσ hr (mul_ne_zero hc (Complex.exp_ne_zero _)) hX N τ ts hrN hτ hcard hts hU s,
    mul_pow, ← Complex.exp_nat_mul, ← Complex.cpow_int_mul]
  have h1 : ((((N : ℤ) * F : ℤ) : ℂ) * -s) = (((N : ℤ) * -F : ℤ) : ℂ) * s := by push_cast; ring
  have h2 : (N : ℂ) * ((u : ℂ) * I) = (N : ℂ) * (u : ℂ) * I := by ring
  rw [h1, h2]
  ring

end ArtinGaloisProofs.EpsilonOfTwist

theorem ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.epsTw2_holds : ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.EpsTw2 := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.EpsilonTwistInputs.EpsTw2 ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.EpsTw
  intro hLLC _ hLoc hGen hTrp k _ _ k' L K _ _ hS T r c w D hr
  obtain ⟨b, F, u, hb, H⟩ := ArtinGaloisProofs.EpsilonOfTwist.side hLLC hLoc hGen c w D
  obtain ⟨D', hD'⟩ := hTrp k w D
  obtain ⟨b', F', u', hb', H'⟩ := ArtinGaloisProofs.EpsilonOfTwist.side hLLC hLoc hGen c (ArtinGalois.PW.conjOf w) D'
  refine ⟨⟨b, F, -F, u, fun t S hP a ε rr hL σ hsp => ?_⟩,
    ⟨b', F', -F', u', fun t S hP a ε rr hL σb σ₂ hsp hT => ?_⟩⟩
  · obtain ⟨hg, hX⟩ := H t S hP a ε rr hL r σ hsp
    exact ArtinGaloisProofs.EpsilonOfTwist.epsilonForm_of_epsilon_eq hL D σ hg hr hb hX
  · obtain ⟨hg, hX⟩ := H' t S hP a ε rr hL r σb hsp
    obtain ⟨hg2, heq⟩ := hD' a ε rr hL r σb σ₂ hT
    obtain ⟨Φ', hΦ'⟩ := ArtinGaloisProofs.CyclicAdmissibilityWeights.deg_frob (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w))
    have hq : (LocalCorrespondence.lf (ArtinGalois.PW.conjOf w)).q = (LocalCorrespondence.lf w).q := ArtinGaloisProofs.g1true.absNorm_conjOf w
    refine ArtinGaloisProofs.EpsilonOfTwist.epsilonForm_of_epsilon_eq hL D σ₂ (hg2 hg) hr hb' fun Φ hΦ s => ?_
    rw [heq Φ Φ' hΦ hΦ' s, hX Φ' hΦ' s, hq]
