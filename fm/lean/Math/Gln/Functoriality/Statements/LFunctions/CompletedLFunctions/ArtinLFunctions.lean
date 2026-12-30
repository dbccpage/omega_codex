import Gln.Functoriality.Statements.Statements.CompletedLFunctions.RootNumberStatements
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.PolePolynomials
import Gln.Functoriality.Statements.LFunctions.CompletedLFunctions.TransfersAdmissibleFields
import Gln.Functoriality.Statements.LFunctions.InducedParameters.LocalFactors
import Gln.Functoriality.Statements.NumberFields.AdmissibleFields.Models
import Gln.Functoriality.SmallRank.LFunctions.GammaFactors.Telescoping
open NumberField IsDedekindDomain Complex Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace CompletedLFunctionTheory.ArtinLFunctionFromModel
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults
open AutomorphicRepresentation (Fam)

theorem meromorphicOrderAt_eq_zero_of_ne_zero₂ {h : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ h x) (hx : h x ≠ 0) : meromorphicOrderAt h x = 0 := by
  rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_zero.2 hx]
  rfl

theorem ne_cod {h : ℂ → ℂ} (hd : Differentiable ℂ h) {z : ℂ} (hz : h z ≠ 0) : ∀ᶠ s in codiscrete ℂ, h s ≠ 0 := by
  have hm : MeromorphicOn h Set.univ := fun s _ => (hd.analyticAt s).meromorphicAt
  refine BaseChangeAndInduction.IsMeromorphicNowhereLocallyZero.ne ⟨hm, fun s => hm.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_univ (Set.mem_univ z)
    (Set.mem_univ s) ?_⟩
  rw [meromorphicOrderAt_eq_zero_of_ne_zero₂ (hd.analyticAt z) hz]
  exact WithTop.zero_ne_top

theorem exp1 {k : Fld} [NumberField k] {φ : TotallyRealAndCMFunctoriality.Fam k} (h : AutomorphicRepComparison.IsTemperedFamily φ) : HasBoundedInfiniteExponents φ 1 := fun t p hp => by
  rw [TransfersAdmissibleFields.isTemperedAtEmbedding_of_isTemperedFamily fI2 h t p hp]
  simp

end CompletedLFunctionTheory.ArtinLFunctionFromModel
namespace CompletedLFunctionTheory
open CharactersWithLocalConditions (Fld)
open CompletedLFunctionResults
open AutomorphicRepresentation (Fam)

theorem artinEveryFieldReduction_holds : ArtinEveryFieldReduction := by
  intro gc ac lk hc uc cc dfc dic ddc gx a ε rec hL F _ _
  obtain ⟨k, _, ⟨σ⟩⟩ := AutomorphicRepComparison.models.1 F
  intro N ρ hρ
  obtain ⟨ρ₀, φ₀, hFL, hAF, hAI, hex, hpar⟩ := gc k F σ N ρ hρ
  obtain ⟨hM, hT⟩ := ac k N ρ₀ φ₀ hFL hAF hAI
  refine ⟨hex, fun φ φ' A hG hD => ?_⟩
  have hp := hpar φ hG
  have hp' := (ddc k F σ N φ φ₀ hp).1 φ' hD
  have hH : Herm φ₀ := (hc k).2.2.2 φ₀ hT
  have hU := uc k φ₀ hH (Or.inr hM)
  obtain ⟨f, g, P, Q, df, dg, dP, dQ, ef, eg, nz, hI, fe⟩ := hM
  have c1 := (cc a ε rec hL k F σ N φ φ₀ hp).1 A ((hI (cOf σ A)).1)
  have c2 := (cc a ε rec hL k F σ N φ φ₀ hp).2 hI hU
  have hE := ArtinLFunctionFromModel.exp1 hT
  have g1 := gx k φ₀ 1
  have hE' := (g1.1 hE).1
  have g2 := gx k (dualF φ₀) 1
  have z1 := (g1.1 hE).2.1
  have z2 := (g2.1 hE').2.1
  have dL := g1.2.2.1
  have dL' := g2.2.2.1
  have L1 : ∀ s : ℂ, 1 ≤ s.re → LI φ₀ s ≠ 0 := fun s hs e => absurd (z1 s e) (not_lt.2 hs)
  have L2 : ∀ s : ℂ, 1 ≤ s.re → LI (dualF φ₀) s ≠ 0 := fun s hs e => absurd (z2 s e) (not_lt.2 hs)
  have hD1 : Differentiable ℂ fun s => P s * LI φ₀ s := dP.mul dL
  have hD2 : Differentiable ℂ fun s => Q s * LI (dualF φ₀) s := dQ.mul dL'
  have two : (1 : ℝ) ≤ (2 : ℂ).re := by norm_num
  have two' : (2 : ℂ) ≠ 1 := by norm_num
  have lam : ∀ (χ : Fam F N) (χ₀ : TotallyRealAndCMFunctoriality.Fam k) (h : ℂ → ℂ) (R : ℂ → ℂ), AutomorphicRepComparison.FamPar σ χ χ₀ → EuI 1 χ₀ R h →
      (∀ s : ℂ, 1 < s.re → R s ≠ 0) → ∀ s : ℂ, 1 < s.re → HasCompletedEulerProduct A χ s (h s / (R s * LI χ₀ s)) := by
    intro χ χ₀ h R hχ eh hR s hs
    obtain ⟨y, hy, e⟩ := eh s hs
    have l := PolePolynomials.lam_of (fun v => (dfc a ε rec hL k F σ A N χ χ₀ hχ v s).1) ((dic k F σ N χ χ₀ hχ).2.2.2 A s).2.1 hy
    rwa [e, mul_div_mul_left _ _ (hR s hs), div_eq_mul_inv]
  refine ⟨c2.1, c1.1, fun ρ' hρ' v Φ s => lk F N ρ ρ' φ A hρ hG hρ' v Φ s,
    fun s => f s / (P s * LI φ₀ s), fun s => g s / (Q s * LI (dualF φ₀) s),
    fun x => ((df.analyticAt x).meromorphicAt).div ((hD1.analyticAt x).meromorphicAt),
    fun x => ((dg.analyticAt x).meromorphicAt).div ((hD2.analyticAt x).meromorphicAt),
    fun s hs => ⟨lam φ φ₀ f P hp ef (fun s hs => (nz s hs.le (fun e => by simp [e] at hs)).2.2.1) s hs,
      lam φ' (dualF φ₀) g Q hp' eg (fun s hs => (nz s hs.le (fun e => by simp [e] at hs)).2.2.2) s hs⟩, ?_, ?_⟩
  · have n1 := ArtinLFunctionFromModel.ne_cod dP (nz 2 two two').2.2.1
    have n2 := ArtinLFunctionFromModel.ne_cod dL (L1 2 two)
    have n3 := ArtinLFunctionFromModel.ne_cod (dQ.comp ((differentiable_const 1).sub differentiable_id)) (z := -1)
      (by norm_num; exact (nz 2 two two').2.2.2)
    have n4 := ArtinLFunctionFromModel.ne_cod (dL'.comp ((differentiable_const 1).sub differentiable_id)) (z := -1)
      (by norm_num; exact L2 2 two)
    filter_upwards [n1, n2, n3, n4] with s h1 h2 h3 h4
    replace h3 : Q (1 - s) ≠ 0 := h3
    replace h4 : LI (dualF φ₀) (1 - s) ≠ 0 := h4
    rw [c1.2, (hI (cOf σ A)).2]
    have e := fe s
    field_simp
    linear_combination e
  · intro s hs hs1
    have hq : P s * LI φ₀ s ≠ 0 := mul_ne_zero (nz s hs hs1).2.2.1 (L1 s hs)
    exact ArtinLFunctionFromModel.meromorphicOrderAt_eq_zero_of_ne_zero₂ ((df.analyticAt s).div (hD1.analyticAt s) hq) (div_ne_zero (nz s hs hs1).1 hq)
end CompletedLFunctionTheory
end
