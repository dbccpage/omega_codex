import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.Statement
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.WhittakerCutoff.RotatedMatrix

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerCutoffIntegralExchange
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜]

open GeneralLinearForms.Proofs₂.UnipotentIntegralContinuityGrowth

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → ArchimedeanWhittakerIntegrals.St_P3 → ArchimedeanWhittakerIntegrals.St_dec → ArchimedeanModels.FunctionalCoefficientsSmooth → ArchimedeanModels.St_wt → ArchimedeanModels.ConvolvedWhittakerFunctionalEquation := by
  intro hch hP3 hdec _ hwt 𝕜 _ _ _ μ l X _ _ R 𝒱 𝔑 ℓ z p p' kL kR hSD hl hS v hv
  have := hSD.1
  have hn : 0 + 2 ≤ 1 + l := by omega
  have hWT := hwt 𝕜 μ (1 + l) X R 𝒱 𝔑 ℓ z p p' kL kR hS v hv
  set W := TwistedWhittakerCoefficient R ℓ z v with hWd
  obtain ⟨M1, C1, h1⟩ := hdec 𝕜 (1 + l) 1 W hWT (0 * dd 𝕜 + 1)
  obtain ⟨M2, C2, h2⟩ := hdec 𝕜 (1 + l) 1 W hWT ((1 + l - 2 - 0) * dd 𝕜 + 1)
  refine ⟨max M1 M2, fun κ hκ hI a => ?_⟩
  have hKD : ∀ k : 𝕜ˣ → ℂ, IsRapidDecayAtZeroAndInfinity k → ∀ a : 𝕜ˣ, IsRapidDecayAtZeroAndInfinity fun t => k (a * t) := fun k hk => ((hch 𝕜).2.2.2.2.2.2.2 k hk).2.2.1
  have L := side μ (W := W) (κ := κ) (γ := fun q : 𝕜 × (Fin 0 → 𝕜) => cj 0 q.1 q.2) (k := fun t => kL (a * t))
    (-(((1 + l : ℕ) : ℝ) - 1) / 2 - 1) hWT.1 hκ (hKD kL hS.kl a) (FirstColumnMatrix₄ 0) (Ac_cont 0)
    (fun q hq => by rw [cj_eq_gm_firstColumnMatrix]; exact gm_val' _ (Ac_all 0 hn q hq).1) (max M1 M2) |C1|
    (fun q x hq => by
      rw [cj_eq_gm_firstColumnMatrix]
      exact bd (le_max_left _ _) h1 (FirstColumnMatrix₄ 0) q hq (Ac_all 0 hn q hq).1 (Ac_all 0 hn q hq).2 (Ac_lq 0 hn q hq) (Ac_norm 0 hn q hq) x _
        (one_le_groupNorm₂ x) (entriesBounded_groupNorm x)) hI
  have Rr := side μ (W := W) (κ := κ) (γ := fun q : 𝕜 × (Fin (1 + l - 2 - 0) → 𝕜) => sg (1 + l) * uj 0 q.1 q.2)
    (k := fun t => kR (eps 𝕜 (1 + l) * a * t))
    (-(((1 + l : ℕ) : ℝ) - 1) / 2 + ((0 : ℕ) : ℝ) - 1) hWT.1 hκ (hKD kR hS.kr _) RotatedMatrix Ap_cont
    (fun q hq => Ap_val hn q hq) (max M1 M2) |C2|
    (fun q x hq => by
      rw [uj_eq_gm_firstRowMatrix, rel 0 hn q hq, mul_assoc]
      exact bd (le_max_right _ _) h2 (RotatedFirstRowMatrix 0) q hq (isUnit_Av_and_prod_diag_eq 0 hn q hq).1 (isUnit_Av_and_prod_diag_eq 0 hn q hq).2 (lq_gm_Av 0 hn q hq) (norm_le_norm_gm_Av 0 hn q hq) _ _
        (one_le_groupNorm₂ x) (bn_sg_mul _ x (entriesBounded_groupNorm x))) hI
  refine ⟨L.1, Rr.1, ?_⟩
  have hm : (fun g => κ g * ∫ q : 𝕜 × (Fin 0 → 𝕜), W (cj 0 q.1 q.2 * g) * uk (fun t => kL (a * t)) q.1 *
        (md q.1 ^ (-(((1 + l : ℕ) : ℝ) - 1) / 2 - 1) : ℝ) ∂(μ.prod (Measure.pi fun _ => μ))) =
      fun g => κ g * ∫ q : 𝕜 × (Fin (1 + l - 2 - 0) → 𝕜), W (sg (1 + l) * uj 0 q.1 q.2 * g) * uk (fun t => kR (eps 𝕜 (1 + l) * a * t)) q.1 *
        (md q.1 ^ (-(((1 + l : ℕ) : ℝ) - 1) / 2 + ((0 : ℕ) : ℝ) - 1) : ℝ) ∂(μ.prod (Measure.pi fun _ => μ)) := by
    funext g
    congr 1
    exact (hP3 𝕜 μ hSD (1 + l) W kL kR hWT hS.kl hS.kr (hS.fe v hv) 0 hn a g).2.2
  have e := L.2
  rw [hm, ← Rr.2] at e
  exact e

end GeneralLinearForms.Proofs₂.WhittakerCutoffIntegralExchange
