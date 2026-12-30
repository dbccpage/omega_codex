import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CoverPairing.Part02
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.Part01
import Gln.AnabelianGeometry.Foundations.Curves.ExactForms.LaurentExpansion
import Gln.AnabelianGeometry.Foundations.FunctionFields.Places.Discrete
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.AlgebraicBaseChange
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.Part18

noncomputable section
open Classical
namespace PadicSections.G.Mv
open PadicSections.G.ThetaVarieties

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem tameCoverForms_lemma1 {C Cm : Cv k Ω} {G : Type} [Group G] (j : C.F →ₐ[Ω] Cm.F)
    (ρ : G →* (Cm.F ≃ₐ[Ω] Cm.F)) (hCov : Cov C Cm j ρ) {D : C.Dv} {D' : Cm.Dv} (hPu : ZarhinThetaJacobians.IsDivisorPullback₂ j D D')
    {q : C.F} (hq : j q ∈ B.LSp D') : q ∈ B.LSp D := by
  rw [PadicSections.G.mem_riemannRochSpace_iff_inL₃] at hq ⊢
  intro V t ht
  obtain ⟨W, hW⟩ := CoverPairingPart02.overPl j V
  have hund := CoverPairingPart02.und_eq j V W hW
  have hu : B.IsUnif W (j t) := hCov.2.1 W t (hund ▸ ht)
  have ht0 : t ≠ 0 := fun h0 => B.Voc_unif_ne_zero V ht (by rw [h0, map_zero])
  have h1 := hPu W V t (j t) hW ht hu
  have h2 := hq W (j t) hu
  have hg0 : t ^ (-(D V)) ≠ 0 := zpow_ne_zero _ ht0
  have key : W.1.valuation (j q) ≤ W.1.valuation (j (t ^ (-(D V)))) := by
    rw [map_zpow₀, map_zpow₀, zpow_neg, h1, ← zpow_neg]
    exact h2
  have := (ValuationComparison₂.le_iff (j : C.F →+* Cm.F) V.1 W.1 hW q (t ^ (-(D V))) hg0).2 key
  rwa [map_zpow₀] at this

end PadicSections.G.Mv
