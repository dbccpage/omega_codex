import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PolarDivisors.Existence

noncomputable section

open Classical

namespace PadicSections
namespace G
namespace PolarDivisorOfPullback

open PadicSections.B PadicSections.G.ZarhinThetaJacobians PadicSections.G.PolarDivisorUniqueness PadicSections.G.PolarDivisorExistence

def PolarDegreePullback : Prop :=
  ∀ (k Ω : Type) [Field k] [IsAlgClosed k] [Field Ω] [Algebra k Ω] (E E' : IntermediateField k Ω)
    (hE : E ≤ E') (ι : Type) [Finite ι] (a : ι → E), IsFunField k E → IsFunField k E' → a ≠ 0 →
    ∀ (D : HDiv k E) (D' : HDiv k E'), IsPolarDivisorOfFamily E a D →
      IsPolarDivisorOfFamily E' (fun i => IntermediateField.inclusion hE (a i)) D' →
        D'.deg = (IntermediateField.relfinrank E E' : ℤ) * D.deg

theorem Pj_of_polarDegreePullback (hP : PolarDegreePullback) : PolarDivisorStatement := by
  intro k Ω _ _ _ _ E E' hE ι _ a hEF hE'F ha
  have base := PadicSections.V.CBaseT_base k E hEF
  have hu := base.2.1
  have hdiv := base.2.2.1
  have hL := base.2.2.2.1
  have hd1 := base.2.2.2.2.2.1
  have hprin := PadicSections.K.deg_principal_eq_zero k E hEF
  obtain ⟨D, hD⟩ := exist hu hdiv a ha
  refine ⟨D, ⟨hD, fun D₁ h₁ => uniq hu h₁ hD⟩, nonneg hu hdiv hprin a ha hD,
    const hu hdiv hprin hd1 hL a hD, ?_, ?_, ?_⟩
  · intro c hc D₁ h₁
    obtain ⟨Dc, hDc⟩ := hdiv c hc
    have e : D₁ = D - Dc := uniq hu h₁ (scale hD hDc)
    have h2 : Dc.deg = 0 := hprin Dc ⟨c, hc, hDc⟩
    have h3 : (D - Dc).deg = D.deg - Dc.deg := (degHom k E).map_sub D Dc
    rw [e]; change (D - Dc).deg = D.deg; omega
  · intro ι' _ b D₂ h₂
    exact mul hD h₂
  · intro D' h'
    exact hP k Ω E E' hE ι a hEF hE'F ha D D' hD h'
