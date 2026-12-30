import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.Uniqueness
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.EquivariantJacobianMaps.InducedAutomorphism
import Gln.AnabelianGeometry.Foundations.Curves.NoInvolution.AntiInvarianceStatement

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

namespace CurveInvolutionConjugation

variable {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]

theorem conj {C : Cv k Ω} {T T₀ : ThetaVarietyData k Ω} {r : ℕ} (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀)
    (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (hPw : ∀ y, ∑ i, ι i (pr i y) = y)
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (u : ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (γ' : C.F ≃ₐ[Ω] C.F)
    (hH : ∀ (t : Fin (r + 1)) (V V' : C.CurvePlace₂) (X : T₀.M), pr t (π V - π V') = ZarhinThetaJacobians.cl T₀ X →
      pr t (π (B.HPlace.push (ka γ') V) - π (B.HPlace.push (ka γ') V')) = u (ZarhinThetaJacobians.cl T₀ X))
    (γ : C.F ≃ₐ[Ω] C.F) (N : ℕ) (c : ZarhinThetaJacobians.ThetaQuotientGroup T)
    (hc : ∀ V, N • (π V + π (B.HPlace.push (ka γ) V)) = c) :
    ∃ c'' : ZarhinThetaJacobians.ThetaQuotientGroup T, ∀ V, N • (π V + π (B.HPlace.push (ka (γ' * γ * γ'⁻¹)) V)) = c'' := by
  have hstep : ∀ (t : Fin (r + 1)) (A₁ B₁ : C.CurvePlace₂), pr t (π (B.HPlace.push (ka γ') A₁) -
      π (B.HPlace.push (ka γ') B₁)) = u (pr t (π A₁ - π B₁)) := by
    intro t A₁ B₁
    obtain ⟨X, hX⟩ := QuotientAddGroup.mk_surjective (pr t (π A₁ - π B₁))
    have := hH t A₁ B₁ X hX.symm
    rw [this]
    change u (QuotientAddGroup.mk X) = _
    rw [hX]
  set F : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T := fun V => N • (π V + π (B.HPlace.push (ka (γ' * γ * γ'⁻¹)) V)) with hF
  have hFV : ∀ V, F V = N • (π (B.HPlace.push (ka γ') (B.HPlace.push (ka γ'⁻¹) V)) +
      π (B.HPlace.push (ka γ') (B.HPlace.push (ka γ) (B.HPlace.push (ka γ'⁻¹) V)))) := by
    intro V
    simp only [hF]
    rw [CurveAutomorphismUniqueness.push_mul, CurveAutomorphismUniqueness.push_mul, place_push_push_inv₂]
  refine ⟨F C.inf, fun V => ?_⟩
  change F V = F C.inf
  rw [← sub_eq_zero, ← hPw (F V - F C.inf)]
  apply Finset.sum_eq_zero
  intro t _
  rw [hFV V, hFV C.inf]
  set W := B.HPlace.push (ka γ'⁻¹) V
  set W₀ := B.HPlace.push (ka γ'⁻¹) C.inf
  have e : N • (π (B.HPlace.push (ka γ') W) + π (B.HPlace.push (ka γ') (B.HPlace.push (ka γ) W))) -
      N • (π (B.HPlace.push (ka γ') W₀) + π (B.HPlace.push (ka γ') (B.HPlace.push (ka γ) W₀))) =
      N • ((π (B.HPlace.push (ka γ') W) - π (B.HPlace.push (ka γ') W₀)) +
        (π (B.HPlace.push (ka γ') (B.HPlace.push (ka γ) W)) -
          π (B.HPlace.push (ka γ') (B.HPlace.push (ka γ) W₀)))) := by
    rw [← smul_sub]; congr 1; abel
  rw [e, map_nsmul, map_add, hstep, hstep, ← map_add, ← map_nsmul, ← map_add, ← map_nsmul]
  have e2 : N • ((π W - π W₀) + (π (B.HPlace.push (ka γ) W) - π (B.HPlace.push (ka γ) W₀))) =
      N • (π W + π (B.HPlace.push (ka γ) W)) - N • (π W₀ + π (B.HPlace.push (ka γ) W₀)) := by
    rw [← smul_sub]; congr 1; abel
  rw [e2, hc, hc, sub_self, map_zero, map_zero, map_zero]

def InvolutionOfConstantSum : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω →
  ∀ C : Cv k Ω, C.IsCurveModel → C.IsCurveModelWithThetaCharacteristic → ∀ (h : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k h →
  ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π → I1 k C T π → ∀ (N : ℕ) (c : ZarhinThetaJacobians.ThetaQuotientGroup T), N ≠ 0 →
    (∀ V : C.CurvePlace₂, ∃ V' : C.CurvePlace₂, N • (π V + π V') = c) →
    ∃ γ ∈ RationalAutomorphisms k C, ∀ V : C.CurvePlace₂, N • (π V + π (B.HPlace.push (ka γ) V)) = c

end CurveInvolutionConjugation

end PadicSections.G.Mv
