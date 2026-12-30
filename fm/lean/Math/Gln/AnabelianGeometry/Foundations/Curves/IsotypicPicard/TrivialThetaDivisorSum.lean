import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.IsotypicPicard.PrincipalThetaDivisors

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

theorem hasThetaPullbackDatum_zero_of_cl_eq_sum (hKtd : Ktd) (hKtf : Ktf) {p : ℕ} {k Ω : Type} [Field k] [Field Ω] [Algebra k Ω]
    (hp : p.Prime) (hU : IsUniversalDomain p k k Ω) {C' : Cv k Ω} (hC' : C'.IsCurveModel) {h : ℕ} {T₀ T : ThetaVarietyData k Ω}
    (hT₀ : T₀.IsThetaVariety p k h) {r : ℕ} {ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T}
    {pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀} (hPwK : PwK k T₀ T ι pr) {π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T}
    (hM : Mor k C' T π') (hMw : ∀ t, Mor k C' T₀ (fun V => pr t (π' V - π' C'.inf)))
    (a : Fin (r + 1) → T₀.M) (hK : ∀ t, HasThetaPullbackDatum C' T₀ (fun V => pr t (π' V - π' C'.inf)) (a t) 0)
    (A : T.M) (hA : ZarhinThetaJacobians.cl T A = ∑ t, ι t (ZarhinThetaJacobians.cl T₀ (a t))) : HasThetaPullbackDatum C' T π' A 0 := by
  obtain ⟨hMt, himp⟩ := hPwK.1 C' π' a A (fun _ => 0) hC' hM hA
  have h1 : ∀ t, HasThetaPullbackDatum C' T₀ (pr t ∘ π') (a t) 0 := by
    intro t
    refine hasThetaPullbackDatum_of_sub_const hKtd hKtf hp hU hC' hT₀ (hMw t) (hMt t) ?_ (a t) 0 (hK t)
    intro V V'
    simp only [Function.comp_apply, map_sub]
    abel
  have h2 := himp h1
  simpa using h2

end PadicSections.G.Mv
