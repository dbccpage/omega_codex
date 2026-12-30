import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.ConjugateDivisors

noncomputable section

open Classical

namespace PadicSections.G.PullbackClassMultiple

open PadicSections.G.Mv PadicSections.G.ThetaVarieties

def KcN : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ C : Cv k Ω, C.IsCurveModel →
  ∀ (h : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k h → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π →
  ∀ (n : ℕ) (a : T.M) (D : C.Dv), 1 ≤ n → HasThetaPullbackDatum C T (fun V => n • π V) a D → HasThetaPullbackDatum C T π (n • a) D

theorem thetaPullback_multiples_of_hypotheses (hKta : Kta) (hKtb : Ktb) (hKtc : Ktc) (hKtd : Ktd) (hKtf : Ktf) : KcN := by
  intro p k Ω _ _ _ hp hU C hC h T hT π hπ n a D hn hK
  exact hasThetaPullbackDatum_of_nsmul_morphism hKta hKtb hKtc hKtd hKtf hp hU C hC hT hπ n hn hK

end PadicSections.G.PullbackClassMultiple
