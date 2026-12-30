import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.FromParts
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.NegativeMorphism
import Gln.AnabelianGeometry.Foundations.Curves.CartierStableForms.ImageStabilization
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.GenericPowerRoots.Finiteness
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorExistence.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullbackSum.Main
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaPullback.TrivialDivisorMain
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaDivisorClass.Main
import Gln.AnabelianGeometry.Foundations.Curves.CartierOperator.Main
import Gln.AnabelianGeometry.Foundations.Curves.DerivationProperties.Main

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def TwoFormFamilyGenericPoint.GenericPointDataExist : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → ∀ E : ℕ,
  ∀ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a →
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ →
    ∃ (D : C.Dv) (D' : C'.Dv) (f' : C'.F) (f : C.F) (Bm : Δ'.FormsWithBoundedPoles (-(p ^ E • D')) →ₗ[Ω] C.F),
      HasThetaPullbackDatum C T π a D ∧ HasThetaPullbackDatum C' T π' a D' ∧ f' ≠ 0 ∧ f ≠ 0 ∧ B.IsDivOf Ω C'.F f' (D₁.1 + p ^ E • D') ∧
      B.IsDivOf Ω C.F f (D₁.2 + p ^ E • D) ∧ TwoFormFamilyDefs.PS p Δ Δ' ks ks' E D D' Bm

section S

variable {p : ℕ} {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

theorem hasThetaPullbackDatum_nsmul₂ (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {a : T.M} {D : C.Dv}
    (hK : HasThetaPullbackDatum C T π a D) : ∀ n : ℕ, 1 ≤ n → HasThetaPullbackDatum C T (fun V => n • π V) a (n • D) := by
  obtain ⟨e₀, c₀, hc₀⟩ := hK
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have e1 : (fun V => (1 : ℕ) • π V) = π := funext fun V => one_smul ℕ _
    rw [e1, one_smul]
    exact ⟨e₀, c₀, hc₀⟩
  | succ m hm ih =>
    obtain ⟨e, c, hv⟩ := ih
    have hmor := morphismAlongMultiple_holds p K k Ω hp hU C hC h T hT π hπ m
    obtain ⟨e'', c'', hv'', -⟩ := thetaPullback_morphism_add p K k Ω hp hU C hC h T hT π hπ _ hmor a D (m • D) e₀ e c₀ c hc₀ hv
    refine ⟨e'', c'', ?_⟩
    have e1 : (fun V => (m + 1) • π V) = π + fun V => m • π V := by
      funext V; simp only [Pi.add_apply]; rw [succ_nsmul']
    rw [e1, succ_nsmul']
    exact hv''

theorem hasThetaPullbackDatum_neg_nsmul (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel) {h : ℕ} {T : ThetaVarietyData K Ω}
    (hT : T.IsThetaVariety p k h) {π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T} (hπ : Mor k C T π) {a : T.M} {D : C.Dv}
    (hK : HasThetaPullbackDatum C T π a D) (n : ℕ) (hn : 1 ≤ n) :
    HasThetaPullbackDatum C T (fun V => (-(n : ℤ)) • π V) a (-(n • D)) := by
  have h1 := thetaPullbackAlongNeg_of_hypotheses thetaPullback_exists thetaPullback_class_holds thetaPullback_morphism_add thetaPullback_const p K k Ω hp hU C hC h T hT _
    (morphismAlongMultiple_holds p K k Ω hp hU C hC h T hT π hπ n) a _ (hasThetaPullbackDatum_nsmul₂ hp hU hC hT hπ hK n hn)
  have e1 : (-fun V => n • π V) = fun V => (-(n : ℤ)) • π V := by
    funext V; simp only [Pi.neg_apply, neg_smul, natCast_zsmul]
  rwa [e1] at h1

theorem iteratedCartierImage_stabilizes (hCa0 : CartierOperatorStatement) (hp : p.Prime) (hU : IsUniversalDomain p K k Ω) {C : Cv K Ω} (hC : C.IsCurveModel)
    (Δ : CoordinateDerivation₂ C) (X : C.Dv) : ∃ c₀ : ℕ, ∀ c ≥ c₀, IteratedCartierImage p Δ c X = StableCartierImage p Δ X := by
  obtain ⟨c₀, hc₀⟩ := cartier_iterate_image_stabilizes hCa0 hp hU C hC Δ X
  refine ⟨c₀, fun c hc => Set.Subset.antisymm (hc₀ c hc) ?_⟩
  intro x hx
  obtain ⟨x', hx', rfl⟩ := hx c
  exact ⟨x', hx', rfl⟩

end S

end PadicSections.G.Mv
