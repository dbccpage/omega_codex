import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.AdeleCorrespondence.PairingIndependence

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CartierCompatibilityAdeles : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0), IsPointFieldDegreeZeroDivisor k C P X → IsBackwardDifferentialMap k p Δ Δ' P X B →
    ∀ η η' : Δ'.FormsWithBoundedPoles 0, (η' : C'.F) = Δ'.CartierOperator p η → ((B η' : Δ.FormsWithBoundedPoles 0) : C.F) = Δ.CartierOperator p (B η)

def FrobeniusCartierPairing : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime), IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ (ξ : C.CurvePlace₂ →₀ C.F) (h : C.F),
    Δ.pr (Finsupp.mapRange (fun x => x ^ p) (zero_pow hp.ne_zero) ξ) h = Δ.pr ξ (Δ.CartierOperator p h) ^ p

def AdeleCorrespondencePow : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (hp : p.Prime), IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  ∀ (X : C.Dv) (ξ : C.CurvePlace₂ →₀ C.F) (ζ : C'.CurvePlace₂ →₀ C'.F), IsPointFieldDegreeZeroDivisor k C P X → IsRationalRepartition k C ξ →
    PhR k p Δ Δ' P X ξ ζ →
    IsRationalRepartition k C (Finsupp.mapRange (fun x => x ^ p) (zero_pow hp.ne_zero) ξ) ∧
      PhR k p Δ Δ' P X (Finsupp.mapRange (fun x => x ^ p) (zero_pow hp.ne_zero) ξ)
        (Finsupp.mapRange (fun x => x ^ p) (zero_pow hp.ne_zero) ζ)

theorem cartierCompatibilityAdeles_of_parts (hCa : CartierOperatorStatement) (hP : SrP) (h3 : RationalPairingsSeparateForms) (he1 : AdeleCorrespondencePow)
    (he2 : FrobeniusCartierPairing) : CartierCompatibilityAdeles := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hPg X B hX hB η η' hη
  haveI := Fact.mk hp
  haveI : CharP K p := hU.1
  haveI : CharP Ω p := charP_of_injective_algebraMap (algebraMap K Ω).injective p
  have hm : Δ.CartierOperator p ((B η : Δ.FormsWithBoundedPoles 0) : C.F) ∈ Δ.FormsWithBoundedPoles 0 := by
    have := (hCa p K k Ω hp hU C hC Δ).2.2.2.2.1 0 ((B η : Δ.FormsWithBoundedPoles 0) : C.F)
    rw [smul_zero] at this
    exact this (B η).2
  have hd : ((B η' : Δ.FormsWithBoundedPoles 0) : C.F) - Δ.CartierOperator p ((B η : Δ.FormsWithBoundedPoles 0) : C.F) ∈ Δ.FormsWithBoundedPoles 0 :=
    Submodule.sub_mem _ (B η').2 hm
  have h0 := h3 p K k Ω hp hU C hC Δ _ hd (fun ξ hξ => by
    obtain ⟨ζ, hζ⟩ := hP p K k Ω hp hU C hC Δ C' hC' Δ' P hPg X ξ hX hξ
    obtain ⟨hxk, hph⟩ := he1 p K k Ω hp hU C hC Δ C' hC' Δ' P hPg X ξ ζ hX hξ hζ
    have e1 : Δ.pr ξ ((B η' : Δ.FormsWithBoundedPoles 0) : C.F) ^ p =
        Δ.pr ξ (Δ.CartierOperator p ((B η : Δ.FormsWithBoundedPoles 0) : C.F)) ^ p := by
      rw [← hB ξ ζ hξ hζ η', hη, ← he2 p K k Ω hp hU C' hC' Δ' ζ _, hB _ _ hxk hph η,
        he2 p K k Ω hp hU C hC Δ ξ _]
    have e2 := frobenius_inj Ω p (by simpa [frobenius_def] using e1)
    rw [adelePairing_sub_right hp hU hC Δ, e2, sub_self])
  exact sub_eq_zero.1 h0

end PadicSections.G.Mv
