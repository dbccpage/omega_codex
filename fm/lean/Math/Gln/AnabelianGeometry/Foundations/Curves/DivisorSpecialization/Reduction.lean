import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.CurveAutomorphisms

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def CorrespondenceFormsPremises (Q : ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω]
    [Algebra K Ω] [IsScalarTower K k Ω] (C : Cv K Ω) (Δ : CoordinateDerivation₂ C) (C' : Cv K Ω) (Δ' : CoordinateDerivation₂ C')
    (G : Type) [Group G] [Fintype G] (_ρ : G →* (C.F ≃ₐ[Ω] C.F)) (_ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (_ε : G → ℤ) (_A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (_B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0), Prop) : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel → ∀ Δ : CoordinateDerivation₂ C,
  ∀ C' : Cv K Ω, C'.IsCurveModel → ∀ Δ' : CoordinateDerivation₂ C', ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 K k Ω) P →
  IsSepClosed K →
  ∀ (G : Type) [Group G] [Fintype G] (ρ : G →* (C.F ≃ₐ[Ω] C.F)) (ρ' : G →* (C'.F ≃ₐ[Ω] C'.F))
    (ε : G → ℤ), ¬ p ∣ Fintype.card G → (∀ g, ρ g ∈ RationalAutomorphisms k C) → (∀ g, ρ' g ∈ RationalAutomorphisms k C') →
    IsAdmissibleClassFunction p Δ ρ ε →
  ∀ (X : C.Dv) (A : Δ.FormsWithBoundedPoles 0 →ₗ[Ω] Δ'.FormsWithBoundedPoles 0) (B : Δ'.FormsWithBoundedPoles 0 →ₗ[Ω] Δ.FormsWithBoundedPoles 0),
    Cor k C P ρ ρ' ε X → IsPointFieldDegreeZeroDivisor k C P X → IsForwardDifferentialMap k Δ Δ' P X A → IsBackwardDifferentialMap k p Δ Δ' P X B →
    Q p K k Ω C Δ C' Δ' G ρ ρ' ε A B

def CorrespondenceFormsEquivariance : Prop := CorrespondenceFormsPremises fun _p _K _k _Ω _ _ _ _ _ _ _ C Δ C' Δ' G _ _ ρ ρ' _ε A B =>
  (∀ (g : G) (h h₂ : Δ.FormsWithBoundedPoles 0), (h₂ : C.F) = Δ.sh (ρ g) h →
      ((A h₂ : Δ'.FormsWithBoundedPoles 0) : C'.F) = Δ'.sh (ρ' g) (A h)) ∧
    (∀ (g : G) (η η₂ : Δ'.FormsWithBoundedPoles 0), (η₂ : C'.F) = Δ'.sh (ρ' g) η →
      ((B η₂ : Δ.FormsWithBoundedPoles 0) : C.F) = Δ.sh (ρ g) (B η))

def CorrespondenceFormsCharacterPart : Prop := CorrespondenceFormsPremises fun _p _K _k _Ω _ _ _ _ _ _ _ C Δ C' Δ' G _ _ ρ _ρ' ε A B =>
  (∀ h h₂ : Δ.FormsWithBoundedPoles 0, (h₂ : C.F) = Δ.eh ρ ε h → A h₂ = Fintype.card G • A h) ∧
    ∀ η : Δ'.FormsWithBoundedPoles 0, Δ.eh ρ ε (B η) = Fintype.card G • ((B η : Δ.FormsWithBoundedPoles 0) : C.F)

def CorrespondenceFormsPairing : Prop := CorrespondenceFormsPremises fun _p K _k Ω _ _ _ _ _ _ _ C Δ C' Δ' _G _ _ _ρ _ρ' _ε A B =>
  ∀ (D : Ω → Ω) (ks : C.F → Ω) (ks' : C'.F → Ω), DerOn (⊥ : IntermediateField K Ω).toSubfield D →
    Δ.IsKodairaSpencerMap ⊥ D ks → Δ'.IsKodairaSpencerMap ⊥ D ks' →
    ∀ (h : Δ.FormsWithBoundedPoles 0) (η : Δ'.FormsWithBoundedPoles 0), ks' ((A h : C'.F) * η) = -ks ((h : C.F) * (B η : C.F))

theorem divisorSpecialization_of_forms_pairing (hSrE : SrE) (hg : CorrespondenceFormsEquivariance) (he : CorrespondenceFormsCharacterPart) (hh : CorrespondenceFormsPairing) :
    PP := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU C hC Δ C' hC' Δ' P hP hK G _ _ ρ ρ' ε hG hρ hρ' hOd X A B
    hCor hGX hA hB
  obtain ⟨h1, h2⟩ := hSrE p K k Ω hp hU C hC Δ C' hC' Δ' P hP X A B hGX hA hB
  obtain ⟨h3, h4⟩ := hg p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK G ρ ρ' ε hG hρ hρ' hOd X A B
    hCor hGX hA hB
  obtain ⟨h5, h6⟩ := he p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK G ρ ρ' ε hG hρ hρ' hOd X A B
    hCor hGX hA hB
  exact ⟨⟨h1, h2, h3, h4, h5, h6⟩,
    hh p K k Ω hp hU C hC Δ C' hC' Δ' P hP hK G ρ ρ' ε hG hρ hρ' hOd X A B hCor hGX hA hB⟩

end PadicSections.G.Mv
