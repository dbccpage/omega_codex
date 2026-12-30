import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.ScalingStatement
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.FamilyOfTwoForms.Defs

noncomputable section

open Classical

open scoped TensorProduct

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

def TwoFormFamilyProperties.le : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → Lin3 → ∀ E : ℕ,
    TwoFormFamilyDefs.SpG k p h T Δ π ks E → TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E →
  ∀ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a →
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ →
      TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁) ≤ TensorDifferentials Δ' Δ D₁

def TwoFormFamilyProperties.lam : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → Lin3 → ∀ E : ℕ,
    TwoFormFamilyDefs.SpG k p h T Δ π ks E → TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E →
  ∀ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a →
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ →
      ∀ y ∈ T.Λ, TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a + y) (D₁) = TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁)

def TwoFormFamilyProperties.mul : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → Lin3 → ∀ E : ℕ,
    TwoFormFamilyDefs.SpG k p h T Δ π ks E → TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E →
  ∀ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a →
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ →
      ∀ (f : C'.F) (f' : C.F) (E' : C'.Dv × C.Dv), f ≠ 0 → f' ≠ 0 → B.IsDivOf Ω C'.F f E'.1 →
        B.IsDivOf Ω C.F f' E'.2 → ∀ t ∈ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁), (f ⊗ₜ[Ω] f') * t ∈ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁ - E')

def TwoFormFamilyProperties.gal : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → Lin3 → ∀ E : ℕ,
    TwoFormFamilyDefs.SpG k p h T Δ π ks E → TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E →
  ∀ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a →
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ →
      ∀ σ : Ω ≃ₐ[K] Ω, (∀ c ∈ k0 K k Ω, σ c = c) → ∀ t ∈ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁),
        TensorGaloisAction C' C σ t ∈ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (σ • a) ((C'.gs σ D₁.1, C.gs σ D₁.2))

def TwoFormFamilyProperties.ca : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → Lin3 → ∀ E : ℕ,
    TwoFormFamilyDefs.SpG k p h T Δ π ks E → TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E →
  ∀ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a →
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ →
      ∀ t ∈ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (p • a) (p • D₁), C2 p Δ' Δ t ∈ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁)

def TwoFormFamilyProperties.nn : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω] (h : ℕ) (T : ThetaVarietyData K Ω) (C C' : Cv K Ω) (Δ : CoordinateDerivation₂ C) (Δ' : CoordinateDerivation₂ C')
    (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (π' : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (ks : C.F → Ω) (ks' : C'.F → Ω),
    TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' → Hh → Lin3 → ∀ E : ℕ,
    TwoFormFamilyDefs.SpG k p h T Δ π ks E → TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E →
  ∃ (a : T.M) (D₁ : C'.Dv × C.Dv), T.Gen h (k0 K k Ω) a ∧
    K2 T (fun V => (-((p ^ E : ℕ) : ℤ)) • π' V) (fun V => (-((p ^ E : ℕ) : ℤ)) • π V) a D₁ ∧
    ¬ DichotomyFirstCase p Δ' Δ T (TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E) a D₁ ∧
    ¬ StableTensorDifferentials p Δ' Δ D₁ ⊆ TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E (a) (D₁)

theorem TwoFormFamilyProperties.existsScaledTwoFormFamily_of_properties (hSp3 : BicanonicalAuxiliaryA) (hHh : Hh) (hLin3 : Lin3) (hle : TwoFormFamilyProperties.le)
    (hlam : TwoFormFamilyProperties.lam) (hmul : TwoFormFamilyProperties.mul) (hgal : TwoFormFamilyProperties.gal) (hca : TwoFormFamilyProperties.ca)
    (hnn : TwoFormFamilyProperties.nn) : IntegerMultipleMorphismFamily.ExistsScaledTwoFormFamily := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h T hT h8 hCz C hC hNH Δ π hM hO hFi C' hC' hNH' Δ' π' hM' hO' hFi'
    ks ks' hk hk' hOr hPr
  have hH : TwoFormFamilyDefs.Hyp k p h T Δ Δ' π π' ks ks' :=
    ⟨hp, hU, hT, h8, hCz, hC, hNH, hM, hO, hFi, hC', hNH', hM', hO', hFi', hk, hk', hOr, hPr⟩
  obtain ⟨E₀, hE₀⟩ := hSp3 p K k Ω hp hU h T hT h8 hCz C hC hNH Δ π hM hO hFi ks hk
  obtain ⟨E₁, hE₁⟩ := hSp3 p K k Ω hp hU h T hT h8 hCz C' hC' hNH' Δ' π' hM' hO' hFi' ks' hk'
  set E := max E₀ E₁
  have hS : TwoFormFamilyDefs.SpG k p h T Δ π ks E := hE₀ E (le_max_left _ _)
  have hS' : TwoFormFamilyDefs.SpG k p h T Δ' π' ks' E := hE₁ E (le_max_right _ _)
  have hm : (-((p ^ E : ℕ) : ℤ)) ≠ 0 := by
    have : (p ^ E : ℕ) ≠ 0 := pow_ne_zero _ hp.ne_zero
    omega
  refine ⟨_, hm, TwoFormFamilyDefs.U p Δ Δ' T π π' ks ks' E, ?_,
    hnn p K k Ω h T C C' Δ Δ' π π' ks ks' hH hHh hLin3 E hS hS'⟩
  intro a D₁ ha hK
  exact ⟨hle p K k Ω h T C C' Δ Δ' π π' ks ks' hH hHh hLin3 E hS hS' a D₁ ha hK,
    hlam p K k Ω h T C C' Δ Δ' π π' ks ks' hH hHh hLin3 E hS hS' a D₁ ha hK,
    hmul p K k Ω h T C C' Δ Δ' π π' ks ks' hH hHh hLin3 E hS hS' a D₁ ha hK,
    hgal p K k Ω h T C C' Δ Δ' π π' ks ks' hH hHh hLin3 E hS hS' a D₁ ha hK,
    hca p K k Ω h T C C' Δ Δ' π π' ks ks' hH hHh hLin3 E hS hS' a D₁ ha hK⟩

end PadicSections.G.Mv
