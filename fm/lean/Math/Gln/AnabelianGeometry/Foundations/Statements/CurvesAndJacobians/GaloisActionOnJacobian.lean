import Mathlib
import Gln.AnabelianGeometry.Foundations.Statements.CurvesAndJacobians.BicanonicalFunctionals
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaStatements.Part05

noncomputable section

open Classical

namespace PadicSections.G.Mv

open PadicSections.G.ThetaVarieties

section X

variable {K k Ω : Type} [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
  [IsScalarTower K k Ω]

def act (T : ThetaVarietyData K Ω) (σ : Ω ≃ₐ[K] Ω) (x : ZarhinThetaJacobians.ThetaQuotientGroup T) : ZarhinThetaJacobians.ThetaQuotientGroup T := ZarhinThetaJacobians.cl T (σ • Quotient.out x)

def Fix (F₁ : IntermediateField K Ω) (σ : Ω ≃ₐ[K] Ω) : Prop := ∀ a ∈ F₁, σ a = a

variable (k) in
def Lc (T : ThetaVarietyData K Ω) (x : T.M) : Set (ZarhinThetaJacobians.ThetaQuotientGroup T) :=
  {y | ∃ s : Sp Ω, s.IsSpecializationOver (k0 K k Ω) ∧ y = ZarhinThetaJacobians.cl T (T.red s x)}

variable (k) in
def IsZeroSetOfSections (T : ThetaVarietyData K Ω) (W : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)) : Prop :=
  ∃ 𝓕 : Set (T.M → Ω), (∀ f ∈ 𝓕, ∃ (n : ℕ) (A : T.M), 2 ≤ n ∧ T.IsFixedOverSubfield (k0 K k Ω) A ∧
    f ∈ T.Sec (k0 K k Ω) n A) ∧ W = {y | ∀ f ∈ 𝓕, f (Quotient.out y) = 0}

def Sbw {T : ThetaVarietyData K Ω} (W : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)) : Set (ZarhinThetaJacobians.ThetaQuotientGroup T) := {t | ∀ y, y + t ∈ W ↔ y ∈ W}

def cv {l : ℕ} [Fact l.Prime] {T₀ T : ThetaVarietyData K Ω} {n : Type} [Fintype n] {r : ℕ}
    (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (c : Fin (r + 1) → ℤ_[l])
    (v : n → ℚ_[l]) : ZarhinThetaJacobians.ThetaQuotientGroup T :=
  ∑ i, ι i (ι₀ ((c i : ℚ_[l]) • v))

variable (k) in
def Pw (T₀ T : ThetaVarietyData K Ω) {r : ℕ} (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) : Prop :=
  (∀ i, ZarhinThetaJacobians.IsHeightPairingAdjoint k (ι i) (pr i)) ∧ (∀ i j x, pr i (ι j x) = if i = j then x else 0) ∧
    ∀ y, ∑ i, ι i (pr i y) = y

variable (k) in
def PwK (T₀ T : ThetaVarietyData K Ω) {r : ℕ} (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) : Prop :=
  (∀ (C : Cv K Ω) (π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (a : Fin (r + 1) → T₀.M) (A : T.M) (D : Fin (r + 1) → C.Dv),
    C.IsCurveModel → Mor k C T π → ZarhinThetaJacobians.cl T A = ∑ i, ι i (ZarhinThetaJacobians.cl T₀ (a i)) →
    (∀ i, Mor k C T₀ (pr i ∘ π)) ∧ ((∀ i, HasThetaPullbackDatum C T₀ (pr i ∘ π) (a i) (D i)) → HasThetaPullbackDatum C T π A (∑ i, D i))) ∧
  ∀ (C : Cv K Ω) (π : Fin (r + 1) → C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T₀), C.IsCurveModel → (∀ i, Mor k C T₀ (π i)) →
    Mor k C T (fun V => ∑ i, ι i (π i V))

variable (k) in
def Dns {l : ℕ} [Fact l.Prime] (T₀ T : ThetaVarietyData K Ω) {n : Type} [Fintype n] {r : ℕ}
    (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T₀ →+ ZarhinThetaJacobians.ThetaQuotientGroup T) (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T₀) (c : Fin (r + 1) → ℤ_[l]) :
    Prop :=
  ∀ m ≥ 2, ∀ f ∈ T.Sec (k0 K k Ω) m 0, f ≠ 0 → ∃ τ : Finset (n → ℤ_[l]), 0 ∉ τ ∧
    ∀ v : n → ℚ_[l], (∀ t ∈ τ, 1 < ‖(fun i => (t i : ℚ_[l])) ⬝ᵥ v‖) →
      ∀ X : T.M, ZarhinThetaJacobians.cl T X = cv ι ι₀ c v → f X ≠ 0

end X

def JacobianGaloisActionStatementA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (σ : Ω ≃ₐ[K] Ω) (s s' : Sp Ω), s.IsSpecializationOver (k0 K k Ω) → (∀ a b : Ω, s'.SpecializesTo₂ (σ a) (σ b) ↔ s.SpecializesTo₂ a b) →
    ∀ X : T.M, T.red s' (σ • X) - σ • T.red s X ∈ T.Λ

def JacobianGaloisAuxiliaryA : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (h' : ℕ) (T' : ThetaVarietyData K Ω), T'.IsThetaVariety p k h' →
  ∀ (r : ℕ) (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M), ZarhinThetaJacobians.PointsGenerateAfterReduction k T E z →
  ∀ u ∈ ZarhinThetaJacobians.Hom k T T', ∃ F₁ : IntermediateField K Ω, F₁.FG ∧
    ∀ σ : Ω ≃ₐ[K] Ω, Fix F₁ σ → ∀ x, u (act T σ x) = act T' σ (u x)

def JacobianGaloisAuxiliaryB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) → ∀ F₁ : IntermediateField K Ω, F₁.FG →
    {x : ZarhinThetaJacobians.ThetaQuotientGroup T | (∃ m : ℕ, ¬ p ∣ m ∧ m • x = 0) ∧ ∀ σ : Ω ≃ₐ[K] Ω, Fix F₁ σ → act T σ x = x}.Finite

def Noa : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ W : Set (ZarhinThetaJacobians.ThetaQuotientGroup T), IsZeroSetOfSections k T W → ∃ t : Finset T.M, W = ⋃ x ∈ t, Lc k T x

def Nob : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ x : T.M, IsZeroSetOfSections k T (Lc k T x)

def Noc : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ x y : T.M, ZarhinThetaJacobians.cl T y ∈ Lc k T x → Lc k T y ⊆ Lc k T x ∧
    (Lc k T y = Lc k T x ∨
      Algebra.trdeg (k0 K k Ω) (IntermediateField.adjoin (k0 K k Ω) (T.fl y : Set Ω)) <
        Algebra.trdeg (k0 K k Ω) (IntermediateField.adjoin (k0 K k Ω) (T.fl x : Set Ω)))

def Nod : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ x y : T.M, Lc k T y = Lc k T x → ∃ σ : Ω ≃ₐ[K] Ω, Fix (k0 K k Ω) σ ∧ σ • x - y ∈ T.Λ

def Noe : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ W : Set (ZarhinThetaJacobians.ThetaQuotientGroup T), IsZeroSetOfSections k T W → IsZeroSetOfSections k T (Sbw W)

def Nof : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ x : T.M, ∃ F₁ ≤ (k0 K k Ω), F₁.FG ∧ ∀ σ : Ω ≃ₐ[K] Ω, Fix F₁ σ → ∀ y ∈ Lc k T x, act T σ y ∈ Lc k T x

def JacobianGaloisConjunction : Prop := Noa ∧ Nob ∧ Noc ∧ Nod ∧ Noe ∧ Nof

def TorsionCosetCoverProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ (r : ℕ) (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M), ZarhinThetaJacobians.PointsGenerateAfterReduction k T E z →
  ∀ W : Set (ZarhinThetaJacobians.ThetaQuotientGroup T), IsZeroSetOfSections k T W → W ≠ Set.univ →
    ∃ (m : ℕ) (t : Fin m → ZarhinThetaJacobians.ThetaQuotientGroup T) (x : Fin m → T.M), (∀ i, Lc k T (x i) ≠ Set.univ) ∧
      ∀ y ∈ W ∩ (ι₀.range : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)), ∃ i, y - t i ∈ Sbw (Lc k T (x i))

def EndomorphismIdempotentProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ (r : ℕ) (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M), ZarhinThetaJacobians.PointsGenerateAfterReduction k T E z →
  ∀ F₁ ≤ (k0 K k Ω), F₁.FG → ∀ W : Submodule ℚ_[l] (n → ℚ_[l]),
    (∀ (σ : Ω ≃ₐ[K] Ω) (g : Matrix n n ℚ_[l]), Fix F₁ σ → ZarhinThetaJacobians.GlS ι₀ σ g → W.map (Matrix.toLin' g) ≤ W) →
    ∃ e ∈ Submodule.span ℚ_[l] (ZarhinThetaJacobians.MatricesOfMapsWithAdjoint k ι₀ ι₀), e * e = e ∧ LinearMap.range (Matrix.toLin' e) = W

def JacobianGaloisAuxiliaryC : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ (r : ℕ) (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M), ZarhinThetaJacobians.PointsGenerateAfterReduction k T E z →
  ∀ F₁ ≤ (k0 K k Ω), F₁.FG → ∀ S : AddSubgroup (ZarhinThetaJacobians.ThetaQuotientGroup T), S ≤ ι₀.range →
    (∀ σ : Ω ≃ₐ[K] Ω, Fix F₁ σ → ∀ x ∈ S, act T σ x ∈ S) →
    ∀ F₂ : IntermediateField K Ω, F₂.FG → ∃ t : Finset (ZarhinThetaJacobians.ThetaQuotientGroup T), ∀ x ∈ ι₀.range,
      (∀ σ : Ω ≃ₐ[K] Ω, Fix (F₁ ⊔ F₂) σ → act T σ x - x ∈ S) → ∃ y ∈ t, x - y ∈ S

def AnnihilatorProperty : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ (r : ℕ) (E : Fin r → IntermediateField k Ω) (z : Fin r → T.M), ZarhinThetaJacobians.PointsGenerateAfterReduction k T E z →
  ∀ S : AddSubgroup (ZarhinThetaJacobians.ThetaQuotientGroup T), IsZeroSetOfSections k T (S : Set (ZarhinThetaJacobians.ThetaQuotientGroup T)) → S ≠ ⊤ →
    ∃ a ∈ ZarhinThetaJacobians.Hom k T T, a ≠ 0 ∧ ∀ x ∈ S, x ∈ ι₀.range → a x = 0

def JacobianGaloisAuxiliaryD : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C : Cv K Ω, C.IsCurveModel → ∀ π : C.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C T π → ∀ l : ℕ, ¬ p ∣ l → 2 ≤ l →
    (∀ (a : T.M) (j : ℕ), l ^ j • a ∈ T.Λ → HasThetaPullbackDatum C T π a 0) → ∀ V V' : C.CurvePlace₂, π V = π V'

def SwH : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ C' : Cv K Ω, C'.IsCurveModel →
  ∀ (T' : ThetaVarietyData K Ω) (Φ : C'.Frm) (d : C'.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ)
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)), C'.IsJacobianData (k0 K k Ω) T' Φ d η i' →
  T'.IsThetaVariety p k C'.g → ∀ π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C' T π →
    ∃ v ∈ ZarhinThetaJacobians.Hom k T T', ∀ (a : T.M) (X' : T'.M),
      v (ZarhinThetaJacobians.cl T a) = ZarhinThetaJacobians.cl T' X' ↔ HasThetaPullbackDatum C' T π a (i' X' : C'.Dv)

def JacobianGaloisAuxiliaryE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ C' : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
  ∀ (T₀ : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T₀.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T₀ Φ d η i →
  ∀ (T₀' : ThetaVarietyData K Ω) (Φ' : C'.Frm) (d' : C'.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ)
    (i' : T₀'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)), C'.IsJacobianData (k0 K k Ω) T₀' Φ' d' η' i' →
  T₀.IsThetaVariety p k C.g → T₀'.IsThetaVariety p k C'.g → ∀ v ∈ ZarhinThetaJacobians.Hom k T₀ T₀',
    ∃ n : ℤ, n ≠ 0 ∧ ∃ π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T₀, Mor k C' T₀ π ∧ π C'.inf = 0 ∧
      ∀ (a : T₀.M) (X' : T₀'.M), n • v (ZarhinThetaJacobians.cl T₀ a) = ZarhinThetaJacobians.cl T₀' X' ↔ HasThetaPullbackDatum C' T₀ π a (i' X' : C'.Dv)

def FunctionFieldRiemannHurwitz : Prop :=
  ∀ (k F E : Type) [Field k] [Field F] [Field E] [Algebra k F] [Algebra k E], IsAlgClosed k →
    B.IsFunField k F → B.IsFunField k E → ∀ (a : F →ₐ[k] E) (g g' : ℕ), B.IsGenus k F g →
    B.IsGenus k E g' → 1 ≤ g →
    ((@Field.finSepDegree F E _ _ a.toRingHom.toAlgebra : ℕ) : ℤ) * ((g : ℤ) - 1) ≤ (g' : ℤ) - 1

def AuF : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModelWithThetaCharacteristic → Jac → 2 ≤ C.g →
    (RationalAutomorphisms k C).Finite

def JacobianGaloisAuxiliaryF : Prop :=
  ∀ (p : ℕ) (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω], p.Prime → IsUniversalDomain p k k Ω → ∀ (h : ℕ) (T : ThetaVarietyData k Ω), T.IsThetaVariety p k h → ∀ C' : Cv k Ω, C'.IsCurveModel →
  ∀ π : C'.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T, Mor k C' T π → ∀ P : C'.CurvePlace₂, C'.IsGenericPointOver (k0 k k Ω) P →
  (∀ (C₂ : Cv k Ω) (j : C₂.F →ₐ[Ω] C'.F) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T) (m : ℤ), C₂.IsCurveModelWithThetaCharacteristic → CommutesWithGaloisLifts k C₂ C' j →
    Mor k C₂ T π₂ → m ≠ 0 → (∀ V, m • π V = π₂ (und j V)) → 2 ≤ C₂.g) →
  (∃ V V' : C'.CurvePlace₂, π V ≠ π V') →
  ∃ n₀ : ℤ, n₀ ≠ 0 ∧ ∃ (C₂ : Cv k Ω) (j : C₂.F →ₐ[Ω] C'.F) (π₂ : C₂.CurvePlace₂ → ZarhinThetaJacobians.ThetaQuotientGroup T),
    C₂.IsCurveModelWithThetaCharacteristic ∧ CommutesWithGaloisLifts k C₂ C' j ∧ Mor k C₂ T π₂ ∧ (∀ V, n₀ • π V = π₂ (und j V)) ∧ I1 k C₂ T π₂ ∧
    ∀ γ ∈ RationalAutomorphisms k C', ∀ ρr : ZarhinThetaJacobians.ThetaQuotientGroup T ≃+ ZarhinThetaJacobians.ThetaQuotientGroup T,
      (∀ V V' : C'.CurvePlace₂, π (B.HPlace.push (ka γ) V) - π (B.HPlace.push (ka γ) V') = ρr (π V - π V')) →
      ∀ x : C'.F, γ x ∈ j.range ↔ x ∈ j.range

def JacobianGaloisActionStatementB : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ C : Cv K Ω, C.IsCurveModel →
  ∀ C₁ : Cv K Ω, C₁.IsCurveModel →
  ∀ (T : ThetaVarietyData K Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 K k Ω) T Φ d η i →
  ∀ (T₁ : ThetaVarietyData K Ω) (Φ₁ : C₁.Frm) (d₁ : C₁.Dv → Ω) (η₁ : ↥(B.DegreeZeroDivisors Ω C₁.F) →+ Additive Ωˣ)
    (i₁ : T₁.M ≃+ ↥(B.DegreeZeroDivisors Ω C₁.F)), C₁.IsJacobianData (k0 K k Ω) T₁ Φ₁ d₁ η₁ i₁ →
  T.IsThetaVariety p k C.g → T₁.IsThetaVariety p k C₁.g → ∀ j : C.F →ₐ[Ω] C₁.F, CommutesWithGaloisLifts k C C₁ j →
  ∃ pu ∈ ZarhinThetaJacobians.Hom k T T₁, ∃ ph ∈ ZarhinThetaJacobians.Hom k T₁ T,
    (∀ (X : T.M) (X₁ : T₁.M), ZarhinThetaJacobians.IsDivisorPullback₂ j (i X : C.Dv) (i₁ X₁ : C₁.Dv) → pu (ZarhinThetaJacobians.cl T X) = ZarhinThetaJacobians.cl T₁ X₁) ∧
    (∀ (X : T.M) (X₁ : T₁.M), ZarhinThetaJacobians.IsDivisorPushforward j (i₁ X₁ : C₁.Dv) (i X : C.Dv) → ph (ZarhinThetaJacobians.cl T₁ X₁) = ZarhinThetaJacobians.cl T X) ∧
    ∀ (m : ℕ) (A₁ : T₁.M) (A B : T.M) (B₁ : T₁.M), ¬ p ∣ m → A₁ ∈ T₁.TorsionPreimageSubgroup m → B ∈ T.TorsionPreimageSubgroup m →
      ph (ZarhinThetaJacobians.cl T₁ A₁) = ZarhinThetaJacobians.cl T A → pu (ZarhinThetaJacobians.cl T B) = ZarhinThetaJacobians.cl T₁ B₁ → T.ee m A B = T₁.ee m A₁ B₁

def PwE : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (q : ℕ) (E : Fin q → IntermediateField k Ω) (z : Fin q → T.M), ZarhinThetaJacobians.PointsGenerateAfterReduction k T E z →
    T8 (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) p h (k0 k k Ω) → TorsionZeroCountBound (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) p h (k0 k k Ω) →
  ∀ r : ℕ, ∃ (T' : ThetaVarietyData K Ω) (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T') (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T' →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (q' : ℕ) (E' : Fin q' → IntermediateField k Ω) (z' : Fin q' → T'.M),
    T'.IsThetaVariety p k ((r + 1) * h) ∧ ZarhinThetaJacobians.PointsGenerateAfterReduction k T' E' z' ∧ Pw k T T' ι pr ∧
    T8 (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T') p ((r + 1) * h) (k0 k k Ω) ∧ TorsionZeroCountBound (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T') p ((r + 1) * h) (k0 k k Ω) ∧
    PwK k (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T) (ThetaDataBaseChange.thetaDataAlgebraicBaseChange k T') ι pr

def Gdn : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → ∀ (h : ℕ) (T : ThetaVarietyData K Ω), T.IsThetaVariety p k h →
  ∀ (h' : ℕ) (T' : ThetaVarietyData K Ω), T'.IsThetaVariety p k h' → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ (q : ℕ) (E : Fin q → IntermediateField k Ω) (z : Fin q → T.M), ZarhinThetaJacobians.PointsGenerateAfterReduction k T E z →
  ∀ (q' : ℕ) (E' : Fin q' → IntermediateField k Ω) (z' : Fin q' → T'.M), ZarhinThetaJacobians.PointsGenerateAfterReduction k T' E' z' →
  ∀ (r : ℕ) (ι : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T') (pr : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T' →+ ZarhinThetaJacobians.ThetaQuotientGroup T),
    Pw k T T' ι pr → ∀ c : Fin (r + 1) → ℤ_[l], LinearIndependent ℤ c → Dns k T T' ι ι₀ c

def JacobianHomomorphismExistence : Prop :=
  ∀ (p : ℕ) (K k Ω : Type) [Field K] [Field k] [Field Ω] [Algebra K k] [Algebra k Ω] [Algebra K Ω]
    [IsScalarTower K k Ω], p.Prime → IsUniversalDomain p K k Ω → IsUniversalDomain p k k Ω → (∃ s : Finset K, Subfield.closure (s : Set K) = ⊤) →
  ∀ C C' : Cv k Ω, C.IsCurveModelWithThetaCharacteristic → C'.IsCurveModelWithThetaCharacteristic →
  ∀ (T : ThetaVarietyData k Ω) (Φ : C.Frm) (d : C.Dv → Ω) (η : ↥(B.DegreeZeroDivisors Ω C.F) →+ Additive Ωˣ)
    (i : T.M ≃+ ↥(B.DegreeZeroDivisors Ω C.F)), C.IsJacobianData (k0 k k Ω) T Φ d η i →
  T.IsThetaVariety p k C.g →
  ∀ (T' : ThetaVarietyData k Ω) (Φ' : C'.Frm) (d' : C'.Dv → Ω) (η' : ↥(B.DegreeZeroDivisors Ω C'.F) →+ Additive Ωˣ)
    (i' : T'.M ≃+ ↥(B.DegreeZeroDivisors Ω C'.F)), C'.IsJacobianData (k0 k k Ω) T' Φ' d' η' i' →
  T'.IsThetaVariety p k C'.g →
  ∀ (F F' : Type) [Field F] [Field F'] [Algebra k F] [Algebra k F'], B.IsFunField k F → B.IsFunField k F' →
  ∀ (g g' : ℕ) (j : F →+* C.F) (e : B.HPlace k F → C.CurvePlace₂) (j' : F' →+* C'.F) (e' : B.HPlace k F' → C'.CurvePlace₂),
    ZarhinThetaJacobians.CarriesFunctionFieldToCurve C (k0 k k Ω) g j e → ZarhinThetaJacobians.CarriesFunctionFieldToCurve C' (k0 k k Ω) g' j' e' →
  ∀ (F₀ : Subfield F) (F₀' : Subfield F'), ZarhinThetaJacobians.Kf (k := k) K F₀ → ZarhinThetaJacobians.Kf (k := k) K F₀' →
  ∀ (l : ℕ) [Fact l.Prime] (ζ : ℕ → Ω) (n : Type) [Fintype n] (ι₀ : (n → ℚ_[l]) →+ ZarhinThetaJacobians.ThetaQuotientGroup T)
    (Ψ : Matrix n n ℤ_[l]), l ≠ p → ZarhinThetaJacobians.IsCompatibleRootsOfUnity₄ l ζ → ZarhinThetaJacobians.IsTorsionBasisWithWeilPairing l T ζ ι₀ Ψ →
  ∀ φ : AddCommGroup.primaryComponent (B.Pic k F) l →+ B.Pic k F',
    (∀ (d : k ≃ₐ[K] k) (s : B.ConstantPreservingAut₃ k F) (s' : B.ConstantPreservingAut₃ k F'), ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀ d s → ZarhinThetaJacobians.FixesSubfieldActsOnConstants F₀' d s' →
      ∀ x y : AddCommGroup.primaryComponent (B.Pic k F) l, y.1 = B.Pic.push s x.1 →
        φ y = B.Pic.push s' (φ x)) →
  ∃ n₁ : ℤ, n₁ ≠ 0 ∧ ∃ (r : ℕ) (c : Fin (r + 1) → ℤ_[l]) (u : Fin (r + 1) → ZarhinThetaJacobians.ThetaQuotientGroup T →+ ZarhinThetaJacobians.ThetaQuotientGroup T'),
    (∀ t, u t ∈ ZarhinThetaJacobians.Hom k T T') ∧ c 0 = 1 ∧ LinearIndependent ℤ c ∧
    ∀ (v : n → ℚ_[l]) (x : AddCommGroup.primaryComponent (B.Pic k F) l) (D : B.HDiv k F)
      (D' : B.HDiv k F') (X : T.M) (X' : T'.M),
      x.1 = QuotientAddGroup.mk D → (i X : C.Dv) = Finsupp.mapDomain e D → ZarhinThetaJacobians.cl T X = ι₀ v →
      n₁ • φ x = QuotientAddGroup.mk D' → (i' X' : C'.Dv) = Finsupp.mapDomain e' D' →
      ZarhinThetaJacobians.cl T' X' = ∑ t, u t (ι₀ ((c t : ℚ_[l]) • v))

end PadicSections.G.Mv
