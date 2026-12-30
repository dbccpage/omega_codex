import Gln.ArtinConjecture.GaloisFields.Statements.WeilRepresentation.Defs
set_option autoImplicit false
noncomputable section
namespace ArtinGalois.UnitaryWeilRepresentation
open Matrix MeasureTheory
open scoped Classical

def IsSplitU {A : Type} [CommRing A] (c : A ≃+* A) (N : ℕ) (χ : Aˣ →* ℂˣ) : Prop :=
  (∀ a : Aˣ, ‖(χ a : ℂ)‖ = 1) ∧ ∀ a : Aˣ, c a.1 = a.1 → (χ a : ℂ) = eta c a.1 ^ N

def ThR {K R : Type} [Field K] [Semiring R] (ι : K →+* R) (N : ℕ) (φ : Matrix (Fin N) (Fin N) R → ℂ) : ℂ :=
  ∑' l : Matrix (Fin N) (Fin N) K, φ (l.map ι)


def SpW {F Y Y' : Type} [Field F] [AddCommGroup Y] [Module F Y] [AddCommGroup Y'] [Module F Y']
    (B : Y →ₗ[F] Y' →ₗ[F] F) : Subgroup ((Y × Y') ≃ₗ[F] (Y × Y')) where
  carrier := {g | ∀ x₁ x₂, sympl B (g x₁) (g x₂) = sympl B x₁ x₂}
  one_mem' := by intro x₁ x₂; rfl
  mul_mem' {a b} ha hb x₁ x₂ := by
    show sympl B (a (b x₁)) (a (b x₂)) = _; rw [ha, hb]
  inv_mem' {a} ha x₁ x₂ := by
    have := ha (a⁻¹ x₁) (a⁻¹ x₂)
    rw [← this]; congr 1 <;> exact LinearEquiv.apply_symm_apply a _

structure KudlaLocalAction {F Y Y' : Type} [Field F] [AddCommGroup Y] [Module F Y] [AddCommGroup Y'] [Module F Y'] [MeasurableSpace Y]
    (ψ : AddChar F ℂ) (B : Y →ₗ[F] Y' →ₗ[F] F) (G : Type) [Group G] (j : G →* SpW B) (κ : (Y ≃ₗ[F] Y) → ℂ)
    (S : Submodule ℂ (Y → ℂ)) (ν : Measure Y) where
  ω : G →* (S →ₗ[ℂ] S)
  rho_mem : ∀ y y', ∀ φ ∈ S, rho ψ B y y' φ ∈ S
  K1 : ∀ g y y' (φ : S), (ω g ⟨_, rho_mem y y' φ.1 φ.2⟩).1 =
    rho ψ B ((j g).1 (y, y')).1 ((j g).1 (y, y')).2 (ω g φ).1
  K3 : ∀ g (L : Y ≃ₗ[F] Y), (∀ y y', (j g).1 (y, y') = (L y, ((j g).1 (0, y')).2) ∧ ((j g).1 (0, y')).1 = 0) →
    ∀ φ : S, (ω g φ).1 = levi (κ L) L φ.1
  unitary : ∀ g (φ : S), ∫⁻ l, ‖(ω g φ).1 l‖ₑ ^ 2 ∂ν = ∫⁻ l, ‖φ.1 l‖ₑ ^ 2 ∂ν


def KudlaSplittingSplitUnitary : Prop := ∀ (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F] [CharZero F]
  [MeasurableSpace F] [BorelSpace F] (N : ℕ) (ψ : Psi (F × F) (RingEquiv.prodComm)) (χ : (F × F)ˣ →* ℂˣ)
  (Q : Matrix (Fin N) (Fin N) (F × F)) (μ : Measure (F × F)), PsiCont ψ → IsSplitU RingEquiv.prodComm N χ →
  Continuous (fun a : (F × F)ˣ => (χ a : ℂ)) → IsHermForm RingEquiv.prodComm Q → μ.IsAddHaarMeasure →
    Nonempty (Siegel RingEquiv.prodComm N ψ χ Q (NonarchSchwartzMatrix (F × F) N) μ)

def KudlaSplittingFieldUnitary : Prop := ∀ (E : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [LocallyCompactSpace E] [CharZero E]
  [MeasurableSpace E] [BorelSpace E] (c : E ≃+* E), IsInvol c → (∃ x, c x ≠ x) → Continuous c → ∀ (N : ℕ) (ψ : Psi E c)
  (χ : Eˣ →* ℂˣ) (Q : Matrix (Fin N) (Fin N) E) (μ : Measure E), PsiCont ψ → IsSplitU c N χ →
  Continuous (fun a : Eˣ => (χ a : ℂ)) → IsHermForm c Q → μ.IsAddHaarMeasure → Nonempty (Siegel c N ψ χ Q (NonarchSchwartzMatrix E N) μ)

def ArchimedeanKudlaSplittingComplexUnitary : Prop := ∀ (N : ℕ) (ψ : Psi (ℂ × ℂ) RingEquiv.prodComm) (χ : (ℂ × ℂ)ˣ →* ℂˣ) (Q : Matrix (Fin N) (Fin N) (ℂ × ℂ))
  (μ : Measure (ℂ × ℂ)), PsiCont ψ → IsSplitU RingEquiv.prodComm N χ → Continuous (fun a : (ℂ × ℂ)ˣ => (χ a : ℂ)) →
  IsHermForm RingEquiv.prodComm Q → μ.IsAddHaarMeasure → Nonempty (Siegel RingEquiv.prodComm N ψ χ Q (ArchSchwartzMatrix (ℂ × ℂ) N) μ)

def KudlaSplittingRealUnitary : Prop := ∀ (N : ℕ) (ψ : Psi ℂ (starRingAut : ℂ ≃+* ℂ)) (χ : ℂˣ →* ℂˣ) (Q : Matrix (Fin N) (Fin N) ℂ)
  (μ : Measure ℂ), PsiCont ψ → IsSplitU (starRingAut : ℂ ≃+* ℂ) N χ → Continuous (fun a : ℂˣ => (χ a : ℂ)) →
  IsHermForm (starRingAut : ℂ ≃+* ℂ) Q → μ.IsAddHaarMeasure → Nonempty (Siegel (starRingAut : ℂ ≃+* ℂ) N ψ χ Q (ArchSchwartzMatrix ℂ N) μ)

end ArtinGalois.UnitaryWeilRepresentation
