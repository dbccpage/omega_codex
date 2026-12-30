import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.HeckeFiniteness
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Charts
import Gln.ArtinConjecture.AllFieldsProofs.MatchingEigensystems.Defs
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.CuspidalWeights.ContinuousExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ClassicalPointWeights
open ArtinAllFields ArtinAllFields.EF.Sh ArtinAllFields.Gal

variable {p : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {S : F.Lev}

def valRing {N : ℕ} {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] (e : Eig N S Λ) : Subring Λ :=
  Subring.closure (e.values ∪ Set.range (algebraMap ℤ_[p] Λ))

theorem mem_valRing {N : ℕ} {Λ : Type} [CommRing Λ] [Algebra ℤ_[p] Λ] (e : Eig N S Λ) (x : ℤ_[p]) :
    algebraMap ℤ_[p] Λ x ∈ valRing e :=
  Subring.subset_closure (Or.inr ⟨x, rfl⟩)

def zSet {N : ℕ} {A Λ : Type} [CommRing A] [CommRing Λ] [Algebra ℤ_[p] Λ] (φ : A →+* Λ) (𝔷 : Ideal A) (e : Eig N S Λ) :
    AddSubgroup Λ :=
  AddSubgroup.closure {z | ∃ a ∈ 𝔷, ∃ y ∈ valRing e, φ a * y = z}

def IsClassicalPointOrigin {N : ℕ} {A Λ O : Type} [CommRing A] [CommRing Λ] [IsLocalRing Λ] [Algebra ℤ_[p] Λ] [CommRing O] [IsLocalRing O]
    [Algebra ℤ_[p] O]
    (φ : A →+* Λ) (𝔷 : Ideal A) (e : Eig N S Λ) (e₂ : Eig N S O) : Prop :=
  ∃ χ : valRing e →+* O,
    (∀ x : ℤ_[p], χ ⟨algebraMap ℤ_[p] Λ x, mem_valRing e x⟩ = algebraMap ℤ_[p] O x) ∧
    (∀ a : A, ∀ h : φ a ∈ valRing e, (χ ⟨φ a, h⟩ = 0 ↔ a ∈ 𝔷)) ∧
    (∀ v, v ∉ S.primes → ∀ j, ∀ h : (e.hecke v).coeff j ∈ valRing e, (e₂.hecke v).coeff j = χ ⟨_, h⟩) ∧
    (∀ i h, ∀ hx : ((e.δ i (S.part {u : S.primes | Wild (u : F.Prime)} h) : Λˣ) : Λ) ∈ valRing e,
      ((e₂.δ i h : Oˣ) : O) = χ ⟨_, hx⟩) ∧
    Ext.Cont χ (zSet φ 𝔷 e) (IsLocalRing.maximalIdeal Λ) (IsLocalRing.maximalIdeal O)

def RichPoorBalancedWeight (D : Num F) (S : F.Lev) (n : ℕ) (k : F.Prime → Fin (n + 1) → ℤ) : Prop :=
  ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O] [Algebra ℤ_[p] O]
    [Module.Finite ℤ_[p] O] (e : Eig (n + 1) S O), S.IsDeep → e.Small → e.η = 0 → e.HasWt k → D.MultiplicityLowerBound e ⊥ →
    ∀ (ι : ℂ_[p] →+* ℂ) (ie : O →+* ℂ_[p]), Function.Injective ie → (∃ w : ℝ, ArtinAllFieldsProofs.EigensystemMatching.IsBalancedEigensystemOfWeight D ι ie w e) →
      D.MultiplicitySumUpperBound ⊤ e ⊥ ∧ D.MultiplicitySumUpperBound ⊥ e ⊥

end ArtinAllFieldsProofs.ClassicalPointWeights
