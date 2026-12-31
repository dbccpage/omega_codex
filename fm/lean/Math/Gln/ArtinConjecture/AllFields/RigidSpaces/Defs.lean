import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
namespace ArtinAllFields
open IsLocalRing

variable (p : ℕ) {A B : Type} [CommRing A] [CommRing B]

class IsCM (A : Type) [CommRing A] : Prop where
  out : ∀ P : Ideal A, P.IsPrime →
    ∃ l : List A, (∀ a ∈ l, a ∈ P) ∧ RingTheory.Sequence.IsWeaklyRegular A l ∧ P.height ≤ l.length

class FFinite (A : Type) [CommRing A] : Prop where
  out : ∃ s : Finset A, Subring.closure (↑s ∪ {a : A | ∃ b c : A, a = b ^ p + p * c}) = ⊤

def PEtale (f : A →+* B) : Prop :=
  ∀ (R S : Type) [CommRing R] [CommRing S] (π : R →+* S), Function.Surjective π → IsNilpotent (RingHom.ker π) →
    IsNilpotent (p : R) → ∀ (a : A →+* R) (b : B →+* S), b.comp f = π.comp a → ∃! g : B →+* R, g.comp f = a ∧ π.comp g = b

def IsPatch {Γ : Type} [CommGroup Γ] (δ : Γ →* B) : Prop := PEtale p (MonoidAlgebra.lift ℤ B Γ δ).toRingHom

noncomputable def tanDim {K : Type} [Field K] (x : A →+* K) : ℕ :=
  letI := x.toAlgebra
  Module.finrank K (Derivation ℤ A K)

noncomputable def primeClosureDim (P : Ideal A) [P.IsPrime] : ℕ := tanDim (RingHom.id P.ResidueField)

structure IsStalk {S K : Type} [CommRing S] [Field K] (f : A →+* S) (res : S →+* K) : Prop where
  cnl : ArtinSoluble.CA.IsCNL S
  surj : Function.Surjective res
  etale : PEtale p f
  flat : f.Flat

end ArtinAllFields
