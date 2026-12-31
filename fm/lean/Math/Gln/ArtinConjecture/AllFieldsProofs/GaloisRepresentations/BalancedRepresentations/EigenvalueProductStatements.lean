import Gln.ArtinConjecture.AllFieldsProofs.GaloisRepresentations.BalancedRepresentations.Statement
set_option autoImplicit false
open Filter NumberField Matrix
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open ArtinAllFieldsProofs.Top DworkFamily.St

def EigProd {p N : ℕ} [Fact p.Prime] (r : Rep p N) (ψ : AbsGaloisRat →* (Ql p)ˣ) (a : ℕ) (g : AbsGaloisRat) : Prop :=
  ∃ B ≤ ((r g : Matrix (Fin N) (Fin N) (Ql p)).charpoly).roots, B.card = a ∧ B.prod = (ψ g : Ql p)

def EigenvalueProductChebotarev : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N), IsRep K r →
  (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → RegularReciprocity.St.UnrAt K P r) →
  ∀ (a : ℕ) (ψ : AbsGaloisRat →* (Ql p)ˣ), Continuous (fun g => (ψ g : Ql p)) →
  (∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ v.asIdeal = P.under (𝓞 K) ∧
      ∀ f : AbsGaloisRat, IsFrob K P f → EigProd r ψ a f) →
  ∀ g ∈ Gal K, EigProd r ψ a g

def LieLin : Prop := ∀ (F : Type) [Field F] [IsAlgClosed F] [CharZero F] (N a : ℕ)
  (L : Submodule F (Matrix (Fin N) (Fin N) F × F)),
  (∀ x ∈ L, ∀ y ∈ L, ((x.1 * y.1 - y.1 * x.1, 0) : Matrix (Fin N) (Fin N) F × F) ∈ L) →
  (∀ S : Submodule F (Fin N → F), (∀ x ∈ L, ∀ v ∈ S, x.1 *ᵥ v ∈ S) → S = ⊥ ∨ S = ⊤) →
  (∀ x ∈ L, ∃ B ≤ x.1.charpoly.roots, B.card = a ∧ B.sum = x.2) →
  ∀ x ∈ L, (N : F) * x.2 = a * x.1.trace

def EigenvalueProductFiniteOrder : Prop := LieLin → ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (K : Fld) [NumberField K] (N : ℕ)
  (r : Rep p N) (k : (K →+* Ql p) → Fin N → ℤ), IsRep K r → IsOrdinaryRegularWeight K r k → IrrOpen K r →
  ∀ (a : ℕ) (ψ : AbsGaloisRat →* (Ql p)ˣ), Continuous (fun g => (ψ g : Ql p)) → (∀ g ∈ Gal K, EigProd r ψ a g) →
  ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gal K,
    (ψ g : Ql p) ^ (N * m) = (r g : Matrix (Fin N) (Fin N) (Ql p)).det ^ (a * m)

def BalancedOfFiniteOrder : Prop := ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → ∀ (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ)
  (r : Rep p N), IsRep K r → (∀ P : Ideal Zb, P.IsMaximal → (p : Zb) ∉ P → RegularReciprocity.St.UnrAt K P r) →
  (∀ (a : ℕ) (ψ : AbsGaloisRat →* (Ql p)ˣ), Continuous (fun g => (ψ g : Ql p)) →
    (∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ v.asIdeal = P.under (𝓞 K) ∧
      ∀ f : AbsGaloisRat, IsFrob K P f → EigProd r ψ a f) →
    ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gal K,
      (ψ g : Ql p) ^ (N * m) = (r g : Matrix (Fin N) (Fin N) (Ql p)).det ^ (a * m)) →
  ∀ c : RamanujanSelberg.Pl K → ℕ → ℂ,
    (∀ᶠ v in cofinite, ∃ (P : Ideal Zb) (A : Multiset ℂ), P.IsMaximal ∧ (p : Zb) ∉ P ∧
      v.asIdeal = P.under (𝓞 K) ∧ RegularReciprocity.St.MatchAt ι 0 r P v A ∧ ∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j A) →
    Bal N c

end ArtinAllFieldsProofs.P3_11
