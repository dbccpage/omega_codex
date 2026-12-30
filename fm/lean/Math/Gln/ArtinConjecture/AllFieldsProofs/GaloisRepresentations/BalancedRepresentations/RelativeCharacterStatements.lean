import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BalancedEigensystems.WeightedDefs
set_option autoImplicit false
open Filter NumberField Matrix
noncomputable section
namespace ArtinAllFieldsProofs.P3_11
open ArtinAllFieldsProofs.Top DworkFamily.St

def IsGaloisCharacter {p : ℕ} [Fact p.Prime] (K : Fld) (ψ : AbsGaloisRat → (Ql p)ˣ) : Prop :=
  (∀ a ∈ Gal K, ∀ b ∈ Gal K, ψ (a * b) = ψ a * ψ b) ∧ ContinuousOn (fun g => (ψ g : Ql p)) (Gal K)

def EigProdK {p N : ℕ} [Fact p.Prime] (r : Rep p N) (ψ : AbsGaloisRat → (Ql p)ˣ) (a : ℕ) (g : AbsGaloisRat) : Prop :=
  ∃ B ≤ ((r g : Matrix (Fin N) (Fin N) (Ql p)).charpoly).roots, B.card = a ∧ B.prod = (ψ g : Ql p)

def FrobRel {p N : ℕ} [Fact p.Prime] (K : Fld) [NumberField K] (r : Rep p N) (ψ : AbsGaloisRat → (Ql p)ˣ) (a : ℕ) : Prop :=
  ∀ᶠ v : RamanujanSelberg.Pl K in cofinite, ∃ P : Ideal Zb, P.IsMaximal ∧ (p : Zb) ∉ P ∧ v.asIdeal = P.under (𝓞 K) ∧
    ∀ f : AbsGaloisRat, IsFrob K P f → EigProdK r ψ a f

def HasRoots {p N : ℕ} [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (r : Rep p N)
    (c : RamanujanSelberg.Pl K → ℕ → ℂ) : Prop :=
  ∀ᶠ v in cofinite, ∃ (P : Ideal Zb) (A : Multiset ℂ), P.IsMaximal ∧ (p : Zb) ∉ P ∧
    v.asIdeal = P.under (𝓞 K) ∧ RegularReciprocity.St.MatchAt ι 0 r P v A ∧ ∀ j ∈ Finset.Icc 1 N, c v j = UnitaryTraceFormula.ev v N j A

def IrreducibleBalancedGaloisChar : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ)
  (r : Rep p N), IsRep K r → RegularReciprocity.St.Irr K r → ∀ c : RamanujanSelberg.Pl K → ℕ → ℂ, HasRoots ι K r c → ∃ w : ℝ, IsBalancedOfWeight w N c

def GaloisCharChebotarev : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N), IsRep K r →
  ∀ (a : ℕ) (ψ : AbsGaloisRat → (Ql p)ˣ), IsGaloisCharacter K ψ → FrobRel K r ψ a → ∀ g ∈ Gal K, EigProdK r ψ a g

def GaloisCharFiniteOrder : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Fld) [NumberField K] (N : ℕ) (r : Rep p N), IsRep K r →
  RegularReciprocity.St.Irr K r → ∀ (a : ℕ) (ψ : AbsGaloisRat → (Ql p)ˣ), IsGaloisCharacter K ψ → (∀ g ∈ Gal K, EigProdK r ψ a g) →
  ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gal K,
    (ψ g : Ql p) ^ (N * m) = (r g : Matrix (Fin N) (Fin N) (Ql p)).det ^ (a * m)

def BalancedOfPadicAvatars : Prop := ∀ (p : ℕ) [Fact p.Prime] (ι : Ql p ≃+* ℂ) (K : Fld) [NumberField K] (N : ℕ)
  (r : Rep p N), IsRep K r →
  (∀ (a : ℕ) (ψ : AbsGaloisRat → (Ql p)ˣ), IsGaloisCharacter K ψ → FrobRel K r ψ a →
    ∃ m : ℕ, 0 < m ∧ ∀ g ∈ Gal K,
      (ψ g : Ql p) ^ (N * m) = (r g : Matrix (Fin N) (Fin N) (Ql p)).det ^ (a * m)) →
  ∀ c : RamanujanSelberg.Pl K → ℕ → ℂ, HasRoots ι K r c → ∃ w : ℝ, IsBalancedOfWeight w N c

end ArtinAllFieldsProofs.P3_11
