import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Setting
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Slice
import Gln.ArtinConjecture.SolubleLayers.Algebra.Measures.Expansion
noncomputable section
namespace ArtinSoluble.L.Rep
open Lines Polynomial IsLocalRing
open Fix (Lev 𝔸 univ chi lower at')
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {Λ R ι : Type} [CommRing Λ] [CA.IsCNL Λ] [PComplete p Λ] [CommRing R]
  [Fintype ι] [DecidableEq ι] {S : Lev D.K}

variable (D Λ) in
structure Sys where
  Θ : ∀ S : Lev D.K, 𝔸 D.B Λ S
  H : Place p → Λ[X]
  b : Bool
  H_smul : ∀ w ∉ D.pR, ∀ g ∈ D.K, H (g • w) = H w
  normRel : Fix.NormRel D.toR Θ H (D.branch Λ b)

variable (θ : Sys D Λ) (x : 𝔸 D.B Λ S →+* R) (Q : ι → Marked p)

variable (S) in
def Sys.eul (Z : Set (Place p)) : 𝔸 D.B Λ S :=
  ∏ᶠ (v : MulAction.orbitRel.Quotient D.K.toSubgroup (Place p)) (_ : v.out ∈ Z),
    letI φ := inK D.K.toSubgroup (Classical.epsilon (v.out.IsFrob D.K))
    at' D.B S φ ((θ.H v.out).comp (C (D.branch Λ θ.b φ : Λ) * X))

def Sys.IsKurihara₂ (d : Finset ι → R) : Prop :=
  ∀ (T : Lev D.K) (h : S.S ⊆ T.S), D.IsGoodModulus T.S → (∀ i, (Q i).w ∈ T.S) →
    Expansion.HasExpansion (x.comp (lower D.B h)) (θ.Θ T) (fun i => univ D.B Λ T (inK D.K (Q i).τ) - 1)
      (fun i => 1 - univ D.B Λ T (inK D.K (Q i).φ)) fun J => x (θ.eul S (T.S \ (S.S ∪ primes D.K Q))) * d J

variable (S) in
def AreTame {σ : Type} (g : σ → 𝔾 p) : Prop :=
  ∀ i, ∃ a : Cl D.K.toSubgroup S.S →ₜ* Multiplicative ℤ_[p], (∀ v ∈ pPlaces p, ∀ h ∈ v.D, a (cl _ _ h) = 1) ∧
    a (cl _ _ (g i)) = .ofAdd 1 ∧ ∀ j ≠ i, a (cl _ _ (g j)) = 1

variable (γ : D.GK)

structure Sys.AreLines (r : MatRep D.GK (ZMod p) R) (ℓ : ι → ZMod p → R) : Prop extends IsNew D.K S.S Q where
  unr : ∀ i, (Q i).w.I ≤ D.K
  good : ∀ i, D.Good (Q i).w
  ell : ∀ i, D.B.ell (Q i).φ = 0
  root : ∀ i, (θ.H (Q i).w).eval 1 = 0
  branch : ∀ i, D.branch Λ θ.b (inK D.K (Q i).φ) = 1
  through : ∀ i, chi x (inK D.K (Q i).φ) = 1
  line : ∀ i, IsLineMat 1 (r (inK D.K (Q i).φ)) (ℓ i) 0 0

def Clear (Z : Set (Place p)) : Prop := ∀ w ∉ Z, D.c • w ∈ Z → ∃ g : D.GK, ↑g ∈ w.D ∧ chi x g ≠ 1

structure IsWide : Prop where
  good : D.IsGoodModulus S.S
  ker : RingHom.ker x = .span ((fun g => (univ D.B Λ S g : 𝔸 D.B Λ S) - 1) '' {g | chi x g = 1})
  ell : ∀ g, chi x g = 1 → D.B.ell g = 0
  eps : ∀ g, chi x g = 1 → eps p g = 1
  dec : ∀ w ∈ S.S, ∃ g : D.GK, ↑g ∈ w.D ∧ chi x g ≠ 1
  ram : ∃ v ∈ S.S \ D.pR, ∃ g : D.GK, ↑g ∈ v.I ∧ chi x g ≠ 1
  through : chi x γ = 1

variable (b : Bool) (A : Type) [CommRing A] [Algebra A R] (r : MatRep D.GK (ZMod p) R) (l : ZMod p → R)

def tw : MatRep D.GK (ZMod p) R := r.twist (D.branch R b * chi x)

structure Sound [IsLocalRing R] : Prop where
  good : D.IsGoodModulus S.S
  base : ∃ j : Iwasawa Λ (Torus D.K.toSubgroup S.S) →+* A, IsLocalHom j ∧ ∀ a, x (algebraMap _ _ a) = algebraMap A R (j a)
  rep : r.IsRep A D.pR
  regular : Regular (K := D.K) A ((tw x b r).base (ResidueField R)) S.S
  ram : ∃ v ∈ S.S \ D.pR, ∃ g : D.GK, ↑g ∈ v.I ∧ ∀ n > 0, IsUnit ((chi x g : R) ^ n - 1)
  through : chi x γ = 1
  branch : D.branch Λ b γ = 1
  line : IsLineMat 1 (r γ) l 0 0

def Sys.Solves : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : ι → Marked p) ℓ, θ.AreLines x Q r ℓ → Clear x (S.S ∪ primes D.K Q) →
    ∀ d, θ.IsKurihara₂ x Q d → Separates (K := D.K) A (tw x θ.b r) S.S Q ℓ → d ∈ forms (K := D.K) A (tw x θ.b r) S.S Q ℓ ∧ d ≠ 0

variable (ρ : Det D.GK (ZMod p) Λ)

structure IsDet (H : Place p → Λ[X]) : Prop where
  cont : ∀ i, IsCont Λ fun g => (ρ.poly g).coeff i
  unr : ∀ g ∈ inertiaOff D.K.toSubgroup D.pR, ∀ h, ρ.poly (g * h) = ρ.poly h
  frob : ∀ w ∉ D.R, D.Good w → w.IsDeep D.K → ∀ φ : D.GK, w.IsFrob D.K φ → D.B.ell φ = 0 → ρ.poly φ = H w

def Sys.GenericKuriharaRelation₂ : Prop :=
  ∀ γ, Fix.IsPivot D.B D.toR ρ γ → ∀ (S : Lev D.K) (A k : Type) [CommRing A] [CA.IsCNL A] [Field k] [Algebra A k]
    (x : 𝔸 D.B Λ S →+* k) r l, IsWide x γ → ρ.map (x.comp (algebraMap Λ _)) = .of r → Sound x γ θ.b A r l → θ.Solves x A r

def Sys.KuriharaIdentity : Prop :=
  ∀ γ, Fix.IsPivot D.B D.toR ρ γ → ∀ (S : Lev D.K) (A R : Type) [CommRing A] [CA.IsCNL A] [CommRing R] [IsLocalRing R]
    [Algebra A R] (x : 𝔸 D.B Λ S →+* R) r l, ρ.map (x.comp (algebraMap Λ _)) = .of r → Sound x γ θ.b A r l →
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (Q : ι → Marked p) ℓ, θ.AreLines x Q r ℓ →
    ∃ d, θ.IsKurihara₂ x Q d ∧ d ∈ Submodule.span R (forms (K := D.K) A (tw x θ.b r) S.S Q ℓ) ∧
      (IsField R ∨ (∃ J, IsUnit (d J)) → d ∈ forms (K := D.K) A (tw x θ.b r) S.S Q ℓ)

end ArtinSoluble.L.Rep
