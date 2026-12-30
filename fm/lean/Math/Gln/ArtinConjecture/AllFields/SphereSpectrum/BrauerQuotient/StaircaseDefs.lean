import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.BrauerQuotient.PeriodicResolution
import Gln.ArtinConjecture.AllFields.Chains.LocallyFiniteFunctions.Basic
noncomputable section
open scoped Pointwise
namespace ArtinAllFields.SphereSpectrum.BrauerQuotient
open Ch ArtinAllFields.Cx
variable {p N : ℕ} {K L R G G₀ : Type} [Field K] [NumberField K] [Field L] [NumberField L] [CommRing R] [Group G] [MulSemiringAction G L]
  [Group G₀] (Y : Side p L) (S : Set (Pl L)) (i : K →+* L) (σ : G)

def kerAct (B : EqKer N L R G) : EqKer N L R G := fun s U =>
  B (s.map (Prod.map (Prod.map (generalLinearEmbeddingMap (gal L σ)) (generalLinearEmbeddingMap (gal L σ))) (σ * ·))) ((·.map (finiteAdeleEmbeddingMap (gal L σ))) '' U)

structure IsPreKer (B : EqKer N L R G) : Prop where
  nil : B [] = 0
  dist : ∀ s, Kron.IsDist (eqSite N R G Y S).dom (B s)
  eqv : ∀ γ s U, Kron.IsTest (eqSite N R G Y S).dom U → B (List.map (Prod.map (γ * ·) id) s) (Y.mvMat γ '' U) = B s U

structure IsKernelStaircase (e : EqKer N L R G) (e₀ : EqKer N K R G₀) (u : R) (B H : EqKer N L R G) : Prop where
  preB : IsPreKer Y S B
  preH : IsPreKer Y S H
  strict : ∀ s, B (List.map (·.1, 1) s) = B s
  degB : ∀ s : List _, s.length ∉ Set.Icc (dimX K N) (dimX L N) → B s = 0
  degH : ∀ s : List _, s.length + 1 ∉ Set.Icc (dimX K N) (dimX L N) → H s = 0
  closed : ∀ s U, Kron.IsTest (eqSite N R G Y S).dom U → cob (B · U) s = alt p (s.length + dimX K N) fun j => kerAct (σ ^ j) B s U
  htpy : ∀ s U, Kron.IsTest (eqSite N R G Y S).dom U →
    B s U - e s U = cob (H · U) s + alt p (s.length + dimX K N + 1) fun j => kerAct (σ ^ j) H s U
  lead : ∀ (s : List (GeneralLinearOver K N × GeneralLinearOver K N)) U, s.length = dimX K N → Kron.IsTest (eqSite N R G Y S).dom U → (·.map (finiteAdeleEmbeddingMap (gal L σ))) '' U = U →
    B (s.map fun γ => (γ.map (generalLinearEmbeddingMap i) (generalLinearEmbeddingMap i), 1)) U = u * e₀ (s.map (·, 1)) ((·.map (finiteAdeleEmbeddingMap i)) ⁻¹' U)

variable (p N L G) in
abbrev Fam : Type := List (Set (GA L N) × G) → List (SubspaceFlagVertex L N) → ZMod p

def famAct (A : Fam p N L G) : Fam p N L G := fun a t => A (a.map fun x => (adelicGeneralLinearMap (gal L σ) '' x.1, σ * x.2)) (t.map (vertexEmbeddingMap (gal L σ)))

def dFam (A : Fam p N L G) : Fam p N L G := fun a t => (-1) ^ a.length * (Fn.del (tits L N) (A a) t - cob (A · t) a)

structure IsPreFam (D : ℕ) (A : Fam p N L G) : Prop where
  nil : A [] = 0
  sup : ∀ a, (∀ x ∈ a, x.1 ∈ Y.good) → Fn.Sup (tits L N) (stab (latActG G Y) a) (D + a.length) (A a)
  eqv : ∀ γ a t, A (List.map (latActG G Y γ) a) (List.map (γ • ·) t) = A a t

def EqGood (A A' : Fam p N L G) : Prop := ∀ a, (∀ x ∈ a, x.1 ∈ Y.good) → A a = A' a

structure IsFundamentalStaircase (f : List (Set (GA L N) × G) → List (SubspaceFlagVertex L N) → ℤ) (f₀ : List (Set (GA K N) × G₀) → List (SubspaceFlagVertex K N) → ℤ) (u : ZMod p)
    (A : ℕ → Fam p N L G) (H : Fam p N L G) : Prop where
  preA : ∀ n, IsPreFam Y (dimX K N - 1 + n) (A n)
  preH : IsPreFam Y (dimX L N) H
  strict : ∀ n a, A n (List.map (·.1, 1) a) = A n a
  invA : EqGood Y (famAct σ (A 0)) (A 0)
  invH : EqGood Y (famAct σ H) H
  zero : EqGood Y (dFam (A 0)) 0
  one : EqGood Y (dFam (A 1)) (A 0)
  step : ∀ n, dimX K N + (n + 2) ≤ dimX L N → EqGood Y (dFam (A (n + 2))) (alt p n fun j => famAct (σ⁻¹ ^ j) (A (n + 1)))
  top : EqGood Y (fun a t => f a t) (∑ j ∈ Finset.range p, famAct (σ ^ j) (A (dimX L N - dimX K N)) + dFam H)
  lead : ∀ (x : List (GA K N)) t, A 0 (x.map fun a => (adelicGeneralLinearMap i a • (cong p L N : Set (GA L N)), 1)) (List.map (vertexEmbeddingMap i) t) =
    u * f₀ (x.map fun a => (a • (cong p K N : Set (GA K N)), 1)) t

end ArtinAllFields.SphereSpectrum.BrauerQuotient
