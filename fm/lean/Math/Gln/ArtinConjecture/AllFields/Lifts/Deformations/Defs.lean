import Gln.ArtinConjecture.AllFields.Lifts.ChangeOfLevelDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.TriangularAlgebra
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Cochains.Continuity
noncomputable section
namespace ArtinAllFields.GaloisLifts.IrreducibleDeformations
open ArtinSoluble Fld Iwasawa Module
open ArtinAllFields.Gal (Mat Out)
variable {p : ℕ} [hp : Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {N : ℕ} {κ : Type} [Field κ]

variable (p κ) in
structure ArtinianTestRing where
  R : Type
  [ring : CommRing R]
  [loc : IsLocalRing R]
  [art : IsArtinianRing R]
  [alg : Algebra (WittVector p κ) R]
  res : R →+* κ
  res_alg : ∀ w : WittVector p κ, res (algebraMap _ R w) = WittVector.constantCoeff w

attribute [instance] ArtinianTestRing.ring ArtinianTestRing.loc ArtinianTestRing.art ArtinianTestRing.alg
instance : CoeSort (ArtinianTestRing p κ) Type := ⟨ArtinianTestRing.R⟩

def Cont {A R T : Type} [CommRing A] [CommRing R] [TopologicalSpace T] (a : A →+* κ) (r : R →+* κ) (h : T → R) : Prop :=
  ∀ (B : Type) [CommRing B] [CA.IsCNL B] [Algebra B R], (∀ s, ∃ b, r (algebraMap B R b) = a s ∧ (IsUnit b → IsUnit s)) → IsCont B h

variable (S N κ) in
structure Point where
  A : Type
  [ring : CommRing A]
  [cnl : CA.IsCNL A]
  [fin : Finite (IsLocalRing.ResidueField A)]
  a : A →+* κ
  ρ : F.G →* Mat N κ
  δ : S.Tor (N + 1) →* κ

attribute [instance] Point.ring Point.cnl Point.fin

variable (S) in
def gen (w : Place p) (g : 𝔾 p) (i : Fin (N + 1)) : S.Tor (N + 1) := Pi.mulSingle i (S.loc w g)

variable (S N) in
def gens (X : Set (Place p)) : Set (S.Tor (N + 1)) := {t | ∃ w ∈ X, ∃ g ∈ w.D ⊓ F.G, ∃ i, gen S w g i = t}

variable (S N) in
def matched (Z : Set (Place p)) : Set (S.Tor (N + 1)) := {t | IsOfFinOrder t} ∪ gens S N (S.set \ Z)

namespace Point
variable (x : Point S N κ) (Z : Set (Place p))

@[simps] def res (S' : F'.Lev) (h : F' ≤ F) : Point S' N κ :=
  { x with ρ := x.ρ.comp (Subgroup.inclusion h), δ := x.δ.comp (S'.toTor S _ h).toMonoidHom }

def Same (w : Place p) (i l : Fin (N + 1)) : Prop := ∀ g ∈ w.D ⊓ F.G, x.δ (gen S w g i) = x.δ (gen S w g l)

open Classical in
structure Shape {R : Type} [CommRing R] (r : R →+* κ) (δ : S.Tor (N + 1) → R) (w : Place p) (g : 𝔾 p) (m : Mat N R) : Prop where
  zero : ∀ i l, ¬ x.Same w i l → (w ∈ pPlaces p → Out (w ∈ E.P) i l) → m i l = 0
  diag : w ∉ Z → ∀ i, m i i = δ (gen S w g i)
  block : w ∈ Z → ∀ i, (m.toSquareBlockProp (x.Same w i)).charpoly.map r = ∏ l : {l // x.Same w i l}, (.X - .C (x.δ (gen S w g l)))
  type : w ∈ Z → g ∈ w.I → ∀ i, (m.toSquareBlockProp (x.Same w i)).charpoly = ∏ l : {l // x.Same w i l}, (.X - .C (δ (gen S w g l)))

structure IsDef {R : Type} [CommRing R] (r : R →+* κ) (δ : S.Tor (N + 1) →* R) (ρ : F.G →* Mat N R) : Prop where
  res_δ : ∀ t, r (δ t) = x.δ t
  res_ρ : ∀ g, (ρ g).map r = x.ρ g
  cont : ∀ i l, Cont x.a r (ρ · i l)
  unr : ∀ w ∉ S.set, ∀ g : F.G, ↑g ∈ w.I → ρ g = 1
  shape : ∀ w ∈ S.set, ∃ k : (Mat N R)ˣ, ∀ g : F.G, ↑g ∈ w.D → x.Shape Z r δ w g (k⁻¹.1 * ρ g * k.1)

def IsTan (η : S.Tor (N + 1) → κ) : Prop :=
  ∃ δ ρ, x.IsDef Z (TrivSqZeroExt.fstHom κ κ κ).toRingHom δ ρ ∧ ∀ t, (δ t).snd = x.δ t * η t

structure Rigid (Γ : Subgroup (𝔾 p)) (X : Set (Place p)) : Prop where
  self : x.IsDef Z (.id κ) x.δ x.ρ
  bad : ∀ w ∈ Z, w ∈ S.set ∧ w ∉ pPlaces p ∧ w.IsFixed ∧ ∀ g ∈ F.G, g • w ∈ Z
  apart : ∀ w ∈ S.set \ Z, ∀ i l, x.Same w i l → i = l
  split : X ⊆ (S.set \ Z) \ pPlaces p
  normal : (Γ.subgroupOf F.G).Normal
  le : Γ ≤ F.G
  wild : ∀ w ∈ pPlaces p, ∀ g ∈ F.G, ∃ d ∈ w.D, d⁻¹ * g ∈ Γ
  span : Submodule.span κ (x.ρ '' {g | ↑g ∈ Γ}) = ⊤
  inner : ∀ d : F.G → Mat N κ, (∀ g h, d (g * h) = d g * x.ρ h + x.ρ g * d h) → (letI := x.a.toAlgebra; ∀ i l, IsCont x.A (d · i l)) →
    (∀ w ∉ S.set, ∀ g : F.G, ↑g ∈ w.I → d g = 0) → (∀ w ∈ X, ∀ g h : F.G, ↑g ∈ w.D → ↑h ∈ w.D → (d g * x.ρ h).trace = 0) →
    ∃ m, ∀ g : F.G, ↑g ∈ Γ → d g = m * x.ρ g - x.ρ g * m

structure Moves (R : Set (Place p)) : Prop where
  tame : ∀ η : S.Tor (N + 1) → κ, (∀ s t, η (s * t) = η s + η t) → (∀ t, IsOfFinOrder t → η t = 0) →
    ∃ η', x.IsTan Z η' ∧ Set.EqOn η' η ({t | IsOfFinOrder t} ∪ gens S N R)
  wild : ∀ w ∈ pPlaces p, ∀ f : S.H → κ, (∀ s t, f (s * t) = f s + f t) → (∀ t, IsOfFinOrder t → f t = 0) →
    ∃ η, x.IsTan Z η ∧ Set.EqOn η 0 ({t | IsOfFinOrder t} ∪ gens S N R) ∧ ∀ g ∈ w.D ⊓ F.G, η (gen S w g 0) = f (S.loc w g)

def chr {R : Type} [CommRing R] [Algebra (WittVector p κ) R] (f : Stalk p κ (S.Tor (N + 1)) →ₐ[WittVector p κ] R) : S.Tor (N + 1) →* R :=
  (algebraMap _ R).toMonoidHom.comp ((WittVector.teichmuller p).comp x.δ) * (f : _ →* R).comp (of (WittVector p κ))

variable (I : Ideal (Stalk p κ (S.Tor (N + 1)))) {R₀ : Type} [CommRing R₀] (ω : S.Tor (N + 1) → R₀)

def Galois : Prop := ∀ (R : ArtinianTestRing p κ) (j : R₀ →+* R) (f : Stalk p κ (S.Tor (N + 1)) →ₐ[WittVector p κ] R),
  I ≤ RingHom.ker f → (∀ t, IsOfFinOrder t → x.chr f t = j (ω t)) → ∃ ρ, x.IsDef Z R.res (x.chr f) ρ

def Fills : Prop := ∀ (R : ArtinianTestRing p κ) (j : R₀ →+* R) δ ρ, x.IsDef Z R.res δ ρ → (∀ t, IsOfFinOrder t → δ t = j (ω t)) →
  ∃ f : Stalk p κ (S.Tor (N + 1)) →ₐ[WittVector p κ] R, I ≤ RingHom.ker f ∧ Set.EqOn (x.chr f) δ (matched S N Z)

def Smooth : Prop := ∀ (R R' : ArtinianTestRing p κ) (π : R →ₐ[WittVector p κ] R'), Function.Surjective π → ∀ (j : R₀ →+* R) δ' ρ',
  x.IsDef Z R'.res δ' ρ' → (∀ t, IsOfFinOrder t → δ' t = π (j (ω t))) →
  ∃ δ ρ, x.IsDef Z R.res δ ρ ∧ (∀ t, IsOfFinOrder t → δ t = j (ω t)) ∧ Set.EqOn (π ∘ δ) δ' (matched S N Z)

structure Tangent : Prop where
  gal : ∀ η ∈ tan I {t | IsOfFinOrder t}, x.IsTan Z η
  fills : ∀ η, x.IsTan Z η → (∀ t, IsOfFinOrder t → η t = 0) → ∃ η' ∈ tan I ∅, Set.EqOn η' η (matched S N Z)
  emb : tan I (matched S N Z) = ⊥

end Point

variable (S) in
structure IsSheet (I : Ideal (Stalk p κ (S.Tor (N + 1)))) (e : ℕ) : Prop where
  flat : CyclicPatchedModules.TorsFlat S (of (WittVector p κ)) I
  dim : ringKrullDim (_ ⧸ I) = (e + 2 : ℕ)
  smooth : finrank κ (tan I {t | IsOfFinOrder t}) ≤ e + 1

end ArtinAllFields.GaloisLifts.IrreducibleDeformations
