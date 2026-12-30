import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.PositionDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.LocalGenerators
import Gln.ArtinConjecture.AllFields.Monodromy.CharacterPoints
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LimitField
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} (B : Base p) (F : Fld E) (ι A : Type) [CommRing A]

variable {B F} in
abbrev Half (v : B.PrimesAboveP F.K) : Type := Fin (Module.finrank ℚ_[p] v.K / 2)
abbrev Conds : Type := ∀ v : B.PrimesAboveP F.K, Half v × ι → Form v.K.fixingSubgroup ι A
abbrev Idx : Type := Σ v : B.PrimesAboveP F.K, Half v × ι

variable {B F ι A} {Λ A' : Type} [CommRing Λ] [CommRing A'] [Fintype ι] [DecidableEq ι] (f : Λ →+* A) (ρ : MatRep F.G ι Λ) (S T : F.Lev)

def Conds.map (a : A →+* A') (c : Conds B F ι A) : Conds B F ι A' := fun v i => (c v i).map a
def Conds.glue (c : Conds B F ι A) (i : Idx B F ι) : Form F.G ι A := (c i.1 i.2).push (B.loc F.K i.1.emb)
def cpt (v : B.PrimesAboveP F.K) : MatRep v.K.fixingSubgroup ι Λ := ρ.pull (B.loc F.K v.emb).toMonoidHom
def tames : Set (Place p) := S.set \ pPlaces p

def IsGal (Δ : (Idx B F ι → F.G × ι) → Λ) : Prop :=
  ∃ z ∈ tames S, ∃ (n : ℕ) (D : Matrix (Fin n) (Fin n ⊕ Idx B F ι) Λ) (u : _), Presents (ρ.H1 Λ S.set (tames S)) D u ∧
    ∀ g, Δ g = (D.fromRows (.of fun i => u (z, (g i).1 • z) (g i).2)).det

def xi (c : Conds B F ι A) : A := C.Gal.app (f ∘ Classical.epsilon (IsGal ρ S)) c.glue

def eul : Λ := ∏ v ∈ T.primes \ S.primes, (1 - ρ (frob v)).det

structure Tame {M : Type} [One M] (X Q : Set (Place p)) {S : F.Lev} (γ : S.LevelClassGroup → M) : Prop where
  triv : ∀ w ∈ X, ∀ g : F.G, ↑g ∈ w.D → γ (S.toCl g) = 1
  unr : ∀ w ∈ Q, ∀ g : F.G, ↑g ∈ w.I → γ (S.toCl g) = 1

def tameKer (X Q : Set (Place p)) (S : F.Lev) : Subgroup S.LevelClassGroup :=
  ⨅ (γ : S.LevelClassGroup →ₜ* Multiplicative ℤ_[p]) (_ : Tame X Q γ), γ.toMonoidHom.ker

def IsVisibleExtension (X Q : Set (Place p)) : F.Lev → F.Lev → Prop := Relation.ReflTransGen fun S T => S.DeepLE T ∧
  ∀ v ∈ T.primes \ S.primes, ¬ IsOfFinOrder (S.toCl (frob v)) ∧ (S.toCl (frob v) ∈ tameKer X Q S → tameKer X Q S = ⊤)

end ArtinAllFields.EF.MC
