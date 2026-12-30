import Gln.ArtinConjecture.AllFields.GaloisPoints.Properties
import Gln.ArtinConjecture.AllFields.GaloisPoints.TripleProductDefs
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPoint
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} (b : Frame F) (S : F.Lev)
  {O A R k : Type} [CommRing O] [CommRing A] [CommRing R] [Field k]
open Polynomial
namespace GPt

section
variable (P : GPt F (n + 1) R)
def trunc : GPt F n R where
  t := Fin.init P.t
  x g := ⟨(P.x g).y.submatrix Fin.castSucc Fin.castSucc, fun j => (P.x g).e j.castSucc * P.χ (.last _) g⁻¹⟩
  k v := (P.k v).submatrix Fin.castSucc Fin.castSucc
  η w i := ((∑ a, Polynomial.C (P.η w a) * X ^ a.1) %ₘ
    (toMat (Fin.init P.t) ((P.x (frob w ^ b.deg w)).y.submatrix Fin.castSucc Fin.castSucc) - 1).charpoly).coeff i
def lastRow (y : Mat (n + 1) R) (m : Fin (n + 1)) : R := wt (Fin.init P.t) (.last n) m * y (.last _) m.castSucc
def col (g : F.G) (m : Fin (n + 1)) : R := P.entry m.castSucc (.last _) g
def row (g : F.G) : Fin (n + 1) → R := P.χ (.last _) g • P.lastRow (P.x g⁻¹).y
def corner (g : F.G) : R := (P.x g).e (.last n) * P.χ (.last _) g⁻¹
def quot (g : F.G) : Mat n R := P.χ (.last _) g⁻¹ • toMat (Fin.init P.t) ((P.x g).y.submatrix Fin.castSucc Fin.castSucc)
def colSplit (v : F.Prime) : Fin (n + 1) → R :=
  if Wild v then fun m => -P.k v m.castSucc (.last _) else (P.quot (frob v) - 1)⁻¹.mulVec (P.col (frob v))
def rowSplit (v : F.Prime) : Fin (n + 1) → R := -P.lastRow (uinv P.t (P.k v))
def lastTriple (a : S.H) : R := triple S P.col P.row P.colSplit P.rowSplit P.corner a
end

def tripleAt (P : GPt F n k) (j : Fin n) (a : S.H) : k := ∑ v : S.primes,
  let y := P.loc v (locRep S a v)
  y.e j / minor 0 j y.y - if Wild v.1 then 0 else
    y.y j.succ j.castSucc / y.y j.succ j.succ * P.entry j.castSucc j.succ (frob v.1) / (P.ratio j.castSucc j.succ (frob v.1) - 1)

structure HasChars (P : GPt F n R) (δ : S.Tor (n + 1) →* Rˣ) : Prop where
  wild : ∀ v, Wild v → ∀ g ∈ Dec v, ∀ i, δ (S.emb i (S.loc v.place g)) = P.δ v i g
  roots : ∀ w ∈ S.primes, Deep w → (P.mat (frob w)).charpoly = ∏ i, (X - Polynomial.C (δ (S.emb i (S.loc w.place (frob w)))).1)
  chart : ∀ w ∈ S.primes, Deep w → ∀ i, (δ (S.emb i (S.loc w.place (tau w)))).1 =
    1 + ∑ a, P.η w a * ((δ (S.emb i (S.loc w.place (frob w)))).1 ^ b.deg w - 1) ^ a.1

def ToTorus (P : GPt F n A) (ι : O →+* A) (f : A →+* R) (x : Pt O (S.Tor (n + 1)) R) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : IsCNL B) (j : A →+* B) (g : B →+* R) (δ : S.Tor (n + 1) →* Bˣ), j.Finite ∧ g.comp j = f ∧
    (P.map j).HasChars b S δ ∧ (∀ a, (δ a).1 - 1 ∈ maximalIdeal B) ∧ x = (Pt.ofChr (j.comp ι) δ).map g

def InOrder (P : GPt F n R) (δ : S.Tor (n + 1) →* Rˣ) (I : Ideal R) : Prop :=
  ∀ w ∈ S.primes, Deep w → ∀ i, (δ (S.emb i (S.loc w.place (frob w)))).1 - P.χ i (frob w) ∈ I
def Sep (P : GPt F n R) (w : F.Prime) : Prop := Pairwise fun i l => IsUnit (P.χ i (frob w) - P.χ l (frob w))
end GPt

end ArtinAllFields.Gal
