import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SummandsAndTwists
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TwoBlockLinking
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble ArtinSoluble.CA Polynomial

section
variable {m : ℕ} {R : Type} [CommRing R]
def scale₃ (c : R) (g : El m R) : El m R := ⟨c • g.y, fun j => c ^ (m - j.1) * g.e j⟩

def twChartBy (a' b : R) (η : Fin (m + 1) → R) (i : Fin (m + 1)) : R :=
  (C b * (1 + (poly η).comp (C a' * (X + 1) - 1)) - 1).coeff i

variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E}
def twBy (P : Sol F m R) (Q : Sol F 0 R) : Sol F m R where
  w := P.w
  δ v g i := Q.δ v g 0 * P.δ v g i
  t := P.t
  c v g := scale₃ ((Q.c v g).y 0 0) (P.c v g)
  x g := scale₃ ((Q.x g).y 0 0) (P.x g)
  η v := twChartBy (Ring.inverse ((Q.x (frob v.1)).y 0 0)) ((Q.x (tau v.1)).y 0 0) (P.η v)
  j v := scale₃ ((Q.j v).y 0 0) (P.j v)
end

variable {p : ℕ} [Fact p.Prime] (O : Type) [CommRing O] (D : Setting p) {n : ℕ} (C : Cut n)

variable (n) in
abbrev Tgt : Type := Ser O (SCo D.K n ⊕ SCo D.K 0)
abbrev Src : Type := Ser O (LCo D.K n ⊕ SCo D.K C.k ⊕ SCo D.K C.k')

def inS : 𝒰 O D.K n →ₐ[O] Tgt O D n := Ser.ev O fun a => Ser.X O (Sum.inl a)
variable (n) in
def inQ : 𝒰 O D.K 0 →ₐ[O] Tgt O D n := Ser.ev O fun a => Ser.X O (Sum.inr a)
def inL : 𝕃 O D.K n →ₐ[O] Src O D C := Ser.ev O fun a => Ser.X O (Sum.inl a)
def inA : 𝒰 O D.K C.k →ₐ[O] Src O D C := Ser.ev O fun a => Ser.X O (Sum.inr (Sum.inl a))
def inB : 𝒰 O D.K C.k' →ₐ[O] Src O D C := Ser.ev O fun a => Ser.X O (Sum.inr (Sum.inr a))
def triv : Tgt O D n →ₐ[O] 𝒰 O D.K n := Ser.ev O (Sum.elim (Ser.X O) 0)
def otherTw : 𝒰 O D.K C.k' →ₐ[O] Tgt O D n :=
  Sol.hom O (twBy ((uS O D.K C.k').map ((inS O D).comp (C.other O D.K))) ((uS O D.K 0).map (inQ O D n)))
def Φ : Src O D C →ₐ[O] Tgt O D n := Ser.ev O (Sum.elim (fun a => inS O D (toLoc O D.K n (Ser.X O a)))
  (Sum.elim (fun a => inS O D (C.constituentSubMap O D.K (Ser.X O a))) fun a => otherTw O D C (Ser.X O a)))

def twists (S : D.K.Lev) (X : Finset D.K.Prime) : Ideal (𝒰 O D.K 0) := Ser.cut O fun _ _ a =>
  IsSol S (Sol.of a) ∧ (Sol.of a).w = 0 ∧ (∀ v g, (Sol.of a).δ v g 0 = 1) ∧ (∀ v g, (Sol.of a).c v g = 1) ∧
    ∀ v ∈ X, ∀ g ∈ Dec v, (Sol.of a).x g = 1
def tgtIdeal (S : D.K.Lev) (X : Finset D.K.Prime) : Ideal (Tgt O D n) :=
  (sols O n S ⊔ tIdeal O D n {C.edge}).map (inS O D) ⊔ (twists O D S X).map (inQ O D n)
def locIdeal : Ideal (𝕃 O D.K n) := locs O D.K n ⊔ .span ((uL O D.K n).t '' {j | j.1 = C.edge})
def srcIdeal (S : D.K.Lev) : Ideal (Src O D C) :=
  (locIdeal O D C).map (inL O D C) ⊔ (sols O C.k S).map (inA O D C) ⊔ (sols O C.k' S).map (inB O D C) ⊔
  .span (Set.range fun a : LCo D.K C.k =>
    inA O D C (toLoc O D.K C.k (Ser.X O a)) - inL O D C (((uL O D.K n).sub C.c C.k).hom O (Ser.X O a))) ⊔
  .span (Set.range fun a : LCo D.K C.k' =>
    inB O D C (toLoc O D.K C.k' (Ser.X O a)) - inL O D C (({ (uL O D.K n).sub C.c' C.k' with w := 0 } : Loc D.K C.k' _).hom O (Ser.X O a)))
def pt (𝔶 : Ideal (𝒰 O D.K n)) : Ideal (Tgt O D n) := 𝔶.comap (triv O D)

end ArtinAllFieldsProofs.TwoBlockLinking
