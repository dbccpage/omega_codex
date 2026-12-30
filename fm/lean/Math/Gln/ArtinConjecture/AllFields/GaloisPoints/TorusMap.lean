import Gln.ArtinConjecture.AllFields.GaloisPoints.Cone
import Gln.ArtinConjecture.AllFields.GaloisPoints.Restriction
import Gln.ArtinConjecture.AllFields.Monodromy.InitialPointLemmas
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusPoints.GlobalCharacter
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusLocalMinors.Flag
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.TorusLocalMinors.FirstOrderTerm
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {O A R R' : Type} [CommRing O] [PComplete p O] [CommRing A] [IsCNL A] [CommRing R] [CommRing R'] {ι : O →+* A} {f : A →+* R}
open Polynomial

section
variable {P : GPt F n A} {x x' : Pt O (S.Tor (n + 1)) R}
theorem GPt.ToTorus.map (hx : P.ToTorus b S ι f x) (g : R →+* R') : P.ToTorus b S ι (g.comp f) (x.map g) :=
  ArtinAllFieldsProofs.YTorus1.toTorus_map hx g
theorem GPt.ToTorus.chars (hp : (p : A) ∈ nonunits A) (hx : P.ToTorus b S ι f x) :
    (P.map f).HasChars b S x.chr ∧ x.comp (algebraMap O _) = f.comp ι :=
  ArtinAllFieldsProofs.YTorus1.toTorus_chars hp hx

variable (h : IsLocPt b S P) (hS : S.IsDeep)
include h hS

theorem IsLocPt.existsUnique_torus (ι : O →+* A) (f : A →+* R) (r : F.Prime → Fin (n + 1) → R)
    (hr : ∀ w ∈ S.primes, Deep w → ((P.map f).mat (frob w)).charpoly = ∏ i, (X - Polynomial.C (r w i))) :
    ∃! x, P.ToTorus b S ι f x ∧ ∀ w ∈ S.primes, Deep w → ∀ i, x.chr (S.emb i (S.loc w.place (frob w))) = r w i :=
  ArtinAllFieldsProofs.YTorus1.existsUnique_torus h hS ι f r hr
theorem IsLocPt.toTorus_comp {A' : Type} [CommRing A'] [IsCNL A'] (φ : A →+* A') [IsLocalHom φ] (f : A' →+* R) :
    (P.map φ).ToTorus b S (φ.comp ι) f x ↔ P.ToTorus b S ι (f.comp φ) x :=
  ArtinAllFieldsProofs.YTorus1.toTorus_comp h hS φ f
theorem IsLocPt.existsUnique_inOrder (ι : O →+* A) (f : A →+* R) (I : Ideal R) [HenselianRing R I] (ht : ∀ j, f (P.t j) ∈ I)
    (hd : ∀ w ∈ S.primes, Deep w → (P.map f).Sep w) : ∃! x, P.ToTorus b S ι f x ∧ (P.map f).InOrder S x.chr I :=
  ArtinAllFieldsProofs.YTorus1.existsUnique_inOrder h hS ι f I ht hd
theorem IsLocPt.toTorus_sum (ι : O →+* A) (h0 : P.t = 0) (χ : Fin (n + 1) → F.G →* Aˣ) (hχ : ∀ i g, χ i g = P.χ i g) :
    (∀ i, S.Has (χ i)) ∧ P.ToTorus b S ι (.id A) (Pt.ofChr ι (S.sum χ)) ∧ P.InOrder S (S.sum χ) ⊥ :=
  ArtinAllFieldsProofs.YTorus1.toTorus_sum h hS ι h0 χ hχ

variable (hx : P.ToTorus b S ι f x)
include hx
theorem IsLocPt.torus_det : ArtinAllFields.tors O _ ≤ RingHom.ker x ∧ ∀ a ∈ S.U, x.chr (fun _ => a) = 1 :=
  ArtinAllFieldsProofs.YTorus1.torus_det h hS hx

variable [IsLocalRing R] (ht : ∀ j, f (P.t j) ∈ maximalIdeal R) (ho : (P.map f).InOrder S x.chr (maximalIdeal R))
include ht ho
theorem IsLocPt.exists_deep_flag {w} (hw : w ∈ S.primes) (hd : Deep w) (hs : (P.map f).Sep w) :
    ∃ k, IsUni false k ∧ ∀ g ∈ Dec w, (unipotentConj (P.map f).t k ((P.map f).x g)).y ∈ Gal.tri n R true ∧
      ∀ i, (unipotentConj (P.map f).t k ((P.map f).x g)).y i i = x.chr (S.emb i (S.loc w.place g)) :=
  ArtinAllFieldsProofs.YTorus2.exists_flag_deep h hx ht ho hw hd hs
theorem IsLocPt.torus_cut (j : Fin n) {a} (ha : a ∈ S.U) (hs : ∀ w : S.primes, Deep w.1 → S.proj w a = 1 ∨ (P.map f).Sep w) :
    ∃ γ, (x.chr fun i => if j.succ ≤ i then a else 1).1 - 1 = f (P.t j) * γ ∧
      residue R γ = (P.map ((residue R).comp f)).tripleAt S j a :=
  let ⟨γ, _, _, _, e, hres, _⟩ := ArtinAllFieldsProofs.YTorus2.cut_full h hS hx ht ho j ha hs
  ⟨γ, e, hres⟩
end

theorem IsLocPt.torus_last [IsLocalRing R] {P : GPt F (n + 1) A} {x : Pt O (S.Tor (n + 2)) R} (h : IsLocPt b S P) (hS : S.IsDeep)
    (hx : P.ToTorus b S ι f x) (ht : ∀ j, f (P.t j) ∈ maximalIdeal R) (ho : (P.map f).InOrder S x.chr (maximalIdeal R))
    {a} (ha : a ∈ S.U) (hs : ∀ w : S.primes, Deep w.1 → S.proj w a = 1 ∨ (P.map f).Sep w) :
    f (P.t (.last n)) ^ 2 ∣ (x.chr (S.emb (.last _) a)).1 - 1 - f (P.t (.last n)) * (P.map f).lastTriple S a ∧
      residue R ((P.map f).lastTriple S a) = (P.map ((residue R).comp f)).tripleAt S (.last n) a :=
  ArtinAllFieldsProofs.YTorus2.last h hS hx ht ho ha hs

end ArtinAllFields.Gal
