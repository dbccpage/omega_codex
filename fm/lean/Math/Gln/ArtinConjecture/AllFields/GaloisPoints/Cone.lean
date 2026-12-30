import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeArrows
import Gln.ArtinConjecture.AllFields.GaloisPoints.ConeDefs
import Gln.ArtinConjecture.AllFields.GaloisPoints.ArrowsWithCharts
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SelmerRankBound.ColumnSplitting
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SelmerRankBound.PrincipalUnitOrder
import Gln.ArtinConjecture.AllFieldsProofs.GaloisPoints.SelmerRankBound.SelmerFlag
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev}
  {A R R' k : Type} [CommRing A] [IsCNL A] [CommRing R] [Algebra A R] [CommRing R'] [Field k] [Algebra A k] {P : GPt F (n + 1) R}

theorem GPt.trunc_map (P : GPt F (n + 1) R) (f : R →+* R') : (P.map f).trunc b = (P.trunc b).map f :=
  ArtinAllFieldsProofs.YCone.map_trunc P f

section
variable (h0 : P.t (.last n) = 0)
include h0
theorem IsFlagged.trunc (h : IsFlagged S A P) : IsFlagged S A (P.trunc b) ∧ ∀ v i g, (P.trunc b).δ v i g = P.δ v i.castSucc g :=
  ArtinAllFieldsProofs.YCone.isFlagged_trunc h0 h
theorem IsPt.trunc (h : IsPt b S A P) : IsPt b S A (P.trunc b) :=
  ArtinAllFieldsProofs.YCone.pt_trunc h0 h
theorem IsLocPt.trunc [IsCNL R] (h : IsLocPt b S P) : IsLocPt b S (P.trunc b) :=
  ArtinAllFieldsProofs.YCone.locPt_trunc h0 h
theorem IsFlagged.exists_last (h : IsFlagged S A P) : ∃ χ : F.G →* Rˣ, ∀ g, χ g = P.χ (.last _) g ∧ ∀ v, P.δ v (.last _) g = χ g :=
  ArtinAllFieldsProofs.YCone.last_char h0 h

theorem IsFlagged.exists_arrows (h : IsFlagged S A P) : ∃ M : MatRep F.G (Fin (n + 1)) R, ⇑M = P.quot ∧ ((p : A) ∈ nonunits A → M.IsRep A S.set) ∧
    P.col ∈ M.cocycles A S.set ∧ IsArrow A S M.dual P.row P.rowSplit true ∧ IsCorner A S P.col P.row P.corner ∧
    ∀ v, Wild v → up v = false → ∀ g ∈ Dec v, P.col g = (M g).mulVec (P.colSplit v) - P.colSplit v := ConeArrows.arrows h0 h
end

theorem IsLocPt.col_split {P : GPt F (n + 1) A} (h : IsLocPt b S P) (f : A →+* R) (h0 : f (P.t (.last n)) = 0) {w} (hw : Deep w)
    (hu : IsUnit ((P.map f).quot (frob w) - 1)) {g} (hg : g ∈ Dec w) :
    (P.map f).col g = ((P.map f).quot g).mulVec ((P.map f).colSplit w) - (P.map f).colSplit w :=
  ArtinAllFieldsProofs.YCone.split_col h f h0 hw hu hg

variable {z : Point (Y (n + 1) b S)} {M : MatRep F.G (Fin (n + 1)) z.k} (hM : ⇑M = z.pt.quot)
include hM
theorem plain_quot (hp : (p : Y (n + 1) b S) ∈ z.ker) (ht : ∀ j, z.pt.t j = 0 ↔ j = .last n) (hs : z.pt.Spans) {v} (hv : Wild v)
    (hi : z.pt.Indep v) : Plain M :=
  ArtinAllFieldsProofs.YCone.plain hM hp ht hs hv hi
theorem selmerCorank_quot_le (h0 : I0 _ b S ≤ z.ker) (hS : S.IsDeep) (hd : ∀ w ∈ S.primes, Deep w → (M (frob w) - 1).det ≠ 0) :
    selmerCorank (Y (n + 1) b S) S M ≤ ∑ i : Fin (n + 1), z.corank i.castSucc (.last _) :=
  ArtinAllFieldsProofs.YCone.quot_le hM h0 hS hd

end ArtinAllFields.Gal
