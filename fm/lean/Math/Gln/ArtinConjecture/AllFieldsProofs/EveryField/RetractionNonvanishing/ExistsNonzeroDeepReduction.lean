import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.RepresentationHypotheses
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RetractionNonvanishing.VisibleExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option linter.unusedSectionVars false
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.RetractionZeroLocus.FamilySpecialization
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂ ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing ArtinAllFields.EF.MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
variable {p : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] {E : ImagQuad p} {B : Base p} {F : Fld E} [B.Over F.G] {u : B.PrimesAboveP F.K} {𝒯 : Torus u.K}
  {t : Bool} {R ν : Type} [CommRing R] [IsCNL R] [PComplete p R] [Fintype ν] [DecidableEq ν] {X S : F.Lev}
  {j : CompletedUnramifiedIntegers p u.K →+* R}
variable {x : MatRep F.G ν R} {A : Type} [CommRing A] {f : Iwasawa (𝕆 R) 𝒯.G →+* A} {c : Half u × ν → Form u.K.fixingSubgroup ν A}

variable (t j) in
theorem exists_nonzero_d_retr (h : Good X S x) (k : IsHalf x f c) (fld : IsField A)
    (irr : Submodule.span A (Set.range (x.map (f.comp (algebraMap R _)))) = ⊤)
    (hRep : ∀ {T : F.Lev} (r : Retr 𝒯 X T), Small T x → (r.rep x).IsRep (𝕀 R 𝒯.G) T.set)
    (hHere : ∀ {T : F.Lev} (r : Retr 𝒯 X T), cpt (r.rep x) u = (locTw 𝒯.π (cpt x u)).map (Iwasawa.mapCoeff _ PowerSeries.C))
    (hAway : ∀ {T : F.Lev} (r : Retr 𝒯 X T) {v}, v ≠ u → cpt (r.rep x) v = (atInf x v).base _)
    (hPos : ∀ {S : F.Lev}, Small S x → ∀ v : B.PrimesAboveP F.K,
      AtEdge (𝕆.of R) (atInf x v) ∧ IsPos t (PowerSeries.C.comp (j.comp (CharacterCase.CharacterBoundary.unr u.K))) (𝕆.of R) (atInf x v) (away t j x v))
    (hU : ∀ᶠ T in mods X S, Nonempty (TameUnramifiedRetraction 𝒯 X S T)) :
    ∀ᶠ T in mods X S, S.DeepLE T ∧ ∃ r : CyclotomicRetraction 𝒯 X S T, r.1.xi t j x f c ≠ 0 :=
  exists_nonzero_d_of t j h k fld (nonempty_d hU) fun _ r d =>
    ⟨RepIn.rep_isRep hRep h d.le r.1, RepIn.rep_tames h d.le, RepIn.rep_irr fld irr r.1,
      RepIn.rep_isReg fld h k hHere hAway r.1, RepIn.rep_aux fld h r.1, RepIn.rep_cond t j fld h k hHere hAway hPos r.1⟩

end ArtinAllFieldsProofs.RetractionZeroLocus.FamilySpecialization
