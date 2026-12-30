import Gln.ArtinConjecture.AllFields.BaseChange.Main.InitialPointDefs
import Gln.ArtinConjecture.AllFields.BaseChange.Main.Statement
import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.Main
noncomputable section
namespace ArtinAllFields.BaseChange₃
open ArtinSoluble Iwasawa Fld IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {n : ℕ} {O R : Type} [CommRing O] [IsCoef p O]
  [CommRing R] [IsLocalRing R] {Th : Theory E O}
  {ψ : F.G → ZMod p} {x : Pt O (S.Tor (n + 1)) R} {w : Place p}

theorem largerLevel_exists_not_isOfFinOrder (hw : w ∉ S) : HoldsAtLargerLevel S fun T _ => w ∉ T ∧ ∃ g : F.G, ↑g ∈ w.D ∧ ¬ IsOfFinOrder (T.toCl g) := JBaseChange.eventually_exists_not_isOfFinOrder hw

variable (P : Th.ComplexesTheorems) (C : Th.Congruence)
include P C

section
variable (h : F.IsStep F' ψ) (hψ : ψ ∈ S.homs (ZMod p)) (hS : S.Large) (hS' : (S.above h.le).Large)
  (hsh : ∀ w ∈ S, Van ψ w ∨ w ∈ pPlaces p ∨ w.IsDeep F.G) (hx : Th.IsPointOfSheet x) (ht : S.IsTransverse (S.ratios x.centre) ψ)
  (hs : (S.above h.le).IsSeedPt (bc x h.le).centre)
include hψ hS hS' hsh hx ht hs

theorem on_baseChange₂ : Th.IsPointOfSheet (bc x h.le) := JBaseChange.on_baseChange P C h hψ hS hS' hsh hx ht hs

theorem hecke_baseChange_roots (hw : w ∉ S) (hd : w.IsDeep F.G ∨ Van ψ w) (hc : ∀ i j, i < j → ¬ S.Collides (S.ratios x.centre i j) w)
    {φ : F.G} (hφ : w.IsFrob F.G φ) : ∃ α : Fin (n + 1) → R, (∀ i, α i - x.chr (S.glob i (S.toCl φ)) ∈ maximalIdeal R) ∧
      Th.hecke x (F.prime w) = ∏ i, (1 - Polynomial.C (α i) * Polynomial.X) ∧
      Th.hecke (bc x h.le) (F'.prime w) = ∏ i, (1 - Polynomial.C (α i ^ if ψ φ = 0 then 1 else p) * Polynomial.X) :=
  JBaseChange.hecke_baseChange_eq_prod_roots P C h hψ hS hS' hsh hx ht hs hw hd hc hφ
end

theorem baseChange : Th.BaseChange := JBaseChange.baseChange P C

end ArtinAllFields.BaseChange₃
