import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Bound
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem Ample.separates (h : C.Ample L) (hL : IsLayer D L) (hw : Lines D L w id) (sp : ∀ i, (w i).Split D.K L) (en : enough (rk D L) ≤ Fintype.card ι)
    {η : Bool → C.UnitValuedFunctions} (hη : ∀ e, C.IsChar L (η e) ∧ C.IsFin L (η e) ∧ (C.Unr L (η e) v ∧ C.Unr L (η e) (D.c • v)) ∧ (∀ x, Inert D L x → C.Unr L (η e) x) ∧
      ∀ i, ∀ g ∈ (w i).D, g ∈ L → η e g = 1) (l : Line D v) (gd : D.Good v) (sv : v.Split D.K L) (ne : η false (C.φ v) ≠ η true (C.φ v)) :
    ∃ χ, C.Nice L χ w ∧ (∀ e, C.Reg L (χ * η e)) ∧ ¬ InC (rk D L) (fun e => C.P L C.inc (χ * η e) w e).uncurry ∧
      ∀ e, C.A L (χ * η false) w e ≠ C.A L (χ * η true) w e := 
  TwistRankBound.separates h hL hw sp en (fun e => .of (hη e).1 (hη e).2.1) (fun e => (hη e).2.2.1) (fun e => (hη e).2.2.2.1)
    (fun e => (hη e).2.2.2.2) l gd sv (by simpa only [mark, PlaceDescent.deg_eq_one.2 sv, pow_one] using ne)
theorem Ample.inC (h : C.Ample L) (hL : IsLayer D L) (hw : Lines D L w c) (sp : ∀ i, (w i).Split D.K L) (hχ : C.Passes L χ w) :
    InC (rk D L) (C.A L χ w).uncurry := 
  TwistRankBound.inC_of_spec (TwistRankBound.inC_of_passes h hL hw sp hχ) (Gauge.spec_inj C.inc_injective (C.A L χ w).uncurry)
end Ctx
end ArtinSoluble.G
