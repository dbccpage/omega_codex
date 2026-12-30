import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.AlternatingCycles.Main
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem Passes.exists_matrix (h : C.Passes L χ w) (hL : IsLayer D L) (hw : Lines D L w c) (sp : ∀ i, c i = i → (w i).Split D.K L) (e) :
    ∃ G : Matrix ι ι C.Ω, pminor G = C.P L C.inc χ w e := PlaceDescent.exists_matrix h hL hw sp e
end Ctx
end ArtinSoluble.G
