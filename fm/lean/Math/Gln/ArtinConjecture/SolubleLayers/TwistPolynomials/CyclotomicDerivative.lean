import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.CyclotomicDerivative.Main
namespace ArtinSoluble.G
open R Charts
set_option linter.unusedSectionVars false
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L L' L'' : LimitField p} {ι ι' σ B : Type} [CommRing B]
  {χ χ' χ'' η : C.UnitValuedFunctions} {w : ι → Place p} {w' : ι' → Place p} {c : ι → ι} {π : ι' → ι} {v : Place p} {W Z F : Set (Place p)}
variable [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
namespace Ctx
theorem Sees.up [Fintype σ] {η : σ → C.UnitValuedFunctions} (h : C.Sees L Z v) (hL : IsFld D L) (hi : Inert D L v) (r : RealExt D L L') (d : C.Dual L L' η)
    (u : ∀ x, Inert D L x ∨ x ∈ Z → x.Unram L L') {q} (hq : q ∈ v.prime L) :
    (v.Split L L' → (∀ z ∈ Z, deg L L' z = L'.toSubgroup.relIndex L) → C.Sees L' Z q ∧ C.Steep L L' q) ∧
    (deg L L' v = L'.toSubgroup.relIndex L → (∀ z ∈ Z, z.Split L L') → C.Sees L' Z q) := by
  choose z hz χ gz P an dv using h
  have U (e) := CyclotomicDerivative.up hL hi r d (fun x a => u x (.inl a)) (u _ (.inr (hz e))) hq (gz e) (P e) (an e) (dv e)
  exact ⟨fun a b => ⟨fun e => ⟨_, hz e, (U e).1 (.inl ⟨a, b _ (hz e)⟩)⟩, fun e => (U e).2 a (b _ (hz e))⟩,
    fun a b e => ⟨_, hz e, (U e).1 (.inr ⟨a, b _ (hz e)⟩)⟩⟩
theorem sees_layer (C : Ctx D) (hL : IsLayer D L) (l : Line D v) (hi : Inert D L v) (sv : v.Split D.K L) {z} (lz : Line D z) (gz : D.Good z)
    (sz : z.Split D.K L) : C.Sees L (z.prime D.K) v :=
  CyclotomicDerivative.sees_layer C hL l hi sv lz gz sz
theorem exists_seesAll (C : Ctx D) (hL : IsLayer D L) (hw : Lines D L w c) (sp : ∀ i, c i = i → (w i).Split D.K L) (hF : Bdd F) :
    ∃ Z, C.SeesAll L Z w ∧ ∀ z ∈ Z, New F z ∧ z.Split D.K L :=
  CyclotomicDerivative.exists_seesAll C hL hw sp hF
theorem exists_steep (C : Ctx D) (hL : IsLayer D L) (hw : Lines D L w c) {i} (hi : c i = i) (sp : (w i).Split D.K L) (e) :
    ∃ χ, C.Passes L χ w ∧ C.Anti L χ ∧ C.coef L (χ * C.cyc) e {w i} ∣ C.ζ - 1 :=
  CyclotomicDerivative.exists_steep C hL hw hi sp e
end Ctx
end ArtinSoluble.G
