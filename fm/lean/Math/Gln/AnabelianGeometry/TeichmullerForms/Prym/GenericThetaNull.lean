import Gln.AnabelianGeometry.TeichmullerForms.Prym.Conjugation
import Gln.AnabelianGeometry.TeichmullerForms.Moduli.Fields

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.Prym
open Moduli Siegel

variable {p g : ℕ} [Fact p.Prime] {P : ProfiniteGrp.{0}} (𝒳 : GenericCurve g P) {N : OpenNormalSubgroup P}
  (Λ : Subgroup (Deck N)) {h : ℕ}

def IsGenericNull (θ : (Fin h × Fin 8 ⊕ Fin h × Fin 8 → ℚ_[p]) → 𝒳.F) : Prop :=
  ∀ (η : 𝒳.K →+* ℂ) (C : GaloisCurve ℂ g (Deck N)), (𝒳.curve.level N).MapsTo η C →
    IsPrymNull C.F p Λ fun y => η (𝒳.val (θ y))

end MainClauses.AnabelianReciprocity.Forms.Prym
