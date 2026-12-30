import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.UniversalTwists
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GaussRing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.Defs

noncomputable section
namespace ArtinSoluble.R
open Polynomial

variable {p : ℕ} [Fact p.Prime] {D : Setting p}

variable (D) in
structure Slice extends SliceRing p D.d where
  H : Place p → Λ[X]
  Hplus : Marked p → Λ[X]
  Hminus : Marked p → Λ[X]
  δ : Marked p → Λ
  n : ℕ
  Θ : Bool → Bool → ∀ S : Set (Place p), Iwasawa Λ (Cl D.K.toSubgroup S)
  HL : D.Layer → Place p → Λ[X]
  ΘL : Bool → ∀ (L : D.Layer) (S : Set (Place p)), Iwasawa Λ (Cl L.U.toSubgroup S)

namespace Slice

variable (X : Slice D)

abbrev V : MatRep D.GK (ZMod p) X.Λbar := D.V₀.map X.axis₀

def sys (t b : Bool) : System D.K.toSubgroup X.Λ :=
  ⟨X.Θ t b, fun w => D.eulerPoly b (D.someFrob D.K le_rfl w) (X.H w)⟩

def layerMeasureSystem (t : Bool) (L : D.Layer) : System L.U.toSubgroup X.Λ :=
  ⟨X.ΘL t L, fun w => D.eulerPoly false (D.someFrob L.U L.le_K w) (X.HL L w)⟩

@[simp] theorem sys_meas (t b : Bool) : (X.sys t b).meas = X.Θ t b := rfl
@[simp] theorem layerMeasureSystem_meas (t : Bool) (L : D.Layer) : (X.layerMeasureSystem t L).meas = X.ΘL t L := rfl

end Slice
end ArtinSoluble.R
