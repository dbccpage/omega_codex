import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.Defs

noncomputable section

namespace PadicSections
namespace G

open B

section Res

variable {k₁ F : Type} [Field k₁] [Field F]

def valuationLiesOverAlong (ι : k₁ →+* F) (O : ValuationSubring k₁) (w : ValuationSubring F) : Prop :=
  ∀ c : k₁, ι c ∈ w ↔ c ∈ O

def grdOneLoc (ι : k₁ →+* F) (O : ValuationSubring k₁) (w : ValuationSubring F)
    (h : valuationLiesOverAlong ι O w) : O →+* w :=
  (ι.comp O.subtype).codRestrict w.toSubring (fun c => (h c).2 c.2)

theorem grdOneLoc_isLocalHom (ι : k₁ →+* F) (O : ValuationSubring k₁) (w : ValuationSubring F)
    (h : valuationLiesOverAlong ι O w) : IsLocalHom (grdOneLoc ι O w h) := by
  constructor
  intro a ha
  obtain ⟨u, hu⟩ := ha
  have h0 : (a : k₁) ≠ 0 := by
    intro h0
    have : ((u : w) : F) = 0 := by
      rw [hu]; change ι (a : k₁) = 0; rw [h0, map_zero]
    exact u.ne_zero (Subtype.ext this)
  have hinv : ι ((a : k₁)⁻¹) ∈ w := by
    rw [map_inv₀]
    have : ((u⁻¹ : wˣ) : w) * (u : w) = 1 := u.inv_mul
    have e : ((u : w) : F) = ι (a : k₁) := by rw [hu]; rfl
    have hm := ((u⁻¹ : wˣ) : w).2
    have : (((u⁻¹ : wˣ) : w) : F) = (ι (a : k₁))⁻¹ := by
      rw [← e]; exact eq_inv_of_mul_eq_one_left (by exact_mod_cast congrArg Subtype.val this)
    rw [← this]; exact hm
  have hO : (a : k₁)⁻¹ ∈ O := (h _).1 hinv
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hO⟩, Subtype.ext (by simp [h0])⟩

def grdOneResHom (ι : k₁ →+* F) (O : ValuationSubring k₁) (w : ValuationSubring F)
    (h : valuationLiesOverAlong ι O w) : IsLocalRing.ResidueField O →+* IsLocalRing.ResidueField w :=
  haveI := grdOneLoc_isLocalHom ι O w h
  IsLocalRing.ResidueField.map (grdOneLoc ι O w h)

def grdOneGood (ι : k₁ →+* F) (O : ValuationSubring k₁) (w : ValuationSubring F) (g : ℤ) : Prop :=
  ∃ h : valuationLiesOverAlong ι O w,
    letI := (grdOneResHom ι O w h).toAlgebra
    IsFunField (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField w) ∧
      IsGenus (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField w) g

end Res

end G
end PadicSections
