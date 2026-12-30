import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.Defs
noncomputable section
namespace ArtinAllFields.EF.BlockStep₂
open Sh IsLocalRing
open ArtinSoluble (UltraRing)
variable {p n M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} {W A : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W] [CommRing A]

variable (W) in
abbrev Rings.ofSt (Λ : Type) [CommRing Λ] [ArtinSoluble.CA.IsCNL Λ] [Algebra ℤ_[p] Λ] [Algebra W Λ] (h : ¬ IsUnit (p : Λ)) : Rings p W where
  R := TruncatedStageRing Λ
  Λ := OO Λ
  st := isSt_st h
  cnl := show ArtinSoluble.CA.IsCNL (UltraRing (UltraRing Λ)) from {}
  pc := show ArtinSoluble.PComplete p (UltraRing (UltraRing Λ)) from .of_mem (maximalIdeal _) <| by
    simpa using map_nonunit (algebraMap (UltraRing Λ) (UltraRing (UltraRing Λ))) _ (map_nonunit (algebraMap Λ (UltraRing Λ)) _ h)
  x := Sh.lim Λ
  lim := isLim_lim Λ

def Step.dropping {C : Ctx F W} {𝔯 : Rings p W} (P : Step C 𝔯 n M) (x : 𝔯.Λ →+* A) : Set (List (Name C.S) →₀ 𝔯.Λ) :=
  {z | P.Drops x (evalWords x (fun ν : Name C.S => P.op x ⊥ (C.katz 𝔯 _ fun g => (ν.l g : 𝔯.Λ))) z)}

open Classical in
def IsCoset {T : F.Lev} (U : OpenSubgroup T.LevelClassGroup) (g : T.LevelClassGroup) (l : LocallyConstant (ClassGroupModTorsion T) ℤ) : Prop := ∀ a, l (ClassGroupModTorsion.mk T a) = if a / g ∈ U then 1 else 0

end ArtinAllFields.EF.BlockStep₂
