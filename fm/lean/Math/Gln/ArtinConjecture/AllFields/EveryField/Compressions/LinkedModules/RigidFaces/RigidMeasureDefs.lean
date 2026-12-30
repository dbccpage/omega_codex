import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.XiMeasureDefs
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open ArtinSoluble Iwasawa BlockStep₂
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {O : Type} [CommRing O]

def Cyc (ω : LocallyConstant (ClassGroupModTorsion S) ℤ) : Prop := ∀ g h, F.ε g = F.ε h → ω (toG S g) = ω (toG S h)

def wt (ω : LocallyConstant (ClassGroupModTorsion S) ℤ) (μ : Iwasawa O (ClassGroupModTorsion S)) : Iwasawa O (ClassGroupModTorsion S) :=
  Function.surjInv integral_bijective.2 ((integral μ).comp (.mulLeft ω))

theorem integral_wt (ω φ) (μ : Iwasawa O (ClassGroupModTorsion S)) : integral (wt ω μ) φ = integral μ (ω * φ) :=
  DFunLike.congr_fun (Function.surjInv_eq integral_bijective.2 ((integral μ).comp (.mulLeft ω))) φ

def IsRig (Z Y : Iwasawa O (ClassGroupModTorsion S)) : Prop := ∀ ω, Cyc ω → wt ω Z * Y = Z * wt ω Y

def Moving (L : Iwasawa O (ClassGroupModTorsion S)) : Prop := ∀ h, (∀ ω, Cyc ω → h ∣ wt ω L) → IsUnit h

def IsShift [IsLocalRing O] (χ : F.G →* Oˣ) (μ L : Iwasawa O (ClassGroupModTorsion S)) : Prop :=
  ∀ l, CyclicPatchedModules.IsLetter l → CyclicPatchedModules.integ L l = CyclicPatchedModules.integ μ fun g => l g * χ⁻¹ g.out

open Classical in
def HasMass (μ : Iwasawa O (ClassGroupModTorsion S)) (m : OpenSubgroup S.LevelClassGroup × S.LevelClassGroup → O) : Prop :=
  ∀ (U : OpenSubgroup S.LevelClassGroup) g (l : LocallyConstant (ClassGroupModTorsion S) ℤ), (∀ a, l (ClassGroupModTorsion.mk S a) = if a / g ∈ U then 1 else 0) → m (U, g) = integral μ l

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
