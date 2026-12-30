import Gln.ArtinConjecture.AllFields.BaseChange.Main.Defs
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
namespace ArtinAllFields.EisensteinLadder.LinkLocus
open ArtinSoluble Iwasawa IsLocalRing Fld BaseChange₃
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {O : Type} [CommRing O] [IsCoef p O] {n : ℕ} {S T U : F.Lev}

structure OnLinkLocus (𝔭 : Ideal S.Λ) : Prop where
  prime : 𝔭.IsPrime
  p_mem : (p : S.Λ) ∈ 𝔭
  zeta_mem : S.zeta ∈ 𝔭
  zeta'_mem : S.zeta' ∈ 𝔭

def Normal (𝔭 : Ideal S.Λ) : Prop := ∀ 𝔮 ≤ 𝔭, OnLinkLocus 𝔮 → 𝔮.height ≤ 4 → S.IsLink 𝔮

variable (𝔭 𝔭' : Ideal (Iwasawa O S.LevelClassGroup))
def zp : Ideal S.Λ := 𝔭.comap (mapCoeff S.LevelClassGroup (padicIntHom p O))
def raise (h : S ≤ T) : Ideal (Iwasawa O T.LevelClassGroup) := 𝔭.comap (push O (Lev.lower h))
def IsLinkLocusPrime : Prop := 𝔭.IsPrime ∧ OnLinkLocus (zp 𝔭)
def Joined : Prop := ∃ 𝔤, IsLinkLocusPrime 𝔤 ∧ 𝔤 ≤ 𝔭 ∧ 𝔤 ≤ 𝔭'

end ArtinAllFields.EisensteinLadder.LinkLocus
