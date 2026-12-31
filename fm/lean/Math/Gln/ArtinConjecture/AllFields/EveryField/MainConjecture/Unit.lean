import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Eigenvalues
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Theta
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.MeasureSystem
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.EigenvalueSystem
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.MainConjecture
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Characters.Statement
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter RankInduction₂
open Gal (frob wildLev Wild GPt)
open Pat (OO ultraLimitHom StageIndex₂ StageUltrafilter₃)
open ArtinSoluble.L.Op (Witt)
variable {p n : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {W U R R' : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing U] [CommRing R]
  [CommRing R'] {S : F.Lev} {𝔣 : Frame W n S} {𝔫 : Sh.Num F} {θ : 𝔣.Ops 𝔫 → R}
variable {B : L.Base p} {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) [Algebra (Witt p) W] [IsCNL R] [PComplete p R] [IsCNL R']

theorem FieldChoices.isEig_one : 𝔬.patchedTheta.IsEig (n := 0) (Q := wildLev F) 1 1 (𝔬.one W) :=
  MainConjecturePropagation.ThetaPropagation.RankOneTheta.ThetaEigenvalueSystem.isEig (𝔬 := 𝔬) (IsScal.p_mem (O := W)) (Classical.epsilon_spec (MainConjecturePropagation.ThetaPropagation.RankOneTheta.ThetaEigenvalueSystem.exists_isOne 𝔬 (IsScal.p_mem (O := W))))
theorem FieldChoices.isSelmer_one [Ints p W] [Fits p W] [B.Over F.G] : IsSelmer B 𝔨.s Ints.unr 𝔬.X 𝔬.X (1 : MatRep F.G Unit W) (𝔬.one W) := RankOneMainConjecture.isSelmer 𝔬 W

end ArtinAllFields.EF.MC
