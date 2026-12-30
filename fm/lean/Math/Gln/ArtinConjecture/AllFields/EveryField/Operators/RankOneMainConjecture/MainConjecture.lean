import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.LocalUnitDescent
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.Interpolation
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.Main
import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.XiValues.FarValues
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.MC.RankOneMainConjecture
open ArtinSoluble hiding eps
open ArtinSoluble.CA IsLocalRing Filter
open Gal (wildLev frob)
open ArtinSoluble.L (Chars)
open ArtinSoluble.L.Op (Witt)
open ArtinAllFields.Cx (Af wild)
open ArtinAllFields.EF.Op.EulerCycleRatio (boundaryValueAtZeta evZ)
open ArtinAllFields.EF.Op.EulerCycleRatio.RatioDeterminant (rc lv)
variable {p k : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {𝔫 : Sh.Num F} {B : L.Base p} [B.Over F.G] {𝔨 : GlobalChoices₂ B} (𝔬 : FieldChoices 𝔨 𝔫) {S : F.Lev}
  (V : ∀ v, L.Vec.Vectors (𝔬.M v) .one)

variable (W : Type) [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (Witt p) W] [Ints p W] [Fits p W]

theorem isSelmer : IsSelmer B 𝔨.s Ints.unr 𝔬.X 𝔬.X (1 : MatRep F.G Unit W) (𝔬.one W) := by
  obtain ⟨V, u, z, hu⟩ := exists_interp 𝔬 W
  obtain ⟨G, hG⟩ := exists_tate 𝔬 W
  obtain ⟨A, b, hb⟩ := exists_xi 𝔬 V W
  obtain ⟨c, un, H⟩ := descend A b
  refine ⟨_, (G * u)⁻¹.isUnit.mul un, fun S md => ?_⟩
  obtain ⟨v, un, e⟩ := formula 𝔬 V md (hu S md) (hG S md) A (hb S md)
  refine (H S _ _ v un e).imp fun v => And.imp_right fun e => ?_
  have one := congrArg (glob _ S) (G * u).inv_mul
  simp only [Units.val_mul, map_mul, map_one] at one ⊢
  linear_combination glob _ S (G * u)⁻¹.1 * e - 𝔬.one W S * one

end ArtinAllFields.EF.MC.RankOneMainConjecture
