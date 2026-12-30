import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.ExplicitUnit.Interpolation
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

theorem exists_interp : ∃ (V : ∀ v, L.Vec.Vectors (𝔬.M v) .one) (u : (𝔸 W 𝔬.X.H)ˣ) (z : (Af 𝔫.fld)ˣ), ∀ S, Mod 𝔬.X S → ∀ k (x : OneSidedWeightCharacter k 𝔨 S W) T, IsCocycleOnClassicalVectors k 𝔬 S T →
    ∀ a, ArtinAllFields.Cx.part (lv 𝔫 S) a = 1 → x.Has (x.ev (glob _ S u.1) * piece 𝔬 x a) fun n χ y =>
      scal 𝔬 V n χ * y = cube 𝔬 fun r => T r (test (fun g => (χ g).1) (a * ArtinAllFields.Cx.part (wild p 𝔫.fld) z ^ n)) := by
  have := Fact.mk B.seven_le
  obtain ⟨_, _⟩ := EF.Op.EulerCycleRatio.KernelInterpolation.exists_agree p W
  have V (v) := (L.Vec.nonempty_vectors B.seven_le (𝔬.M v) .one).some
  choose u h using ExplicitLocalUnit.exists_unitAt 𝔬 V W
  refine ⟨V, ((IsUnit.prod_univ_iff.2 fun v => (h v).unit).map (Det.pu (𝕆 W) ((wildLev F).mapH 𝔬.X le_rfl))).unit, ExplicitLocalUnit.dil 𝔬, fun S md => ?_⟩
  rw [IsUnit.unit_spec, ExplicitLocalUnit.glob_push]
  exact ExplicitLocalUnit.interp (fun z => by rw [← EF.Op.WittRing.alg_alg, Fits.e_witt, EF.Op.WittRing.coe_alg]) h md

end ArtinAllFields.EF.MC.RankOneMainConjecture
