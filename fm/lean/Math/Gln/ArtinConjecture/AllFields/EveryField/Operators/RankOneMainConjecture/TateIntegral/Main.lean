import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.TateIntegral.LocalUnit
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

theorem exists_tate : ∃ G : (𝔸 W 𝔬.X.H)ˣ, ∀ S, Mod 𝔬.X S → ∀ k (x : OneSidedWeightCharacter k 𝔨 S W), x.Has (x.ev (glob _ S G.1)) fun _ χ y =>
    ∀ (I : Type) [Fintype I] (a : I → (Af 𝔫.fld)ˣ) (s : I → ℂ_[p]), IsReps a → (∀ i, IsSer 𝔬 (test (fun g => (χ g).1) (a i)) (s i)) → IsPartialLValueAtZero B χ (y * ∑ i, s i) :=
  ⟨RankOneTateIntegral.unit 𝔬 W, fun _ md _ => RankOneTateIntegral.has_unit 𝔬 W md⟩

end ArtinAllFields.EF.MC.RankOneMainConjecture
