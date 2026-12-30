import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.LocalCondition
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.NormalisedFiltration.Statement
namespace ArtinAllFields.EF.RankInduction₂
open Gal
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} {𝔩 : Ideal (𝔹 O D)} (γ : ∀ v : DistinguishedWildPrimes D, Dec v.1.1)

def InSlice (V : ℕ → Ideal (𝔹 O D)) : Prop := ∀ m (v : DistinguishedWildPrimes D) i k, Out (up v.1.1) i k → (uB O D).c v (γ v) i k ∈ V m

theorem LadderSegmentFamilies.ladder_slice (H : LadderSegmentFamilies 𝔜 I) (r : Reached 𝔜 I 𝔩) (hγ : ∀ v, (γ v).1.1 ∈ v.1.1.place.I ∧ D.K.ε (γ v).1 ≠ 1) :
    ∃ V, IsLocal V 𝔩 ∧ InSlice γ V ∧ Always A fun a n b S => ∀ m, Into (I a n b S) V (𝔜.pt a n) b S m :=
  ArtinAllFieldsProofs.GaugedNormalField.ladder_gauge H r γ hγ

end ArtinAllFields.EF.RankInduction₂
