import Gln.ArtinConjecture.AllFields.EveryField.Compressions.Faces.MeasureDivisibilityDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ZetaAlphabetDefs
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble.CA Gal RankInduction₂ Purity₃ Filter IsLocalRing
open Pat (OO)
open MC (𝔸 co)
open LocalAtP (meas)
variable {p : ℕ} [Fact p.Prime] {W B R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing B] [IsCNL B] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b m : ℕ} {S T T' : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}
variable [Algebra (ArtinSoluble.L.Op.Witt p) W] (𝔷 : ZetaOperatorFamily 𝔱)

variable (n S) in
abbrev coef (κ : 𝔷.Kind) (T : D.K.Lev) : OpenSubgroup T.LevelClassGroup × T.LevelClassGroup × ℤ → (𝔱.fr n S).Ops 𝔱.𝔫 := fun c => 𝔷.op n S (κ, ⟨T, c.1, c.2.1, c.2.2⟩)

structure Other (J 𝔮 : Ideal (𝕋 (OO W) D.K n)) (a : (𝔱.fr n S).Ops 𝔱.𝔫 → 𝕋 (OO W) D.K n) : Prop where
  one : a 1 ∉ 𝔮
  th : ∀ X, (𝔱.fr n S).IsLetter X → (𝔱.fr n S).Th J X (a X) (a 1)
  reg : ∀ κ T, 𝔷.X κ ⊔ S ≤ T → ∀ N ∈ [⊥, CommGroup.torsion T.LevelClassGroup], 𝔷.Reg S κ T N →
    ∀ (B : Type) [CommRing B] [IsCNL B] [IsDomain B] (g : 𝕋 (OO W) D.K n →+* B) (μ ν : 𝔸 B T.LevelClassGroup), IsLocalHom g → RingHom.ker g = 𝔮 →
    (∀ c, meas μ c = g (a (coef n S 𝔷 κ T c))) → (∀ (U : OpenSubgroup T.LevelClassGroup) a k, N ≤ U → co (μ * ν) U a k = 0) → ∀ (U : OpenSubgroup T.LevelClassGroup) a k, N ≤ U → co ν U a k = 0

end ArtinAllFields.EF.Rat.CompressionFaces
