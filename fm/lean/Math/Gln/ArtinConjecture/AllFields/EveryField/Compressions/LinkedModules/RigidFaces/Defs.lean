import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Defs
noncomputable section
namespace ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
open Gal RankInduction₂ RankInduction₂.Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {n : ℕ}

structure Column (C : Cut n) (b : ℕ) (𝔶 : Ideal (𝒰 W D.K n)) (S : D.K.Lev) (𝔰 : Ideal (𝒰 W D.K n)) : Prop
    extends Purity₃.Btw ((zeroSetCondition D b .univ).diag.all W n S) 𝔰 𝔶 where
  trunc : summand 𝔰 C.c C.k = summand 𝔶 C.c C.k
  free : ∀ v I J, SameOn 𝔰 v {g | g.1 ∈ v.1.place.I ∧ D.K.ε g = 1} I J → ∀ i : Fin (n + 1), i.1 = C.c' → (i ∈ I ↔ i ∈ J)
  simple : Easy C S (sum C 𝔰) ∨ Purity₃.Simple C S (sum C 𝔰)

abbrev delta (b : ℕ) (𝔶 : Ideal (𝒰 W D.K n)) (S : D.K.Lev) := sat ((zer D b .univ).diag.all W n S) 𝔶

variable [Algebra ℤ_[p] W] {S : D.K.Lev} {𝔱 : ComplexChoices W D} {O : Type} [CommRing O]

structure IsSpot (𝔞 : LevelAlphabet 𝔱 S) (b : ℕ) (𝔶 : Ideal (𝒰 (OO W) D.K n)) (g : 𝒰 (OO W) D.K n →+* O) (𝔮 : Ideal O) (θ : 𝔞.L → O) : Prop where
  prime : 𝔮.IsPrime
  comap : 𝔮.comap g = 𝔶
  frac : ∀ o, ∃ a, ∃ c ∉ 𝔶, g c * o = g a
  val : ∀ l, ∃ a, ∃ c ∉ 𝔶, gen (delta b 𝔶 S) c * 𝔞.val 𝔶 (gen (delta b 𝔶 S)) l = gen _ a ∧ g c * θ l = g a

end ArtinAllFields.EF.Rat.LinkedModules.RigidFaces
