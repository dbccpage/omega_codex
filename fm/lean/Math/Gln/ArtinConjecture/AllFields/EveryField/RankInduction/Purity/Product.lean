import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Face
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Modulus
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ProductFormula.Units
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Product
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} [Algebra (ArtinSoluble.L.Op.Witt p) W] {𝔷 : ZetaOperatorFamily 𝔱} {u : 𝔷.Units n S} {r : Bool}

theorem forced (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (hb : b + 2 * D.b ≤ C.k ∨ n < b) : ∀ᶠ S in high A,
    ∀ (k : Type) [Field k] (s : 𝒰 (OO W) D.K n →+* k) (g : C.𝕋₃ (OO W) D.K →+* k) j, RingHom.ker s = (edgeDivisor D (C.c + b) C.edge).locus 𝔶 S →
    C.prod ⊥ (.span {(uT _ _ _).w}) ≤ RingHom.ker g → (∀ a, g (C.in₀ _ _ a) = s (data _ _ n a)) →
    (∀ v i, v.1 ∈ S.primes → g (C.in₁ _ _ ((uT _ _ _).a v i)) = s (C.data₃ _ _ (C.in₁ _ _ ((uT _ _ _).a v i)))) →
    (𝔱.fr C.k' S).Occurs ((𝔱.fr _ S).ord 𝔱.𝔫) (g.comp (C.in₂ _ _).toRingHom) j → g = s.comp (C.data₃ _ _).toRingHom ∧
      ∀ 𝔞 : LevelAlphabet 𝔱 S, 𝔞.Only (g.comp (C.in₂ _ _).toRingHom) (𝔞.val (summand 𝔶 C.c' C.k') (s.comp (C.other _ _).toRingHom)) := ProductFormula₂.forced_edgeDivisor y y' hb

variable (𝔷 C) in
theorem ZetaOperatorFamily.exists_units (y : ∀ c k, c + k ≤ n → MC.SimpleBase A (summand 𝔶 c k)) (y' : MC.SimpleBase A 𝔶) (b) :
    ∀ᶠ S in high A, ∃ u : 𝔷.Units n S, ZetaOperatorFamily.IsUnits u C 𝔶 b := ProductFormula₂.exists_units C 𝔷 y b

end ArtinAllFields.EF.RankInduction₂.Purity₃
