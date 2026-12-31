import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Branch
noncomputable section
namespace ArtinAllFields.EF.Rat.CompressionFaces
open ArtinSoluble.CA Gal RankInduction₂ Purity₃ Filter IsLocalRing
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W B R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing B] [IsCNL B] [CommRing R]
  {D : Setting p} {A : D.Cls} {n b m : ℕ} {S T T' : D.K.Lev} {𝔱 : ComplexChoices W D} {𝔶 𝔦 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n}

theorem branch_arc {𝔞 : LevelAlphabet 𝔱 S} (E : 𝔞.Edge A 𝔶 b C 𝔦) (h : 𝔞.AtEdge 𝔶 b C 𝔦) (a : 𝔞.Arc 𝔶 b C 𝔦) :
    letI P m := C.prod (𝔱.family C.k b S (hecke ((blk D b).locus (summand 𝔶 C.c C.k) S)) m) (hecke (Cond.locus {} (summand 𝔶 C.c' C.k') S))
    ∃ β : Branch (𝔱.family n (C.c + b) S (hecke ((blk D (C.c + b)).locus 𝔶 S))) ((blk D (C.c + b)).locus 𝔶 S) 𝔦, haveI := β.prime
      β.Meets C P ∧ (∀ m, ∀ r ∈ P m, a.g (C.in₀ _ _ (uT _ _ n).w) ^ m ∣ a.g r) ∧ ∃ φ : β.B →+* a.R, (∀ r, φ (algebraMap _ _ r) = a.g (C.in₀ _ _ r)) ∧
      ∀ x (c u : 𝒰 (OO W) D.K n), algebraMap _ _ u * β.π x = algebraMap _ _ c → a.s u * residue _ (φ x) = a.s c :=
  E.branch_arc h a

end ArtinAllFields.EF.Rat.CompressionFaces
