import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.MassDefs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.PowerSums.Substitution
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant.Main
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.SelmerDeterminant.Selmer
noncomputable section
namespace ArtinAllFields.EisensteinLadder
open ArtinSoluble Gal Iwasawa IsLocalRing Fld.Lev
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]
  {n : ℕ} {S T : F.Lev} {Th : Theory E O} {𝔰 : Ideal (S.𝔸 O (n + 1))} {V : F.Lev} {θ Ξ : S.BoundedMeasures 𝔰}
  {γ : 𝔾 p → ℤ_[p]} {j : ℕ} {f : 𝔾 p → ℤ} {x : Pt O (S.Tor (n + 1)) R}
variable (P : Th.ComplexesTheorems) (hC : Th.Carries S n)
include P hC

theorem exists_selmer (h : IsChainPt 𝔰) : ∃ Ξ : S.BoundedMeasures 𝔰, IsSelmer Th Ξ :=
  DeterminantLimits.exists_selmer (fills_of_carries P h.f1 h.deep h.large hC) P hC h

theorem IsSelmer.unique (h : IsSelmer Th Ξ) {𝔱 : Ideal (T.𝔸 O (n + 1))} {Ξ' : T.BoundedMeasures 𝔱} (h' : IsSelmer Th Ξ') (L : Th.Levels)
    (hC' : Th.Carries T n) (le : S ≤ T) (le' : T.DeepLE V) [IsLocalRing R] [IsArtinianRing R] (y : Pt O (T.Tor (n + 1) × V.LevelClassGroup) R) (hy : Th.IsPointOfSheet y.fst)
    (ht : y.fst.centre ≤ 𝔱) (hu : T.Unr S y.fst) (y₀ : Pt O (S.Tor (n + 1) × V.LevelClassGroup) R)
    (e : y₀ = y.pull ((S.toTor T _ le_rfl).prodMap (.id _))) (h₀ : Th.IsPointOfSheet y₀.fst) (hs : y₀.fst.centre ≤ 𝔰) :
    Associated (Ξ'.val V y) (Ξ.val V y₀) := DeterminantLimits.unique hC h h' L hC' le le' y hy ht hu y₀ e h₀ hs

theorem IsSelmer.euler (h : IsSelmer Th Ξ) (le : S.DeepLE T) {w : Place p} (hw : w ∉ T) (hd : w.IsDeep F.G) {φ : F.G}
    (hφ : w.IsFrob F.G φ) [IsLocalRing R] [IsArtinianRing R] (y : Pt O (S.Tor (n + 1) × T.LevelClassGroup) R) (hy : Th.IsPointOfSheet y.fst)
    (hs : y.fst.centre ≤ 𝔰) :
    Associated (Ξ.val (T.add w) (y.pull (.prodMap (.id _) (Fld.Lev.lower (S := T) (T := T.add w) fun _ => Or.inl))))
      ((Th.hecke y.fst (F.prime w)).eval (y.snd.chr (T.toCl φ) : R) * Ξ.val T y) := DeterminantLimits.euler hC h le hw hd hφ y hy hs

theorem IsSelmer.mass_mem (h : IsSelmer Th Ξ) (hγ : Axis S γ) (hf : IsTestFn S f) [IsLocalRing R] (hx : Th.IsPointOfSheet x)
    (hs : x.centre ≤ 𝔰) : ∃ (r : ℕ) (w : Fin r → Place p) (i : Fin r → ℕ) (φ : _), Th.IsSubst x w i φ ∧
      mass S γ j f Ξ x ∈ φ.range := PowerSumMasses.PowerSumSubstitution.mass_mem P hC h hγ hf hx hs j

end ArtinAllFields.EisensteinLadder
