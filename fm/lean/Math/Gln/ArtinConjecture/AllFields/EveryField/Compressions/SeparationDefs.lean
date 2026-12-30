import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.PurePointDefs
noncomputable section
namespace ArtinAllFields.EF.Rat
open IsLocalRing Gal RankInduction₂
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W R : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [CommRing R] {D : Setting p}

def Thin {M : Type*} [Ring M] (P : Subring M) (val : M → R) (f : M →₀ R) : Prop :=
  let v (x y : M) := f.sum fun T a => a * val (x * T * y)
  ∀ x ∈ P, ∀ y ∈ P, v x y * v 1 1 = v x 1 * v 1 y

variable (𝔱 : ComplexChoices W D) (n b : ℕ) (S : D.K.Lev) (Z : Set ((𝔱.fr n S).Ops 𝔱.𝔫))

structure IsComp [IsLocalRing R] (g : 𝕋 (OO W) D.K n →+* R) (val : (𝔱.fr n S).Ops 𝔱.𝔫 → R) : Prop where
  pt : 𝔱.IsPt n b S g
  noeth : IsNoetherianRing g.range
  ord : (𝔱.fr n S).Has ((𝔱.fr n S).ord _) ((residue R).comp g) (residue R ∘ val)
  on : ∃ e : _ →₀ R, (∀ T ∈ e.support, T ∈ (𝔱.fr n S).polys Z) ∧ (𝔱.fr n S).CutsOutRankOneEigenmodule (𝔱.crit n b S) g e val

def Apart (Y 𝔷 : Ideal (𝒰 (OO W) D.K n)) : Prop := ∀ m : ℕ, ∃ f : (𝔱.fr n S).Ops 𝔱.𝔫 →₀ 𝒰 (OO W) D.K n, ∃ u ∉ 𝔷,
  (∀ T ∈ f.support, T ∈ (𝔱.fr n S).polys Z) ∧
  ∀ (R : Type) [CommRing R] [IsLocalRing R] (x : 𝒰 (OO W) D.K n →+* R) (val), (maximalIdeal R).comap x = Y →
    Y ^ m ≤ RingHom.ker x → IsComp 𝔱 n b S Z (x.comp (data (OO W) D.K n).toRingHom) val →
      (f.sum fun T a => x a * val T) - x u ∈ maximalIdeal R ∧ Thin ((𝔱.fr n S).polys Z) val (f.mapRange x x.map_zero)

end ArtinAllFields.EF.Rat
