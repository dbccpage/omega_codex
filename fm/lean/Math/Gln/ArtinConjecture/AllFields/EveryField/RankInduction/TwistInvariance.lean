import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Twists.Point
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Twists.LogDerivatives
namespace ArtinAllFields.EF.RankInduction₂
open Gal
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev}

theorem ComplexChoices.twist_family (𝔱 : ComplexChoices W D) {𝔶 : Ideal (𝒰 (OO W) D.K n)} (y : IsBase A 𝔶) (hS : D.IsLevel A.set S) (U : IsUnobstructed₃ 𝔶 S) (hb : b + 2 * D.b ≤ n)
    {ψ} (h : ψ ∈ S.homs (OO W)) (h0 : ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ψ g = 0) {d} (hd : d ∈ Tan (.id (OO W) (𝕋 (OO W) D.K n)) ∅)
    (e : (uT (OO W) D.K n).map d = (uT (OO W) D.K n).tw (algebraMap (OO W) _ ∘ ψ)) (m) :
    ∀ r ∈ 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)) m, d r ∈ 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)) m := fun r hr => by
  have dp : S.IsDeep := fun w h => (hS.2 w h).imp_right fun h => ⟨A.moving w h, fun _ m => (A.split w h m.1).2⟩
  simp only [ComplexChoices.family, Ideal.mem_iInf]
  intro R _ l g P no J w
  refine HeckeTwists.der_mem (b := b) (HeckeTwists.sc W) U h h0 hd e (fun r k => ?_) (isNoetherianRing_of_ringEquiv _ g.quotientKerEquivRange.symm) (fun t ne r k => ?_)
    (fun f a z e => a.family 𝔱 z dp hb (HeckeTwists.nat_not_mem U (NeZero.ne p)) e m) ((Ideal.ker_le_comap g).trans J.le) hr
  · simp only [ComplexChoices.family, Ideal.mem_iInf] at k
    exact k R _ l g P no J w
  have u : IsUnit (g t) := by_contra fun k => HeckeTwists.nat_not_mem U ne (J.le k)
  exact u.mul_right_eq_zero.1 ((g.map_mul _ _).symm.trans k)

end ArtinAllFields.EF.RankInduction₂
