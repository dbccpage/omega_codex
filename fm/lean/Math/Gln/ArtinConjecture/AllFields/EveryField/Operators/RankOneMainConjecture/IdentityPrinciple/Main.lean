import Gln.ArtinConjecture.AllFields.EveryField.Operators.RankOneMainConjecture.IdentityPrinciple.Points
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

include 𝔬 in
theorem exists_ident (md : Mod 𝔬.X S) (A : Rng p) : ∃ k, 20 ≤ k ∧ ∀ (𝒞 : L.Fam.Coef p) (c : (Iwasawa 𝒞.WW S.LevelClassGroup)ˣ) (a b : 𝔸 A.O S.LevelClassGroup),
    (∀ x : OneSidedWeightCharacter k 𝔨 S A.O, L.Bdry.IsOver (x.ev a) ∧ L.Bdry.IsOver (x.ev b) ∧ ∀ᶠ n in atTop, ∀ ζ χ, x.IsAt n ζ χ →
      algebraMap _ (Ultra ℂ_[p]) (boundaryValueAtZeta ζ (x.ev a)) = 𝒞.isPoint_ultralimitRing.evHom χ c.1 * algebraMap _ _ (boundaryValueAtZeta ζ (x.ev b))) →
    ∃ u, IsUnit u ∧ a = inc _ _ u * b := by
  obtain ⟨d, ne, ψ, has, one, wt⟩ := ArtinAllFields.EF.Op.EulerCycleRatio.WildLevelCharacter.exists_psi B F fun t => if t = 𝔨.s then 20 else 0
  have e := S.desc_toCl (χ := ψ) (Fld.Lev.Has.mono has fun _ m => S.isLevel.pPlaces_subset m)
  refine ⟨20 * d, by omega, fun 𝒞 c a b h => RankOneIdentityPrinciple.ident (χ := fun g => (ψ g).1.1) 𝔫 md.fixed A ((Ints.unr (p := p)).toMonoidHom.comp ((Units.coeHom _).comp (S.desc ψ))) (fun g => ?_)
    (by omega) ⟨10 * d, by omega⟩ (by simpa using wt) (fun g => by rw [← e]; exact Ints.e_unr _) c.isUnit h⟩
  obtain ⟨g, rfl⟩ : ∃ x, S.toCl x = g := toCl_surjective _ _ g
  exact RankOneIdentityPrinciple.isPrincipalUnit_iff.2 (Ideal.mem_of_dvd _ (by simpa [e] using map_dvd (Ints.unr (O := A.O)) (one g)) (Ints.p_mem p A.O))

end ArtinAllFields.EF.MC.RankOneMainConjecture
