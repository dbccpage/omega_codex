import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ThetaDeformationDefs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Constituents
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Families.Main
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open CategoryTheory IsLocalRing Gal Filter
open Pat (OO ultraLimitHom StageIndex₂)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls} {n b : ℕ} {S T : D.K.Lev} {𝔱 : ComplexChoices W D}
  {𝔶 𝔰 𝔭 𝔮 : Ideal (𝒰 (OO W) D.K n)} {C : Cut n} {𝔞 : LevelAlphabet 𝔱 S}
namespace LevelAlphabet.Generic
variable (G : 𝔞.Generic A 𝔶 b) {I : ℕ → Ideal (𝕋 (OO W) D.K n)} (hI : I = 𝔱.family n b S (hecke ((blk D b).locus 𝔶 S)))
include G hI

theorem ribbon : IsRibbon (uT _ D.K n).w I (hecke ((blk D b).locus 𝔶 S)) ∧ ((Ideal.Quotient.mk (⨅ m, I m)).comp (𝔱.fr n S).ι).Finite ∧
    ∀ m, IsNoetherianRing (_ ⧸ I m) ∧ rel₀ _ n S ⊔ relWt _ n (blk D b) ≤ I m := PurityFamilies.ribbon G hI

variable (inn : Inner ((blk D b).locus 𝔶 S) 𝔭 𝔶) (pure : (𝔱.fr n S).OrdPure (𝔞.set n) (hecke (Cond.locus {} 𝔶 S)) (hecke 𝔭)) (good : ¬ 𝔞.Bad 𝔶 b 𝔭)
  {R : Type} [CommRing R] [ArtinSoluble.CA.IsCNL R] {s : 𝒰 (OO W) D.K n →+* ResidueField R} (hs : RingHom.ker s = 𝔭) {g : 𝕋 (OO W) D.K n →+* R}
include inn pure good hs

theorem dvd {val} (h : 𝔞.Deforms 𝔶 b (𝔱.crit n b S) s g val) (m) : ∀ r ∈ I m, g (uT _ _ n).w ^ m ∣ g r :=
  PurityFamilies.dvd G inn pure good hI (PurityFamilies.centre_of hs h.ov) h.ker h.has ((PurityFamilies.isTheta_iff G inn pure hs (g := (residue R).comp g) h.ov).1 h.theta) m

theorem exists_deforms (ov : ∀ r, residue R (g r) = s (data _ _ n r)) (k : ∀ m, ∀ r ∈ I m, g (uT _ _ n).w ^ m ∣ g r) :
    ∃ val, 𝔞.Deforms 𝔶 b (𝔱.crit n b S) s g val ∧ 𝔞.Cuts (𝔱.crit n b S) g val := by
  obtain ⟨rl, e, val, on_, supp, V⟩ := PurityFamilies.exists_on G inn pure good hI (PurityFamilies.centre_of hs ov) k
  exact ⟨val, ⟨ov, rl, on_.has, (PurityFamilies.isTheta_iff G inn pure hs (g := (residue R).comp g) ov).2 V.val⟩, e, on_, supp⟩

end LevelAlphabet.Generic
end ArtinAllFields.EF.RankInduction₂.Purity₃
