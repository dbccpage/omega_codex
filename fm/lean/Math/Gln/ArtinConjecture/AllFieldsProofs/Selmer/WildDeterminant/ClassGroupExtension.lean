import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VersalDeformation.Defs
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.WildDeterminant.ClassGroupTorsion
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.WildDeterminant.ModPExtension
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.WildDeterminant.AlgebraicExtension
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.DeterminantWildPart
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinAllFieldsProofs.EventuallyVersal
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)

theorem ext_cl {p : ℕ} [Fact p.Prime] {D : Setting p} {S : D.K.Lev} (hS : S.L1) (hd : S.IsDeep)
    {E : PField p} (L : Dom E) (ψ : (v : WildPrime D.K) → v.1.H →* L) (mem : ∀ v h, ψ v h - 1 ∈ maximalIdeal L)
    (tors : ∀ v h, IsOfFinOrder h → ψ v h = 1) :
    ∃ χ : S.LevelClassGroup →* L, (∀ c, χ c - 1 ∈ maximalIdeal L) ∧ ∀ (v : WildPrime D.K) (h : v.1.H), χ (S.art (S.incl v.1 h)) = ψ v h :=
  ext_alg (tors_cl hS hd) (ext_modp hS hd) L ψ mem tors

end ArtinAllFieldsProofs.DeterminantWildPart
