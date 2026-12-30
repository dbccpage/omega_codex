import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Main
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.InductionSteps
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Statement
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
namespace ArtinAllFields.EF.RankInduction₂.Purity₃
open Gal Filter
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : Setting p} {A : D.Cls}
  {a n k b : ℕ} {S : D.K.Lev} {𝔱 : ComplexChoices W D}

theorem Input.pureSteps {𝔷 : ZetaOperatorFamily 𝔱} {𝔜 : Chain (OO W) A} (h : Input 𝔜 𝔷) (s : IsSeg D a n b) :
    ∀ᶠ S in high A, 𝔱.PureSteps ((𝔷.zetaAlphabet true S).set n) (𝔜.pt a n) b := by
  filter_upwards [𝔱.pureSteps 𝔷.𝒪 (𝔜.base a n) b, h.output.generic s] with S H g
  have kz : (𝔷.zetaAlphabet true S).HasKatz 𝔷.𝒪 S := 𝔷.hasKatz (TowerConstituents.deep g.toReady) g.large (.refl S) (fun m => g.large.l2 (Ideal.mem_sup_left m)) _
  exact H _ (Set.forall_mem_range.2 ((𝔷.zetaAlphabet true S).letter n)) (fun a => (kz a.1 a.2).elim fun l h => ⟨_, ⟨l, rfl⟩, h n⟩) g.line

end ArtinAllFields.EF.RankInduction₂.Purity₃
