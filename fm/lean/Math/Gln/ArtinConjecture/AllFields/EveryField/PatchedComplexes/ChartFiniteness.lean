import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.FixedFieldDefs
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.WildTowers.Towers
import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.PatchedComplexFiniteness.Main
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.ChartFiniteness.DegreeBound
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh
open CategoryTheory MonoidalCategory _root_.ArtinAllFields.Cx
variable {p N M : ℕ} [Fact p.Prime] {E : ArtinSoluble.ImagQuad p} {F : Fld E} (D : Num F) {S : F.Lev} {A : Type} [CommRing A]
  {R : ℕ → Type} [∀ j, CommRing (R j)] [∀ j, Algebra ℤ_[p] (R j)]

inductive Num.IsFin (y : Datum N (StageRingProduct R) S) : ℕ → Tower N D.K R → Prop
  | ord : IsFin y 1 (D.ordWild y)
  | blk {M : ℕ} (B : Blk N M D.K) (π : Tower M D.K R) (c : ℕ) :
      B.V ⊆ wild p _ → IsTower B.V π → IsSlope p B.V (p ^ c) π → IsFin y (p ^ c) ((D.blkWild y B).obj π)

theorem IsTest.isTower {T} {π : Tower M D.K R} (h : IsTest p T π) : IsTower T π := ArtinAllFieldsProofs.WildTowerComplexes.isTower_of_isTest D h

namespace Num.IsFin
variable {D} {y : Datum N (StageRingProduct R) S} {u : ℕ} {V : Tower N D.K R} (h : D.IsFin y u V) (ok : y.Ok)
include h ok

theorem isTower : IsTower (wild p _) V := by
  cases h with
  | ord => exact ArtinAllFieldsProofs.WildTowerComplexes.isTower_ord D ok
  | blk B π c le t sl => exact ArtinAllFieldsProofs.WildTowerComplexes.isTower_blk D ok B π le t

variable {x : StageRingProduct R →+* A} (ae : FactorsThroughGerm x) {𝒜 : ℕ → Set (Pos D.K)} (h𝒜 : 𝒜 = ⊥ ∨ 𝒜 = ⊤)
include ae h𝒜

theorem betti_charted : ∃ r, Betti (u : A) ((D.cx S x 𝒜).obj ((D.charted y).obj V)) r :=
  ArtinAllFieldsProofs.PatchedComplexPerfect.betti_charted_join D ae (by cases h with
    | ord => exact ArtinAllFieldsProofs.PatchedComplexPerfect.stage_ord_pow D ok h𝒜
    | blk B π c le tw sl => exact ArtinAllFieldsProofs.BlockStagewiseFiniteness.stage_blk D ok h𝒜 B π c le tw sl)

theorem betti : ∃ r, Betti (u : A) ((D.cx S x 𝒜).obj ((D.sharp y).obj V)) r :=
  ArtinAllFieldsProofs.PatchedComplexPerfect.betti_join D ae (by cases h with
    | ord => exact ArtinAllFieldsProofs.PatchedComplexPerfect.stage_ord_pow D ok h𝒜
    | blk B π c le tw sl => exact ArtinAllFieldsProofs.BlockStagewiseFiniteness.stage_blk D ok h𝒜 B π c le tw sl)

theorem perf_charted : Perf (p : A) ((D.cx S x 𝒜).obj ((D.charted y).obj V)) :=
  ArtinAllFieldsProofs.PatchedComplexPerfect.perf_charted_join (u := u) D ae (by cases h with
    | ord => exact ⟨0, (pow_zero p).symm⟩
    | blk B π c le tw sl => exact ⟨c, rfl⟩) (by cases h with
    | ord => exact ArtinAllFieldsProofs.PatchedComplexPerfect.stage_ord_pow D ok h𝒜
    | blk B π c le tw sl => exact ArtinAllFieldsProofs.BlockStagewiseFiniteness.stage_blk D ok h𝒜 B π c le tw sl)
    (ArtinAllFieldsProofs.BlockStagewiseFiniteness.stage_bound D (isTower h ok) ok h𝒜)
theorem perf : Perf (p : A) ((D.cx S x 𝒜).obj ((D.sharp y).obj V)) :=
  ArtinAllFieldsProofs.PatchedComplexPerfect.perf_join (u := u) D ae (by cases h with
    | ord => exact ⟨0, (pow_zero p).symm⟩
    | blk B π c le tw sl => exact ⟨c, rfl⟩) (by cases h with
    | ord => exact ArtinAllFieldsProofs.PatchedComplexPerfect.stage_ord_pow D ok h𝒜
    | blk B π c le tw sl => exact ArtinAllFieldsProofs.BlockStagewiseFiniteness.stage_blk D ok h𝒜 B π c le tw sl)
    (ArtinAllFieldsProofs.BlockStagewiseFiniteness.stage_bound D (isTower h ok) ok h𝒜)
theorem perf_unif : ∃ (k : ℕ) (r : ℤ →₀ ℕ), ∀ i, ArtinAllFields.OperatorCalculus.RankAt (.id A) ((p : A) ^ k • 𝟙 ((D.cx S x 𝒜).obj ((D.sharp y).obj V))) i (r i) :=
  ArtinAllFieldsProofs.PatchedComplexPerfect.perf_unif (u := u) D ae (by cases h with
    | ord => exact ⟨0, (pow_zero p).symm⟩
    | blk B π c le tw sl => exact ⟨c, rfl⟩) (by cases h with
    | ord => exact ArtinAllFieldsProofs.PatchedComplexPerfect.stage_ord_pow D ok h𝒜
    | blk B π c le tw sl => exact ArtinAllFieldsProofs.BlockStagewiseFiniteness.stage_blk D ok h𝒜 B π c le tw sl)
    (ArtinAllFieldsProofs.BlockStagewiseFiniteness.stage_bound D (isTower h ok) ok h𝒜)

end ArtinAllFields.EF.Sh.Num.IsFin
