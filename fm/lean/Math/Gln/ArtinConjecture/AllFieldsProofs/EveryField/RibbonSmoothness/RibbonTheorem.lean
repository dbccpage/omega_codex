import Gln.ArtinConjecture.AllFieldsProofs.EveryField.RibbonSmoothness.LevelOneGerm
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.LocalAtP ArtinAllFields.EF.Rat ArtinSoluble ArtinSoluble.CA Filter
open ArtinAllFields.Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] {D : Setting p} {A : D.Cls}
  {n b : ℕ} {X : Ctx W A}

theorem ribbon_full (ok : X.Ok) (s : IsSeg D 0 n b) :
    ∀ᶠ S in high A, IsRibbon (uP (OO W) D Empty n).w (X.C n b · S) (X.PlainLocus n b S) ∧ ∀ m, IsNoetherianRing (_ ⧸ onC X.V S m n b) ∧
      X.C n b m S = (galois X.V (X.𝔜.pt 0 n) b S m).comap (plainToLadder _ D n) ∧
        (X.C n b m S).comap (plainDataHom _ D n) = X.𝔱.families X.𝔜 0 n b S m := by
  refine ribbon_of_level_one ok s ?_
  have far_high : high A ≤ far A := inf_le_left
  filter_upwards [((X.𝔜.base 0 n).eventually_isUnobstructed).filter_mono far_high,
    (smooth_plainToLadder (O := OO W) (D := D) (A := A) (n := n)).filter_mono far_high] with S U sm
  have hA : (blk D b).At (X.𝔜.pt 0 n) := U.at_of_std std_blk'
  have N := U.nice hA
  have p0 : ((p : ℕ) : 𝒰 (OO W) D.K n) ∉ X.Y n b S := fun k => (U.p_mem hA).1 k
  exact plain_one ok.loc U s.le (sm _ N.prime (le_sup_left.trans N.ge) p0)

end ArtinAllFieldsProofs.SmoothnessBaseChangeDescent
