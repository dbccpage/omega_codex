import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ParallelPointConditions.PurityAtPoint
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ParallelPointConditions.SeparationAtLift
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
set_option autoImplicit false
noncomputable section
namespace ThetaMeasures.ParallelSeparationAtLift
open ArtinAllFields.EF ArtinAllFields.EF.ParallelLoci ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.RankInduction₂.Purity₃ Filter
open ArtinAllFields.Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : Setting p} {A : D.Cls}
  (X : ParallelLociChoices W A)

theorem z_t {n b : ℕ} (s : IsSeg D 0 n b) : ∀ᶠ S in high A, ∀ j : Fin (n + n + 1),
    (LocalAtP.uP (OO W) D Empty (n + n + 1)).t j ∈ X.B.Z 0 n b S → j.1 = n :=
  high_le ((LocalAtP.Lo.eventually_far_un (X.B.isBase 0 (n + n + 1))).mono fun _ U j hj =>
    ((U.isLocus (LocalAtP.Lo.par_z (a := 0) s.le) (LocalAtP.Lo.z_core.trans U.core)).t_mem j).1 hj)

theorem p_t {n b : ℕ} : ∀ᶠ S in high A, ∀ j : Fin n, (LocalAtP.uP (OO W) D Empty n).t j ∉ X.B.P 0 n b S := by
  filter_upwards [X.isLocus 0 n b] with S L j hj
  exact absurd ((L.t_mem j).1 hj) (by simp [blk])

variable {V : ℕ → Ideal (𝔹 (OO W) D)} (loc : RankInduction₂.IsLocal V (LocalAtP.genericBlockIdeal (OO W) D))
include loc

theorem eventually_calm_of_isTheta {n b : ℕ} (sg : IsSeg D 0 n b) {𝔭 : D.K.Lev → Ideal (LocalAtP.PlainUniversalRingEmpty (OO W) D n)} (F : ParallelLoci.HasParallelBasePoint X.B X.𝔜 0 b 𝔭)
    (into : ∀ᶠ S in high A, ∀ m, X.𝔱.families X.𝔜 0 n b S m ≤ RankInduction₂.hecke (galois V (X.𝔜.pt 0 n) b S m))
    (edge : ∀ᶠ S in high A, ∀ j : Fin n, (LocalAtP.uP (OO W) D Empty n).t j ∈ 𝔭 S →
      ∃ θ, (X.𝔷.zetaAlphabet true S).Cuts ((X.𝔱.fr n S).ord _) ((gen ((edgeDivisor D b j).locus (X.𝔜.pt 0 n) S)).comp (data (OO W) D.K n).toRingHom) θ ∧
        (X.𝔷.zetaAlphabet true S).IsTheta (X.𝔜.pt 0 n) (gen ((edgeDivisor D b j).locus (X.𝔜.pt 0 n) S)) θ) :
    ∀ᶠ S in high A, (X.ctx V).IsRegularParallelLift n b S (𝔭 S) := by
  filter_upwards [exists_isLiftBasePoint X sg F, X.input.output.generic sg, into, edge, apart_at X sg] with S ⟨𝔮, li, P⟩ G I E Ap
  obtain ⟨𝔣, 𝔷, f, ch, le, w, nb, gz⟩ := P.foot
  refine ⟨𝔮, P.nice, li, fun 𝔯 q ge l c => ?_, Ap 𝔣 𝔷 𝔮 f ch w nb le P.nice⟩
  by_cases t : ∃ j, (uS (OO W) D.K n).t j ∈ 𝔯
  swap
  · exact pureAt_of_pure X loc I G (P.pure 𝔯 q ge l c fun j m => t ⟨j, m⟩)
  · obtain ⟨j, tj⟩ := t
    have e := eq_edgeDivisor G.unob f j 𝔯 q ge (l.trans (le.trans w.le)) c tj
    have qY := (Branches₂.nice G.unob (Branches₂.std_blk b)).prime
    have hY := P.pure _ qY le_rfl P.nice.ge (by rw [codim, Ideal.map_quotient_self, Ideal.height_bot]; exact zero_le_one)
      fun j => (G.unob.t_mem (G.unob.at_of_std (Branches₂.std_blk b)) j).1
    have N : Nice ((blk D b).locus (X.𝔜.pt 0 n) S) 𝔯 (X.𝔜.pt 0 n) :=
      ⟨q, ge, l.trans P.nice.le, fun v _ _ e' => (P.nice.avoids v e').imp fun _ => mt (l ·)⟩
    have line := E j (lifts_t li (l tj))
    rw [e] at line
    exact pureAt_edge X loc I G hY N (fun m => ch (w.le (le (l m)))) (gz 𝔯 q ge (l.trans le) c) line

end ThetaMeasures.ParallelSeparationAtLift
