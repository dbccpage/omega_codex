import Gln.ArtinConjecture.AllFields.EveryField.Companions.ParallelLocusDefs
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF Filter

theorem centre_isPar {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} :
    LocalAtP.IsPar ({ RankInduction₂.blk D 0 with zero := .univ } : RankInduction₂.Cond D.K) n :=
  have h : LocalAtP.IsPar (RankInduction₂.blk D 0) n := LocalAtP.Lo.par_blk
  ⟨⟨h.gap, h.tie⟩, h.wt, h.cut, h.mem⟩

theorem blk_ideal_le_centre {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {O R : Type} [CommRing O] [ArtinSoluble.PComplete p O] [CommRing R]
    [Algebra O R] (P : RankInduction₂.Loc D.K n R) :
    RankInduction₂.Cond.ideal O (RankInduction₂.blk D 0) P ≤ RankInduction₂.Cond.ideal O ({ RankInduction₂.blk D 0 with zero := .univ } : RankInduction₂.Cond D.K) P := by
  refine Ideal.span_mono fun r hr => ?_
  change RankInduction₂.Cond.Eqn O _ P r at hr
  change RankInduction₂.Cond.Eqn O _ P r
  cases hr with
  | w => exact .w
  | tri v g i k h => exact .tri v g i k h
  | chr v g i => exact .chr v g i
  | tors v g j h => exact .tors v g j h
  | wt v g i h e m => exact .wt v g i h e m
  | zero j _ => exact .zero j (Set.mem_univ _)
  | cut v g i k h => exact .cut v g i k h
  | half v g i k h h' => exact .half v g i k h h'
  | tie v g i k h => exact .tie v g i k h
  | modp a h h' => exact .modp a h h'

theorem centre_ideal_le {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {n : ℕ}
    {X : Set (RankInduction₂.WildPrime D.K)} {S : D.K.Lev} {𝔶 : Ideal (LocalAtP.PlainUniversalRing O D Empty n)} (U : LocalAtP.Lo.IsUnobstructedBasePoint 𝔶 X S) (hX : ∃ m, X = LocalAtP.quiet D m) :
    RankInduction₂.Cond.ideal O ({ RankInduction₂.blk D 0 with zero := .univ } : RankInduction₂.Cond D.K) (LocalAtP.uP O D Empty n).toLoc ≤ 𝔶 := by
  obtain ⟨m, rfl⟩ := hX
  refine le_trans ?_ U.core
  refine Ideal.span_le.2 fun r hr => ?_
  change RankInduction₂.Cond.Eqn O _ _ r at hr
  have blk : ∀ {r}, RankInduction₂.Cond.Eqn O (RankInduction₂.blk D 0) (LocalAtP.uP O D Empty n).toLoc r → r ∈ LocalAtP.parallelDiagonalIdeal O 0 (LocalAtP.quiet D m) S :=
    fun e => LocalAtP.Lo.blk_core (Ideal.subset_span e)
  cases hr with
  | w => exact blk .w
  | tri v g i k h => exact blk (.tri v g i k h)
  | chr v g i => exact blk (.chr v g i)
  | tors v g j h => exact blk (.tors v g j h)
  | wt v g i h e m => exact blk (.wt v g i h e m)
  | zero j _ =>
    refine Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span ?_))
    exact RankInduction₂.Cond.Eqn.zero j (Set.mem_univ _)
  | cut v g i k h => exact blk (.cut v g i k h)
  | half v g i k h h' => exact blk (.half v g i k h h')
  | tie v g i k h => exact blk (.tie v g i k h)
  | modp a h h' => exact blk (.modp a h h')

theorem centre_locus {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}
    (𝔅 : LocalAtP.Bases O A) (a n : ℕ) :
    ∀ᶠ S in RankInduction₂.far A, (LocalAtP.parallelLocus 0 (𝔅.pt a n) ({ RankInduction₂.blk D 0 with zero := .univ } : RankInduction₂.Cond D.K) S).IsPrime ∧
      𝔅.P a n 0 S ≤ LocalAtP.parallelLocus 0 (𝔅.pt a n) ({ RankInduction₂.blk D 0 with zero := .univ } : RankInduction₂.Cond D.K) S := by
  have h := 𝔅.isBase a n
  filter_upwards [h.isLocus, LocalAtP.Lo.eventually_far_un h] with S L U
  have le := centre_ideal_le U ⟨_, rfl⟩
  refine ⟨(L _ centre_isPar le).min.1.1, ?_⟩
  exact U.mono centre_isPar le LocalAtP.Lo.par_blk (blk_ideal_le_centre _)

end ArtinAllFieldsProofs.ArcExistence
