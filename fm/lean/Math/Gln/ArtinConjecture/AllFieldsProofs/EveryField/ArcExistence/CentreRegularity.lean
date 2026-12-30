import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.CentrePrime
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.ArcExistence.ConductorDenominator
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.SmoothMaps
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.Normalisation
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Matrix PowerSeries
namespace ArtinAllFieldsProofs.ArcExistence
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.Companions₂
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA Filter Topology IsLocalRing MC
open ArtinSoluble.L.Loc (Z2 Curve)
open ArtinSoluble.L.Blk (weilToGalois recip primeUnit₂)
open ArtinSoluble.C.Rec (CompletedUnramifiedIntegers)
open An (HolOn IsPt)
open LocalAtP (OfType IsOrd V2)
open scoped An
open ArtinAllFields.Pat (OO)
open ArtinAllFields.EF.LocalAtP (PlainUniversalRingEmpty plainDataHom uP)

variable {p N : ℕ} [Fact p.Prime] [Fact (7 ≤ p)] [NeZero N] {D : Setting p} {A : D.Cls} {W : Type} [CommRing W] [IsScal p W]
  [Algebra ℤ_[p] W] [Algebra (L.Op.Witt p) W] [Ints p W] [Fits p W] {𝔫 : Sh.Num D.K}

theorem isPar_centre : LocalAtP.IsPar { RankInduction₂.blk D 0 with zero := .univ } (2 * D.b) :=
  have h : LocalAtP.IsPar (RankInduction₂.blk D 0) (2 * D.b) := LocalAtP.Lo.par_blk
  ⟨⟨h.gap, h.tie⟩, h.wt, h.cut, h.mem⟩

theorem reg_centre_ideal_le (m : ℕ) (S : D.K.Lev) :
    RankInduction₂.Cond.ideal (OO W) { RankInduction₂.blk D 0 with zero := .univ } (uP (OO W) D Empty (2 * D.b)).toLoc ≤ LocalAtP.parallelDiagonalIdeal (OO W) 0 (LocalAtP.quiet D m) S := by
  refine Ideal.span_le.2 fun r hr => ?_
  have hb : ∀ {r}, RankInduction₂.Cond.Eqn (OO W) (RankInduction₂.blk D 0) (uP (OO W) D Empty (2 * D.b)).toLoc r → r ∈ LocalAtP.parallelDiagonalIdeal (OO W) 0 (LocalAtP.quiet D m) S :=
    fun h => LocalAtP.Lo.blk_core (Ideal.subset_span h)
  cases hr with
  | w => exact hb .w
  | tri v g i k h => exact hb (.tri v g i k h)
  | chr v g i => exact hb (.chr v g i)
  | tors v g j h => exact hb (.tors v g j h)
  | wt v g i h e k => exact hb (.wt v g i h e k)
  | zero j _ => exact Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (RankInduction₂.Cond.Eqn.zero j (Set.mem_univ _))))
  | cut v g i k h => exact hb (.cut v g i k h)
  | half v g i k h h' => exact hb (.half v g i k h h')
  | tie v g i k h => exact hb (.tie v g i k h)
  | modp c h h' => exact hb (.modp c h h')

theorem reg_centre (𝔅 : LocalAtP.Bases (OO W) A) (a : ℕ) : ∀ᶠ S in RankInduction₂.high A, (centreOf 𝔅 a S).IsPrime ∧
    𝔅.P a (2 * D.b) 0 S ≤ centreOf 𝔅 a S ∧ RegAt (𝔅.P a (2 * D.b) 0 S) (centreOf 𝔅 a S) := by
  have hf : RankInduction₂.high A ≤ RankInduction₂.far A := inf_le_left
  filter_upwards [centre_prime 𝔅 a, (LocalAtP.Lo.eventually_far_un (𝔅.isBase a (2 * D.b))).filter_mono hf] with S ⟨hp, hle⟩ U
  have L : LocalAtP.IsLocus (𝔅.pt a (2 * D.b)) (RankInduction₂.blk D 0) S (𝔅.P a (2 * D.b) 0 S) :=
    U.isLocus LocalAtP.Lo.par_blk (LocalAtP.Lo.blk_core.trans U.core)
  have L' : LocalAtP.IsLocus (𝔅.pt a (2 * D.b)) { RankInduction₂.blk D 0 with zero := .univ } S (centreOf 𝔅 a S) :=
    U.isLocus isPar_centre ((reg_centre_ideal_le _ S).trans U.core)
  obtain ⟨sm, eq⟩ := L.smooth _ hp hle L'.le L'.avoids
  have r := sm.regAt RankInduction₂.FlaggedLoci.reg_coef
  exact ⟨hp, hle, r.congr ((le_sat hp).trans (eq.le.trans (le_sat hp))) eq.ge⟩

end ArtinAllFieldsProofs.ArcExistence
