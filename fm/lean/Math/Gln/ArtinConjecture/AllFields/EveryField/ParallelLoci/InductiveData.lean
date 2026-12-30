import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.Defs
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelBasePoints
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Assembly
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Small
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Sheet
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.LValues
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Polydisc
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealSecant
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.BlockInduction
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
namespace ArtinAllFields.EF.ParallelLoci
open RankInduction₂ LocalAtP Filter
open Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : Setting p} {A : D.Cls} {n b : ℕ}

namespace ParallelInductiveData
section
variable {O R R' : Type} [CommRing O] [IsScal p O] [CommRing R] [CommRing R'] {𝔮 : Ideal (𝒰 O D.K n)} {𝔭 : Ideal (PlainUniversalRingEmpty O D n)}

theorem block_map (P : RankInduction₂.Loc D.K n R) (f : R →+* R') : (P.block D b).map f = (P.map f).block D b := by
  refine RankInduction₂.Blk.ext rfl rfl ?_
  ext v g i k
  simp only [RankInduction₂.Blk.map, RankInduction₂.Loc.block]
  split_ifs <;> simp only [Matrix.map_apply, Matrix.transpose_apply, Gal.toMat_apply, map_mul, Gal.map_wt, Summands₂.map_blockParameter] <;> rfl

theorem comp_blockP [Algebra O R] [IsLocalRing R] [AnalyticLocalRing O R] {f : PlainUniversalRingEmpty O D n →ₐ[O] R} [IsLocalHom f] {P}
    (e : (uP O D Empty n).map f = plain P Empty.elim) (h : b + 2 * D.b ≤ n) : f.comp (blockP O D n b) = (P.block D b).hom O := by
  have := JetLifting.local_comp f (blockP O D n b)
  refine (RankInduction₂.Blk.hom_map _).symm.trans (congrArg (RankInduction₂.Blk.hom O) ?_)
  refine (congrArg (RankInduction₂.Blk.map f) (RankInduction₂.Blk.map_hom (RankInduction₂.Rep.block_mem D (P := (uP O D Empty n).toLoc) (fun a => Pl.uP_mem' (.inl (.loc a))) h))).trans ?_
  exact (block_map _ f.toRingHom).trans (congrArg (·.block D b) e)

theorem toK_data : (toK O D Empty n).comp ((uP O D Empty n).dat.hom O) = (uP O D Empty n).dat.hom O := by
  refine (Dat.hom_map _).symm.trans (congrArg (Dat.hom O) ?_)
  refine (congrArg (Dat.map (toK O D Empty n)) (Dat.map_hom (RankInduction₂.Rep.dat_mem (P := (uP O D Empty n).toSol) fun a => Pl.uP_mem' (.inl a)))).trans ?_
  exact (Sol.dat_map _ (toK O D Empty n).toRingHom).symm.trans (congrArg (·.dat) (JetLifting.map_toK_eq_plain (O := O) (D := D) (n := n)))

variable (l : LocalAtP.Lifts 𝔮 𝔭)
include l
theorem comap_eq [Algebra O R] (g : R →ₐ[O] PlainUniversalRingEmpty O D n) : 𝔮.comap ((plainToLadder O D n).comp g) = 𝔭.comap ((toK O D Empty n).comp g) := congrArg (Ideal.comap g) l
theorem hecke_eq : RankInduction₂.hecke 𝔮 = 𝔭.comap ((uP O D Empty n).dat.hom O) := by
  have := comap_eq l ((uP O D Empty n).dat.hom O)
  rwa [JetLifting.plainToLadder_data, toK_data] at this
theorem block_eq (h : b + 2 * D.b ≤ n) : 𝔮.comap (blockMap O D n b) = 𝔭.comap (blockP O D n b) := by
  have := comap_eq l (blockP O D n b)
  rwa [comp_blockP JetLifting.map_plainToLadder h, comp_blockP JetLifting.map_toK_eq_plain h] at this
theorem t_mem (j) : (uS O D.K n).t j ∈ 𝔮 ↔ (uP O D Empty n).t j ∈ 𝔭 := by
  have := SetLike.ext_iff.1 l ((uP O D Empty n).t j)
  rwa [Ideal.mem_comap, Ideal.mem_comap, JetLifting.f_t JetLifting.map_plainToLadder, JetLifting.f_t JetLifting.map_toK_eq_plain] at this
theorem ideal_le {𝔠 : Cond D.K} (h : 𝔠.ideal O (uS O D.K n).toLoc ≤ 𝔮) (f : Cond.ideal O {} (uP O D Empty n).toLoc ≤ 𝔭) :
    𝔠.ideal O (uP O D Empty n).toLoc ≤ 𝔭 :=
  (JetLifting.f_ideal JetLifting.map_toK_eq_plain).ge.trans (sup_le (Ideal.map_le_iff_le_comap.2
    ((Ideal.map_le_iff_le_comap.1 (le_sup_left.trans ((JetLifting.f_ideal JetLifting.map_plainToLadder).le.trans h))).trans (le_of_eq l))) f)
end

theorem isLine {S : D.K.Lev} {𝔣 : Frame W n S} {𝔫 J} (h : MC.Simple 𝔣 𝔫 J) : 𝔣.IsLine 𝔫 J := by
  have := h.prime
  obtain ⟨e, val, o, s⟩ := h.on (g := gen J) ((RingHom.ker_comp_of_injective _ (IsFractionRing.injective _ _)).trans Ideal.mk_ker)
  have su (T) (m : T ∈ e.support) : T ∈ 𝔣.polys ∅ := by
    refine (Submonoid.closure_le (S := (𝔣.polys ∅).toSubmonoid)).2 ?_ (s T m)
    rintro _ ⟨v, -, -, i, rfl⟩
    exact Subring.subset_closure (.inr (.inl ⟨v, i, rfl⟩))
  exact ⟨this, h.char, e, su, by rwa [ThetaCoefficients.unique (val' := 𝔣.theta J) o su (Classical.epsilon_spec ⟨_, o.has⟩)]⟩

theorem leg {a} (h : D.N ∣ a) : IsSeg D a (2 * D.b) 0 := ⟨h, dvd_rfl, dvd_zero _, by omega⟩
end ParallelInductiveData

namespace ParallelLociChoices
variable (X : ParallelLociChoices W A)

theorem isLocus (a n b) : ∀ᶠ S in high A, IsLocus (X.B.pt a n) (RankInduction₂.blk D b) S (X.B.P a n b S) := by
  filter_upwards [high_le (X.B.isBase a n).isLocus, high_le (X.𝔜.base a n).eventually_isUnobstructed] with S h U
  obtain ⟨T, c⟩ := (X.B.isBase a n).level
  exact h _ isPar_blk (ParallelInductiveData.ideal_le (X.under a n) (U.at_of_std Purity₃.std_blk).le (JetLifting.empty_cond_ideal_le.trans (le_sup_right.trans (le_sup_left.trans c))))

theorem simple (a n b) : ∀ᶠ S in high A, ∀ (𝔣 : Frame W n S) 𝔫, MC.Simple 𝔣 𝔫 (RankInduction₂.hecke (Cond.locus {} (X.𝔜.pt a n) S)) ∧
    MC.Simple 𝔣 𝔫 (RankInduction₂.hecke ((RankInduction₂.blk D b).locus (X.𝔜.pt a n) S)) ∧ ∀ 𝔮, LocalAtP.Lifts 𝔮 (X.B.P a n b S) → MC.Simple 𝔣 𝔫 (RankInduction₂.hecke 𝔮) := by
  have : MC.OverWitt p W := ⟨X.fin⟩
  filter_upwards [MC.simple_sheet ⟨X.ord⟩ (X.𝔜.base a n) (X.B.isBase a n) (fun _ => .inl) (X.under a n) b, high_le (X.𝔜.base a n).eventually_isUnobstructed,
    X.isLocus a n b] with S ⟨m, h⟩ U L 𝔣 𝔫
  have e : Cond.Std ({} : Cond D.K) n (n + 1) := ⟨fun _ _ _ => (if_neg (by omega)).symm, fun _ => False.elim⟩
  refine ⟨h _ _ _ ⟨le_rfl, m.1.trans m.2⟩ ((U.nice (U.at_of_std e)).prime.comap _), h _ _ _ m ((U.nice (U.at_of_std Purity₃.std_blk)).prime.comap _), fun 𝔮 l => ?_⟩
  rw [ParallelInductiveData.hecke_eq l]
  exact h _ _ _ ⟨m.1.trans m.2, le_rfl⟩ (L.min.1.1.comap _)

theorem input : Purity₃.Input X.𝔜 X.𝔷 where
  sheet a n := (X.simple a n 0).mono fun _ h _ _ => (h _ _).1
  block a n b _ := (X.simple a n b).mono fun _ h => (h _ _).2.1
  m0 a d := by
    obtain ⟨_, 𝔣, -, -, c, H⟩ := footed_P X.under (ParallelInductiveData.leg d)
    refine Eventually.frequently ?_
    filter_upwards [H, X.m0_all a d] with S ⟨𝔮, _, N, l, le, w, _⟩ m
    exact ⟨𝔮, N, fun h => c (w.le (le h)), m 𝔮 N l⟩
theorem line (a n b) : ∀ᶠ S in high A, (X.𝔱.fr n S).IsLine X.𝔱.𝔫 (RankInduction₂.hecke ((RankInduction₂.blk D b).locus (X.𝔜.pt a n) S)) ∧
    ∀ 𝔮, LocalAtP.Lifts 𝔮 (X.B.P a n b S) → (X.𝔱.fr n S).IsLine X.𝔱.𝔫 (RankInduction₂.hecke 𝔮) :=
  (X.simple a n b).mono fun _ h => ⟨ParallelInductiveData.isLine (h _ _).2.1, fun _ l => ParallelInductiveData.isLine ((h _ _).2.2 _ l)⟩
theorem exchange {a} (s : IsSeg D a n b) : ∀ᶠ S in high A, X.𝔱.Exchange ((X.𝔷.zetaAlphabet true S).set _) (X.𝔜.pt a (n + n + 1)) b := X.input.exchange s
theorem segmentFamilies : LadderSegmentFamilies X.𝔜 (X.𝔱.families X.𝔜) := X.input.segmentFamilies

theorem hasParallelBasePoint_generic : Purity₃.Footed X.𝔷 X.𝔜 (genericBlockIdeal (OO W) D) := by
  have s := ParallelInductiveData.leg (dvd_zero D.N)
  obtain ⟨S₀, 𝔣, hS, f, -, H⟩ := footed_P X.under s
  refine ⟨uniserial_genericBlockIdeal, S₀, 𝔣, hS, f, Eventually.frequently ?_⟩
  filter_upwards [H, X.m0_all 0 s.start, X.isLocus 0 (2 * D.b) 0, high_le (X.B.block_P s)] with S ⟨𝔮, _, N, l, le, w, _⟩ m L e
  exact ⟨𝔮, le.trans w.le, N, fun j _ _ h => (L.t_mem j).1 ((ParallelInductiveData.t_mem l j).1 h), (ParallelInductiveData.block_eq l s.le).trans e, m 𝔮 N l⟩
theorem reached : Reached X.𝔜 (X.𝔱.families X.𝔜) (genericBlockIdeal (OO W) D) := X.input.reached X.hasParallelBasePoint_generic
end ParallelLociChoices

end ArtinAllFields.EF.ParallelLoci
