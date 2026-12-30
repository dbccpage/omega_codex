import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.ParallelBasePoints
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.InductiveData
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Main
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Small
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.InductionStep
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Edge
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Modulus
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Branches.Loci
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Lifting.Polydisc
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelLoci.Local
attribute [-instance] ArtinAllFields.GaloisLifts.Classicality₂.ClassicalControl.instFactPrimeCh
set_option autoImplicit false
namespace ThetaMeasures.ParallelSeparationAtLift
open ArtinAllFields.EF ArtinAllFields.EF.ParallelLoci ArtinAllFields.EF.RankInduction₂ Filter
open ArtinAllFields.EF.RankInduction₂.Purity₃ (Foot zer outside has_pt)
open ArtinAllFields.Pat (OO)
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] {D : Setting p} {A : D.Cls} {a n b : ℕ} {S T : D.K.Lev} {𝔶 𝔣 𝔯 𝔷 : Ideal (𝒰 (OO W) D.K n)}

theorem foot_mono (f : Foot b 𝔶 S 𝔣) (l : S ≤ T) : Foot b 𝔶 T 𝔣 := by
  refine ⟨⟨f.prime, le_trans ?_ f.ge, f.le, f.avoids⟩, f.sep⟩
  rw [Cond.all, Cond.all]; exact sup_le_sup_right (sols_anti l) _

theorem foot_high (f : Foot b 𝔶 S 𝔣) (h : D.IsLevel A.set S) : ∀ᶠ T in high A, Foot b 𝔶 T 𝔣 := high_le ((far_ge h).mono fun _ => foot_mono f)

theorem foot_nice (U : IsUnobstructed₃ 𝔶 S) (f : Foot b 𝔶 S 𝔣) (Z) (w : Purity₃.Btw ((zer D b Z).all _ n S) 𝔯 𝔣) : Nice ((zer D b Z).locus 𝔶 S) 𝔯 𝔶 := by
  have h := U.at_of_std (Purity₃.std_zero_condition (b := b) Z)
  have N := U.nice_diag h
  have l := w.ge.trans w.le
  refine ⟨w.prime, ((U.regAt_all h { f with ge := l }).sat_eq N.prime N.ge (sat_le f.prime ?_ f.le)).trans_le (sat_le w.prime w.ge w.le), w.le.trans f.le,
    fun v _ _ e => (f.avoids v e).imp fun _ => mt (w.le ·)⟩
  have := f.ge
  rw [Cond.all, FlaggedLoci.diag_ideal, ← sup_assoc] at this ⊢
  exact sup_le l (le_sup_right.trans this)

theorem eq_edgeDivisor (U : IsUnobstructed₃ 𝔶 S) (f : Foot b 𝔶 S 𝔣) (j : Fin n) : InCodimOne ((blk D b).locus 𝔶 S) 𝔣 fun 𝔯 => (uS _ _ n).t j ∈ 𝔯 → (edgeDivisor D b j).locus 𝔶 S = 𝔯 := fun 𝔯 q ge le c t => by
  have N := Branches₂.nice U (Branches₂.std_blk b)
  have M := Branches₂.nice_blk U (Branches₂.std_edgeDivisor b j)
  obtain ⟨s, i⟩ := sup_le_iff.1 (N.ge.trans ge)
  exact Branches₂.eq_of_codim N.prime M.prime q (M.ge.lt_of_not_ge fun l => (U.t_mem (U.at_of_std (Branches₂.std_blk b)) j).1 (l ((U.t_mem (U.at_of_std (Branches₂.std_edgeDivisor b j)) j).2 rfl)))
    (foot_nice U f {j.1} ⟨q, sup_le s (Branches₂.ideal_le (Purity₃.std_zero_condition _) (Branches₂.std_blk b) (fun k e => by rwa [show k = j from Fin.ext e]) (fun _ => rfl) subset_rfl id i), le⟩).ge c

theorem block_nice (fits : b + 2 * D.b ≤ n) (U : IsUnobstructed₃ (summand 𝔶 b (2 * D.b)) S) (f : Foot b 𝔶 S 𝔣) (w : Purity₃.Btw ((zer D b (outside D b)).all _ n S) 𝔷 𝔣) :
    Nice ((blk D 0).locus (summand 𝔶 b _) S) (summand 𝔷 b _) (summand 𝔶 b (2 * D.b)) := by
  obtain ⟨s, i⟩ := sup_le_iff.1 ((Cond.all_le_summand (𝔠 := zer D b (outside D b)) fits fun j _ h => Or.imp (by omega) (by omega) h).trans (Ideal.comap_mono w.ge))
  exact foot_nice U (Foot.summand (b := 0) f fits) ∅ ⟨w.prime.comap _, sup_le s (Branches₂.ideal_le (𝔠' := (zer D b (outside D b)).shift b) (Purity₃.std_zero_condition _)
    ⟨fun v i _ => by classical exact if_congr (and_congr_right' (by omega)) (by congr 2; push_cast; ring) rfl, nofun⟩ nofun (fun _ => rfl) subset_rfl id i), Ideal.comap_mono w.le⟩

theorem lifts_t {𝔭} (l : LocalAtP.Lifts 𝔯 𝔭) {j} (t : (uS _ _ n).t j ∈ 𝔯) : (LocalAtP.uP (OO W) D Empty n).t j ∈ 𝔭 := by
  have a : LocalAtP.plainToLadder _ D n ((LocalAtP.uP (OO W) D Empty n).t j) = (uS _ _ n).t j := congrArg (·.t j) (LocalAtP.JetLifting.map_plainToLadder (O := OO W) (D := D) (n := n))
  have b : LocalAtP.toK _ D _ n ((LocalAtP.uP (OO W) D Empty n).t j) = (LocalAtP.uP (OO W) D Empty n).t j := congrArg (·.t j) (LocalAtP.JetLifting.map_toK_eq_plain (O := OO W) (D := D) (n := n))
  rwa [← b, ← Ideal.mem_comap, ← l, Ideal.mem_comap, a]

variable [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] (X : ParallelLociChoices W A)

theorem simpleBase (h : Purity₃.Has X.𝔜 a 𝔶) : MC.SimpleBase A 𝔶 := ⟨h.base, by
  filter_upwards [h.locus_eq Branches₂.std_sheet, X.input.sheet a n] with S e s
  rwa [e]⟩

theorem ready (h : Purity₃.Has X.𝔜 a 𝔶) : ∀ᶠ S in high A, Purity₃.Ready X.𝔱 A 𝔶 S := Purity₃.TowerConstituents.ready _ (simpleBase X h)

theorem atEdge (C : Cut n) (s : IsSeg D a n (C.c + b)) (s' : IsSeg D (a + C.c) C.k b) : ∀ᶠ S in high A,
    (X.𝔷.zetaAlphabet true S).AtEdge (X.𝔜.pt a n) b C ((edgeDivisor D (C.c + b) C.edge).locus (X.𝔜.pt a n) S) := by
  have h := has_pt X.𝔜 a n
  filter_upwards [X.𝔷.atEdge C (fun _ _ l => simpleBase X (h.summand l)) (simpleBase X h) b, X.input.output.edge C s s', X.input.block _ _ _ s',
    (h.summand (Purity₃.cut_le C).1).locus_eq (Branches₂.std_blk b)] with S k E s e
  exact k _ (by rwa [e]) E

variable (a b S) in
structure IsLiftBasePoint (𝔮 : Ideal (𝒰 (OO W) D.K n)) : Prop where
  nice : Nice ((blk D b).locus (X.𝔜.pt a n) S) 𝔮 (X.𝔜.pt a n)
  foot : ∃ 𝔣 𝔷, Foot b (X.𝔜.pt a n) S 𝔣 ∧ (p : 𝒰 (OO W) D.K n) ∉ 𝔣 ∧ 𝔮 ≤ 𝔷 ∧ Purity₃.Btw ((zer D b (outside D b)).all _ n S) 𝔷 𝔣 ∧
    ¬ (X.𝔷.zetaAlphabet true S).Bad (summand (X.𝔜.pt a n) b (2 * D.b)) 0 (summand 𝔷 b _) ∧
    InCodimOne ((blk D b).locus (X.𝔜.pt a n) S) 𝔷 (fun 𝔯 => ¬ (X.𝔷.zetaAlphabet true S).Bad (X.𝔜.pt a n) b 𝔯)
  pure : InCodimOne ((blk D b).locus (X.𝔜.pt a n) S) 𝔮 fun 𝔯 => (∀ j, (uS _ _ n).t j ∉ 𝔯) → (X.𝔷.zetaAlphabet true S).IsPurePoint (X.𝔜.pt a n) b 𝔯

theorem exists_isLiftBasePoint (s : IsSeg D a n b) {𝔭 : _ → Ideal (LocalAtP.PlainUniversalRingEmpty (OO W) D n)} (F : ParallelLoci.HasParallelBasePoint X.B X.𝔜 a b 𝔭) : ∀ᶠ S in high A, ∃ 𝔮, LocalAtP.Lifts 𝔮 (𝔭 S) ∧ IsLiftBasePoint a b S X 𝔮 := by
  obtain ⟨S₀, 𝔣, lev, f, ch, ev⟩ := F
  have h := (has_pt X.𝔜 a n).summand s.le
  filter_upwards [ev, foot_high f lev, X.input.output.alone lev f, X.input.output.good s.le lev f, ready X h, h.locus_eq Branches₂.std_sheet, h.locus_eq (Branches₂.std_blk 0),
    X.line (a + b) (2 * D.b) 0, X.m0_any (a + b)]
  rintro S ⟨𝔮, 𝔷, N, li, le, w, li'⟩ f al go r e₀ e ⟨line, -⟩ m0
  have M := block_nice s.le r.unob f w
  have nb : ¬ (X.𝔷.zetaAlphabet true S).Bad _ 0 _ := Purity₃.ZetaOperatorFamily.not_bad le_rfl r r (by omega) (by rwa [e]) M (fun c => ch (w.le (by rwa [Ideal.mem_comap, map_natCast] at c)))
    (by rw [ComplexChoices.NotBad, e]; exact m0 _ M.prime (e.ge.trans M.ge) li')
  have gz := go 𝔷 w (fun m => ch (w.le m)) (by unfold Purity₃.LevelAlphabet.Bad Purity₃.LevelAlphabet.P Purity₃.LevelAlphabet.val at nb ⊢; rwa [← e₀])
  exact ⟨𝔮, li, N, ⟨𝔣, 𝔷, f, ch, le, w, nb, gz⟩, fun 𝔯 q ge l c t => al 𝔯 q ge (l.trans (le.trans w.le)) c (fun m => ch (w.le (le (l m)))) t
    (gz 𝔯 q ge (l.trans le) c)⟩

theorem pure_Y (s : IsSeg D a n b) : ∀ᶠ S in high A, (X.𝔷.zetaAlphabet true S).IsPurePoint (X.𝔜.pt a n) b ((blk D b).locus (X.𝔜.pt a n) S) := by
  filter_upwards [exists_isLiftBasePoint X s (footed_P X.under s), X.input.output.generic s] with S ⟨𝔮, _, P⟩ G
  have q := (Branches₂.nice G.unob (Branches₂.std_blk b)).prime
  exact P.pure _ q le_rfl P.nice.ge (by rw [codim, Ideal.map_quotient_self, Ideal.height_bot]; exact zero_le_one) fun j => (G.unob.t_mem (G.unob.at_of_std (Branches₂.std_blk b)) j).1


end ThetaMeasures.ParallelSeparationAtLift
