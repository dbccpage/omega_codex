import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.Values
import Gln.GaussianModel.FiniteCovers.Algebraicity.Sections.LatticeCount
import Gln.GaussianModel.FiniteCovers.Algebraicity.Surface.Defs
open scoped FiniteCoverTheory.Flags

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace FiniteCoverTheory.DivisibilityMarkings.Av
open GaussianFoundations (Lin World Sheaves Places PrimeDivisors)
open GaussianFoundations.Motives (ReductionLE ae_liesOver)
open GaussianFoundations.Integers (placesOver)
open Host NeutralBundleDegrees FiniteCoverTheory.Flags MeasureTheory Set Filter Topology Real

namespace Sec

section
variable {L : Type} [CompleteLattice L] [GaussianFoundations.RankLattice L] [CompleteSpace L] {f : ℝ → L} {a b r : ℝ}

def pad (f : ℝ → L) (a : ℝ) : L := if a ≤ 0 then ⊤ else if a < 1 then f a else ⊥

theorem pad_eq (m : a ∈ Ioo 0 1) : pad f a = f a := by simp [pad, m.1.not_ge, m.2]

variable (h : AntitoneOn f (Ioo 0 1))
include h

theorem steps_pad : Steps 0 1 (pad f) := by
  refine ⟨fun a b le => ?_, fun a l => ite_eq_left l.le, fun a l => by simp [pad, l.not_gt, (one_pos.trans l).not_ge]⟩
  unfold pad
  split_ifs <;> first | exact le_top | exact bot_le | linarith | exact h ⟨by linarith, ‹_›⟩ ⟨by linarith, ‹_›⟩ le

theorem step_pad_le (m : b ∈ Ioo 0 1) (lt : b < a) : (GaussianFoundations.Flag.reg (pad f) (steps_pad h).tame) a ≤ f b :=
  ((steps_pad h).step_le lt).trans_eq (pad_eq m)

theorem le_len_pad (one : GaussianFoundations.rk (⊤ : L) = 1) (k : ∀ a ∈ Ioo 0 1, 1 - a / r ≤ GaussianFoundations.rk (f a)) (a0 : 0 ≤ a) (a1 : a ≤ 1) :
    1 - a / r ≤ GaussianFoundations.rk ((GaussianFoundations.Flag.reg (pad f) (steps_pad h).tame) a) := by
  obtain rfl | pos := a0.eq_or_lt
  · rw [step_eq_top (steps_pad h).inCap le_rfl, one, zero_div, sub_zero]
  refine le_of_tendsto_of_tendsto (f := fun a => 1 - a / r) ((Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds)
    (tendsto_step _ a).toLen ?_
  filter_upwards [Ioo_mem_nhdsLT pos] with b m
  have m : b ∈ Ioo 0 1 := ⟨m.1, m.2.trans_le a1⟩
  exact (k b m).trans (FiniteCoverTheory.Flags.rk_monotone ((pad_eq m).ge.trans ((steps_pad h).le_step b)))

end

variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} {K : Cells 𝒟 G} [Terms W K]
  {f : ℝ → W.Sub Unit} (h : AntitoneOn f (Ioo 0 1))

def asPrime (p : ℕ) : Nat.Primes := if h : p.Prime then ⟨p, h⟩ else default

@[simp] theorem asPrime_val (p : Nat.Primes) : asPrime p.val = p := dite_eq_left p.2

include h

theorem neutral_pad (z : ∀ a ∈ Ioo 0 1, GaussianFoundations.Neutral (f a)) : Neutral (GaussianFoundations.Flag.reg (pad f) (steps_pad h).tame) := neutral_iff.2 fun t => mem_neutrals.1 <| by
  rw [(steps_pad h).step_eq]
  refine (neutralSublattice W).sInfClosed (forall_mem_range.2 fun a => (neutralSublattice W).sInfClosed (forall_mem_range.2 fun _ => ?_))
  unfold pad
  split_ifs with l r
  exacts [(neutralSublattice W).top_mem, mem_neutrals.2 (GaussianFoundations.Flag.eheight_eq_zero.2 (z a ⟨not_le.1 l, r⟩)), (neutralSublattice W).bot_mem]

theorem le_J_pad {p : Nat.Primes} {γ : G} {V : W.Sub Unit} {ν e : ℝ} (ν0 : 0 < ν) (e0 : 0 ≤ e)
    (k : ∀ a ∈ Ioo 0 1, ∀ Δ ∈ Ioo 0 ((a - e) * ν), ∀ᵐ ω ∂placesOver 𝒟 p, (K.Split p → K.cell p ω = γ) → ReductionLE ω (Δ * 𝒟.ord p ω) (f a) V) :
    ν * (GaussianFoundations.Flag.mean (GaussianFoundations.Flag.reg (pad f) (steps_pad h).tame) - (1 - GaussianFoundations.rk V) * e) ≤ J (p.val, γ) (GaussianFoundations.Flag.ind V) ((ν : ℝ) • GaussianFoundations.Flag.reg (pad f) (steps_pad h).tame) := by
  set c := GaussianFoundations.Flag.reg (pad f) (steps_pad h).tame
  refine le_of_tendsto (x := 𝓝[>] e) (f := fun e => ν * (GaussianFoundations.Flag.mean c - (1 - GaussianFoundations.rk V) * e))
    ((Continuous.tendsto (by fun_prop) e).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono fun t (lt : e < t) => ?_)
  have full := J_full (p := p) (γ := γ) (X := V) (m := GaussianFoundations.Flag.shift ((ν : ℝ) • c) (-(ν * t)) ⊔ 0) le_sup_right
    ⟨0, _, le_sup_right, sup_le ((FiniteCoverTheory.Flags.InCap.shift (FiniteCoverTheory.Flags.InCap.dil (steps_pad h).inCap ν0.le) _).2.trans (anchor_mono (le_max_left _ 0)))
      (anchor_nonneg (le_max_right ..))⟩ fun Δ d => by
      rw [GaussianFoundations.Flag.sup_apply, GaussianFoundations.Flag.zero_apply, ite_eq_right d.not_ge, sup_bot_eq, GaussianFoundations.Flag.shift_apply, GaussianFoundations.Flag.smul_apply _ ν0, sub_neg_eq_add, add_div,
        mul_div_cancel_left₀ _ ν0.ne']
      have d' := div_pos d ν0
      obtain big | le := lt_or_ge 1 (Δ / ν + t)
      · exact .of_forall fun ω _ => .of_le ((step_eq_bot (steps_pad h).inCap big).trans_le bot_le)
      have m : Δ / ν + (e + t) / 2 ∈ Ioo 0 1 := ⟨by linarith, by linarith⟩
      filter_upwards [k _ m Δ ⟨d, (div_lt_iff₀ ν0).1 (by linarith)⟩, ae_liesOver 𝒟 p] with ω a o b
      exact (ReductionLE.of_le (step_pad_le h m (by linarith))).trans (a b) (mul_pos d o.pos)
  have mono := J_mono (p.val, γ) (le_top (a := V)) (m := ((ν : ℝ) • c)) (m' := GaussianFoundations.Flag.shift (GaussianFoundations.Flag.shift ((ν : ℝ) • c) (-(ν * t)) ⊔ 0) (ν * t))
    (le_shift_iff.2 le_sup_left)
  rw [J_shift_right, J_shift_right, ind_top, GaussianFoundations.Flag.mean_ind] at mono
  simp only [J_anchor_left, GaussianFoundations.Flag.mean_const, GaussianFoundations.Flag.mean_smul _ ν0.le, rate_one (G := G)] at mono
  linarith

end Sec

namespace Square
open Sec
variable {W : Lin} [World W] [Sheaves W] [Places W] {𝒟 : PrimeDivisors W Nat.Primes} {G : Type} [Group G] [Fintype G] {K : Cells 𝒟 G}
  (Q : Square K) {p : Nat.Primes} {a : ℝ}

theorem anti (g : Q.Good p) : AntitoneOn (Q.ord p) (Ioo 0 1) := (Q.anti_ord g).mono Ioo_subset_Icc_self

open Classical in
def vanishingOrderFlag (p : Nat.Primes) : GaussianFoundations.Flag (W.Sub Unit) := if g : Q.Good p then .reg _ (steps_pad (Q.anti g)).tame else 0

theorem vanishingOrderFlag_eq (g : Q.Good p) : Q.vanishingOrderFlag p = GaussianFoundations.Flag.reg (pad (Q.ord p)) (steps_pad (Q.anti g)).tame :=
  dite_eq_left g

theorem vanishingOrderFlag_apply (g : Q.Good p) (a0 : 0 ≤ a) (a1 : a ≤ 1) : (Q.vanishingOrderFlag p) a = Q.ord p a := by
  rw [Q.vanishingOrderFlag_eq g]
  obtain rfl | pos := a0.eq_or_lt
  · rw [Q.ord_zero g]; exact step_eq_top (steps_pad (Q.anti g)).inCap le_rfl
  have e : GaussianFoundations.rk (Q.ord p a) = 1 - a := Q.rk_ord g a ⟨a0, a1⟩
  refine (GaussianFoundations.eq_of_le_of_rk_le ?_ ?_).symm
  · obtain rfl | lt := a1.eq_or_lt
    · exact (GaussianFoundations.rk_eq_zero.1 (e.trans (sub_self _))).trans_le bot_le
    · exact (pad_eq ⟨pos, lt⟩).ge.trans ((steps_pad (Q.anti g)).le_step a)
  · rw [e]
    refine ge_of_tendsto (x := 𝓝[<] a) (f := fun a => 1 - a) ((Continuous.tendsto (by fun_prop) a).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT pos] with b ⟨l, r⟩
    exact (FiniteCoverTheory.Flags.rk_monotone (step_pad_le (Q.anti g) ⟨l, by linarith⟩ r)).trans_eq (Q.rk_ord g b ⟨l.le, by linarith⟩)

open Classical in
def curveF (p : Nat.Primes) (γ : G) : GaussianFoundations.Flag (W.Sub Unit) :=
  if h : K.Split p then .reg _ (steps_pad (Q.anti_curve γ h)).tame else Q.vanishingOrderFlag p

theorem curveF_eq (γ : G) (h : K.Split p) : Q.curveF p γ = GaussianFoundations.Flag.reg (pad (Q.curve p γ)) (steps_pad (Q.anti_curve γ h)).tame :=
  dite_eq_left h

@[reducible] def polys : Polys W G :=
  ⟨fun p => Q.vanishingOrderFlag (asPrime p), fun v => if v.1.Prime then Q.curveF (asPrime v.1) v.2 else Q.vanishingOrderFlag (asPrime v.1), Q.ker⟩

theorem gap_le (g : Q.Good p) (R : Reduced W) {ι : Type} {s : Finset ι} {B : ι → Strip G} (f : Strip.Family s B) (a0 : 0 ≤ a)
    (le : ∀ i ∈ s, a + (B i).h * log p.val ≤ 1) (X : W.Sub Unit) :
    GaussianFoundations.exc (R.red X) (s.inf fun i => R.red (Q.ker (B i) ⊓ X)) ≤ ∑ i ∈ s, (B i).mass := by
  refine (Shtuka₂.Scaling.gap_le_sum ..).trans (Finset.sum_le_sum fun i m => (gap_grade_le R.grade_red _ _).trans ?_)
  rw [inf_comm, FiniteCoverTheory.Flags.exc_self_inf₂]
  refine (FiniteCoverTheory.Flags.excess_mono_left le_top _).trans_eq ?_
  simp -failIfUnchanged [GaussianFoundations.excess_of_ge₂, Q.rk_ker_of_le g (f.ok i m) (by linarith [le i m])]

theorem ae_isPlace (g : Q.Good p) : ∀ᵐ ω ∂placesOver 𝒟 p, Q.polys.IsPlace p ω (Q.frob p ω) := by
  filter_upwards [Q.ae_vanish g, Q.ae_onto g, Q.ae_cross g] with ω vanish onto cross
  have pos {B : Strip G} (ok : B.Ok) := mul_nonneg ok.nonneg (log_natCast_nonneg p.val)
  refine ⟨fun {B a} ok a0 le => ?_, fun {ι s B a ξ} f a0 k => ?_, fun {B a} ok a0 le => ?_⟩ <;> simp only [asPrime_val]
  · rw [Q.vanishingOrderFlag_apply g (add_nonneg a0 (pos ok)) le, Q.vanishingOrderFlag_apply g a0 (by linarith [pos ok])]
    exact (fibreAt_le ω).2 (vanish ok a0 le)
  · obtain rfl | ⟨i, m⟩ := s.eq_empty_or_nonempty
    · exact FiniteCoverTheory.Flags.exc_eq_zero_of_le le_top
    have a1 : a ≤ 1 := by linarith [pos (f.ok i m), (k i m).2.2]
    refine (Q.gap_le g _ f a0 (fun i m => (k i m).2.2) _).antisymm ?_
    rw [Q.vanishingOrderFlag_apply g a0 a1, excess_fibreAt_inf_eq]
    exact onto f ⟨a0, a1⟩ k
  · rw [Q.vanishingOrderFlag_apply g a0 (by linarith [pos ok])]
    exact congrArg (fun X => toFull ω X) (cross ok a0 le)

theorem exists_place (p : Nat.Primes) (γ : G) : ∃ ω, Q.Good p → Q.polys.IsPlace p ω (Q.frob p ω) ∧ (K.Split p → Q.frob p ω = 1 ∧
    ∀ B : Strip G, B.Ok → B.σ = 1 → B.h * log p.val ≤ 1 →
      (fibreAt ω).red ((Q.curveF p γ) (B.h * log p.val)) ≤ (fibreAt ω).red (Q.ker B)) := by
  by_cases g : Q.Good p; swap
  · exact ⟨(nonempty_of_isProbabilityMeasure (placesOver 𝒟 p)).some, fun k => (g k).elim⟩
  by_cases h : K.Split p; swap
  · exact (Q.ae_isPlace g).exists.imp fun _ w _ => ⟨w, fun k => (h k).elim⟩
  obtain ⟨ω, m, w, one, van⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae (μ := placesOver 𝒟 p) (s := {ω | K.cell p ω = γ})
    (fun z => by simpa [measureReal_def, z] using (K.law γ h).symm)
    (ae_restrict_of_ae ((Q.ae_isPlace g).and ((Q.frob_split h).and (Q.ae_curve h))))
  refine ⟨ω, fun _ => ⟨w, fun _ => ⟨one, fun B ok σ le => ?_⟩⟩⟩
  rw [Q.curveF_eq γ h, ← inf_top_eq (Q.ker B), fibreAt_le]
  refine Q.val_le_ker g ok le le_top fun t ⟨l, r⟩ => ?_
  have P : 0 < log p.val := log_pos (mod_cast p.2.one_lt)
  obtain ⟨a, a0, a1⟩ := exists_between (mul_lt_mul_of_pos_right r P)
  have k : a ∈ Ioo 0 1 := ⟨(mul_pos l P).trans a0, a1.trans_le le⟩
  rw [inf_top_eq]
  exact (GaussianFoundations.Lax.mono _ (step_pad_le (Q.anti_curve γ h) k a1)).trans
    (van (B := {B with h := t}) ⟨ok.le, ok.short, l.le⟩ k a0 (by simpa [σ] using m))

include Q in
theorem nonempty_surface [Terms W K] : Nonempty (Surface K) := by
  choose place good using Q.exists_place
  have up {q} (g : Q.Good q) : ∃ p : Nat.Primes, p.val = q := ⟨⟨q, Q.prime g⟩, rfl⟩
  have mass {p : Nat.Primes} {B : Strip G} (g : Q.Good p) (ok : B.Ok) (h : B.h ≤ 1) : B.mass = 1 - GaussianFoundations.rk (Q.ker B) := by
    rw [Q.rk_ker_one g ok (h.trans one_le_two), sub_sub_cancel]
  have neutral {p : Nat.Primes} (g : Q.Good p) : Neutral (Q.vanishingOrderFlag p) :=
    Q.vanishingOrderFlag_eq g ▸ neutral_pad (Q.anti g) fun a m => Q.neutral_ord g a (Ioo_subset_Icc_self m)
  have Jord {p : Nat.Primes} {B : Strip G} (γ : G) (g : Q.Good p) (ok : B.Ok) (h : B.h ≤ 1) :
      exp B.lo * (GaussianFoundations.Flag.mean (Q.vanishingOrderFlag p) - B.mass * B.h * log p.val) ≤ J (p.val, γ) (GaussianFoundations.Flag.ind (Q.ker B)) ((exp B.lo : ℝ) • Q.vanishingOrderFlag p) := by
    rw [mul_assoc, mass g ok h, Q.vanishingOrderFlag_eq g]
    refine le_J_pad (Q.anti g) (exp_pos _) (mul_nonneg ok.nonneg (log_natCast_nonneg _)) fun a m Δ d =>
      (Q.vanish g ok le_rfl m.1.le m.2.le d.1 (by simpa using d.2)).mono fun _ h _ => ?_
    rwa [Q.ord_zero g, inf_top_eq] at h
  exact ⟨{
    toPolys := Q.polys
    Good := Q.Good
    prime := Q.prime
    eventually_good := Q.eventually_good
    good_of_split := Q.good_of_split
    share := Q.share
    neutral_ord g := by obtain ⟨p, rfl⟩ := up g; simpa only [asPrime_val] using neutral g
    inCap_ord g := by obtain ⟨p, rfl⟩ := up g; simp only [asPrime_val]; rw [Q.vanishingOrderFlag_eq g]; exact (steps_pad (Q.anti g)).inCap
    len_ord g a0 a1 := by obtain ⟨p, rfl⟩ := up g; simp only [asPrime_val, Q.vanishingOrderFlag_apply g a0 a1]; exact Q.rk_ord g _ ⟨a0, a1⟩
    curve_eq_ord_of_not_split {v} n := ite_eq_right_iff.2 fun h => dite_eq_right (by rwa [asPrime, dite_eq_left h])
    neutral_curve := by
      rintro ⟨_, γ⟩ g
      obtain ⟨p, rfl⟩ := up g
      simp only [ite_eq_left p.2, asPrime_val]
      rw [curveF]
      split_ifs with h
      exacts [neutral_pad (Q.anti_curve γ h) (Q.neutral_curve γ h), neutral g]
    inCap_curve := by
      rintro ⟨_, γ⟩ g
      obtain ⟨p, rfl⟩ := up g
      simp only [ite_eq_left p.2, asPrime_val]
      rw [curveF]
      split_ifs with h
      exacts [(steps_pad (Q.anti_curve γ h)).inCap, Q.vanishingOrderFlag_eq g ▸ (steps_pad (Q.anti g)).inCap]
    len_curve := by
      rintro ⟨_, γ⟩ a h
      obtain ⟨p, rfl⟩ := up (Q.good_of_split h)
      simp only [ite_eq_left p.2, asPrime_val]
      rw [Q.curveF_eq γ h]
      exact le_len_pad (Q.anti_curve γ h) total_eq (Q.rk_curve γ h)
    ker_anti := Q.ker_anti
    len_ker {ι s B _ a} g f a0 le := by
      obtain ⟨p, rfl⟩ := up g
      have : 0 ≤ ∑ i ∈ s, (B i).mass :=
        Finset.sum_nonneg fun i m => div_nonneg (mul_nonneg (f.ok i m).nonneg (sub_nonneg.2 (f.ok i m).le)) (Nat.cast_nonneg _)
      simp only [asPrime_val, Q.vanishingOrderFlag_apply g a0 (by linarith)]
      exact Q.rk_ker g f a0 le
    cost := Q.cost
    cost_one_le_constant := Q.cost_one_le_constant
    ht_ker := Q.ht_ker
    J_ord γ g ok _ := by obtain ⟨p, rfl⟩ := up g; simp only [asPrime_val]; exact Jord γ g ok
    J_curve := by
      rintro ⟨_, γ⟩ B g ok - h
      obtain ⟨p, rfl⟩ := up g
      simp only [ite_eq_left p.2, asPrime_val]
      rw [curveF]
      split_ifs with s; swap
      · exact Jord _ g ok h
      rw [mul_assoc, mass g ok h]
      exact le_J_pad (Q.anti_curve γ s) (exp_pos _) (mul_nonneg ok.nonneg (log_natCast_nonneg _)) fun a m Δ d =>
        (Q.curve_vanish γ s ok m d.1 d.2).mono fun ω k e => k (e s)
    far := Q.far
    vanish_deep {p B a a' Δ} g ok a0 le a1 d h := by
      filter_upwards [Q.vanish g ok a0 le a1 d h, ae_liesOver 𝒟 p] with ω k o
      simp only [asPrime_val, Q.vanishingOrderFlag_apply g (a0.trans le) a1, Q.vanishingOrderFlag_apply g a0 (le.trans a1)]
      exact k.le o.regular (mul_pos d o.pos)
    onto_deep {p ι s B a ξ Δ} g f a0 a1 d k := by
      filter_upwards [Q.onto g f ⟨a0, a1⟩ k, ae_liesOver 𝒟 p] with ω h o
      refine (Q.gap_le g _ f a0 (fun i m => (k i m).2.2) _).antisymm ?_
      simp -failIfUnchanged only [asPrime_val, Q.vanishingOrderFlag_apply g a0 a1]
      exact h.trans (excess_val_inf_le_deepAt o.regular (mul_pos d o.pos) ..)
    place v := place (asPrime v.1) v.2
    isPlace := by
      rintro ⟨_, γ⟩ g
      obtain ⟨p, rfl⟩ := up g
      simp only [asPrime_val]
      exact ⟨_, (good p γ g).1, fun h => ((good p γ g).2 h).1⟩
    curve_vanish := by
      rintro ⟨_, γ⟩ B h
      obtain ⟨p, rfl⟩ := up (Q.good_of_split h)
      dsimp only
      rw [ite_eq_left p.2, asPrime_val]
      exact ((good p γ (Q.good_of_split h)).2 h).2 B
    generate S f cont h := Q.generate S cont fun p g n => (Q.ae_isPlace g).mono fun ω => h p ω _ g n }⟩

end Square
end FiniteCoverTheory.DivisibilityMarkings.Av
