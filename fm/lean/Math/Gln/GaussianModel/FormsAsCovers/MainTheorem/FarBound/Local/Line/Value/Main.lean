import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.PeriodChange
import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.UniformRounding

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 400000

noncomputable section
namespace FormsAsCovers.Summit.Far.Line
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational Tests.Filtration Robustness.Ranks
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open Transport.Frame (irreg)
open scoped Grand.GradedComplexes

theorem IsTestValue.spanError_le {r N} {l : Stage r} {M Z : l.Mod} {Q a η t σ} (h : IsTestValue l N a t σ) (q : l.κ.Has l.h Q) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q)
    (k : ∀ n ∈ Icc 1 N, spanError u v (n • l.h) ≤ η) : |σ M - t Q| ≤ a * (3 * (N * η)) := by
  have p c := And.intro (isoError_nonneg (u.app c)) (And.intro (isoError_nonneg (v.app c)) (Frame.irreg_nonneg Q c))
  unfold spanError at k
  have x := h.near (η := η) u fun n m => by linarith only [k n m, p (n • l.h)]
  have y := h.near (η := η) v fun n m => by linarith only [k n m, p (n • l.h)]
  have z := h.rows (η := η) q fun n m => by linarith only [k n m, p (n • l.h)]
  refine abs_le.2 ⟨?_, ?_⟩ <;> linarith [abs_le.1 x, abs_le.1 y, abs_le.1 z]

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] {d d' n n' K : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Lines ι X X'}
  {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {W : WideMod Y H R} {m B η : ℝ}

namespace Lines
variable (f)

theorem unit_single (i) (c : ℚ) : f.unit (Pi.single i c) ∈ X'.self.all.sec ((c : ℝ) • f.υ i) := by
  simpa only [Fintype.sum_eq_single i fun j n => show (((Pi.single i c : ι → ℚ) j : ℚ) : ℝ) • f.υ j = 0 by simp [n], Pi.single_eq_same] using f.unit_mem (Pi.single i c)

theorem unit_neg (w) : f.unit (-w) * f.unit w = 1 ∧ f.unit w * f.unit (-w) = 1 := by simp [← f.unit.map_add_eq_mul]

namespace Fits
variable {f} (k : f.Fits H H') {c : ℚ} (i : ι)

theorem tip_true_sub_tip_false : (k.tip (i, true)).1 - (k.tip (i, false)).1 = f.υ i := posPart_sub_negPart _

theorem unit_single_mem_sec_tip (p : 0 ≤ c) : f.unit (Pi.single i c) ∈ X'.self.all.sec ↑((c : ℝ) • k.tip (i, true)) :=
  X'.self.sec_le (smul_le_smul_of_nonneg_left le_sup_left (Rat.cast_nonneg.2 p)) (f.unit_single i c)

theorem unit_back : f.unit (-Pi.single i c) ∈ X'.self.all.sec ↑((c : ℝ) • k.tip (i, false) - (c : ℝ) • k.tip (i, true)) := by
  rw [← Pi.single_neg]; exact X'.self.sec_le (le_of_eq (by rw [← k.tip_true_sub_tip_false]; push_cast; module)) (f.unit_single i (-c))

theorem smul_tip_inf_eq_zero (p : 0 ≤ c) : ((c : ℝ) • k.tip (i, true)).1 ⊓ ((c : ℝ) • k.tip (i, false)).1 = 0 := funext fun x =>
  (mul_min_of_nonneg _ _ (Rat.cast_nonneg.2 p)).symm.trans (mul_eq_zero_of_right _ (posPart_inf_negPart_eq_zero (f.υ i x)))

abbrev scalar (K : ℕ) (x : Subring.center X'.self.Ring) : Form (X'.self.all.deg H') := .of (X'.self.all.cen ((K : ℝ) • k.tip (i, true)) x) (of_mem ((K : ℝ) • k.tip (i, true)) _)

abbrev power (K : ℕ) := k.scalar i K ⟨_, f.central (stride K (i, true))⟩

theorem noZero : (X'.self.all.axes H').NoZero {(k.scalar i K 1).x, (k.power i K).x} :=
  noZero_unit (k.smul_tip_inf_eq_zero i K.cast_nonneg) (k.unit_single_mem_sec_tip i K.cast_nonneg) (k.unit_back i) (f.unit_neg _).1

theorem generates {a : Deg H'} (c : a ∈ (X'.self.all.rich H').nef) {o : ι → ℕ} (l : (d' + 1) ^ 2 < o i) :
    Generates (X'.self.all.deg H') (k.scalar i K 1).x (k.power i K).x (node (k.scalar · K 1) a o) (k.scalar i K 1).g := by
  refine generates_unit (V := (K : ℝ) • f.υ i) (f.convex_unit ..) (funext fun x => (mul_max_of_nonneg _ _ K.cast_nonneg).trans (by simp [max_comm]))
    (k.unit_single_mem_sec_tip i K.cast_nonneg) (by simpa [Pi.single_neg] using f.unit_single i (-K)) (f.unit_neg (Pi.single i K)).2 ?_
  obtain ⟨o, rfl⟩ := le_iff_exists_add'.1 (show Pi.single i ((d' + 1) ^ 2) ≤ o from fun j => by rw [Pi.single_apply]; split; exacts [by subst j; exact l.le, zero_le])
  have nef i : (K : ℝ) • k.tip (i, true) ∈ (X'.self.all.rich H').nef := PointedCone.smul_mem _ K.cast_nonneg (f.convex_pole _)
  change node (k.scalar · K 1) a (o + Pi.single i ((d' + 1) ^ 2)) + (k.scalar i K 1).g - (d' + 1) ^ 2 • (k.scalar i K 1).g ∈ (X'.self.all.rich H').nef
  rw [node_add, add_right_comm, add_sub_cancel_right]
  exact add_mem (add_mem c (sum_mem fun i _ => nsmul_mem (nef i) (o i))) (nef i)

theorem node_eq (a o) : node (k.scalar · K 1) a o = a + ∑ i, o i • (K : ℝ) • k.tip (i, true) := rfl

theorem mid_node (a o) : k.mid (node (k.scalar · K 1) a o) = k.mid a := by simp [node_eq]

theorem breadth_node (a o) : f.breadth i (node (k.scalar · K 1) a o) = f.breadth i a + o i * K := by simp [node_eq, breadth_tip_eq_ite]

theorem spanError_node {Z A : GrMod (X'.self.all.deg H') (Spaces R)} {Q : (X'.self.all.axes H').Mod R} (u : Z ⟶ A) (v : Z ⟶ coh 0 Q) (a) (o : ℕ) :
    spanError u v (a + (o * K : ℝ) • k.ends) = spanError u v (node (k.scalar · (2 * K) 1) a fun _ => o) := by
  have e : (node (k.scalar · (2 * K) 1) a (fun _ => o) - (a + (o * K : ℝ) • k.ends)).1 = (o * K : ℝ) • ∑ i, f.υ i := by
    simp only [node_eq, ends, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib, ← smul_sum, ← k.tip_true_sub_tip_false, sum_sub_distrib]; push_cast; module
  generalize node (k.scalar · (2 * K) 1) a (fun _ => o) = b, a + (o * K : ℝ) • k.ends = a at e
  have p : f.unit (fun _ => o * K) ∈ X'.self.all.sec ↑(b - a) := X'.self.sec_le (by rw [e, smul_sum]; simp) (f.unit_mem _)
  have q : f.unit (-fun _ : ι => (o * K : ℚ)) ∈ X'.self.all.sec ↑(-(b - a)) := X'.self.sec_le (by rw [Submodule.coe_neg, e, smul_sum]; simp) (f.unit_mem _)
  exact spanError_unit u v (of_mem ..) ((of_mul q p (neg_add_cancel _)).symm.trans (by rw [(f.unit_neg _).1, of_one]))
    ((of_mul p q (add_neg_cancel _)).symm.trans (by rw [(f.unit_neg _).2, of_one]))

end Fits
end Lines

theorem Shift.mono_eqn (S : Shift f Y) (k : f.Fits H H') (T) {g : Deg H'} (p : 0 ≤ g.1) (z : k.mid g = 0) (a) : Mono ((S.free k T W).act a (a + g) (X'.self.all.of g 1)) :=
  have : IsIso (W.act (k.mid a) (k.mid a + k.mid g) (Y.wide.of (k.mid g) 1)) := by rw [z, of_one, add_zero, W.act_one]; infer_instance
  have := mono_comp' (inferInstance : Mono ((S.corner k T W).incl.app a)) (IsIso.mono_of_iso (W.act (k.mid a) (k.mid a + k.mid g) (Y.wide.of (k.mid g) 1)))
  mono_of_mono_fac (S.eqn_incl (T := T) (W := W) k p a)

irreducible_def Sizes.stretch {k} (z : Sizes d d' k) : ℝ := 2 * ((16 * z.N) ^ k * (((d' + 2) ^ z.N + 2) * z.L))

namespace Levels.Late
variable {L : Levels f H H'} {S : Shift f Y} {z : Sizes d d' (Fintype.card ι)} (l : L.Late z n) (w : L.IsRegular S z.M W m η)
include l w

set_option maxHeartbeats 1600000 in
theorem exists_span {q : ℕ+} (large : 2 * d' + 2 ≤ q) (next : ((q : ℕ) * 4 ^ n : ℝ) = 4 ^ n') {Q m'}
    (r : L.IsRounded z n (S.free L.fits (q * z.period n) W) m' (z.error n m η / (q : ℕ) ^ Fintype.card ι) Q) :
    ∃ (Z : (L.stage R n').Mod) (u : Z ⟶ S.free L.fits (q * z.period n) W) (v : Z ⟶ coh 0 Q), ∀ j ∈ Icc 1 z.N, spanError u v (j • L.pol n') ≤ z.stretch * z.error n m η := by
  obtain ⟨⟨Z, u, v, near⟩, m0, η0⟩ := And.intro r.near w.nonneg
  have pos : 0 ≤ z.error n m η := by unfold Sizes.error; positivity
  have four := pow_pos (four_pos (α := ℝ)) n
  have row (j : ℕ) o : node (L.fits.scalar · (2 * 4 ^ n) 1) (node (L.fits.scalar · (2 * 4 ^ n) 1) (L.pol n) (fun _ => 2 * d') + j • (L.ample_pol n).axes.h) o =
      node (L.fits.scalar · (2 * 4 ^ n) 1) ((j + 1) • L.pol n) fun i => o i + 2 * d' := by simp only [L.fits.node_eq, add_smul, sum_add_distrib, IsAmple.axes_h]; abel
  have wide j (lt : j < z.N) (o : ι → ℕ) (le : o ≤ fun _ => z.N * q) (c) (e : node (L.fits.scalar · (2 * 4 ^ n) 1) ((j + 1) • L.pol n) (fun i => o i + 2 * d') = c) i :
      2 * 4 ^ n ≤ f.breadth i c ∧ f.breadth i c + 4 * 4 ^ n ≤ ((q * z.period n : ℕ+) : ℕ) := by
    have : ((j + 1) * 3 + (o i + 2 * d') * 2 + 4 : ℝ) ≤ (q : ℕ) * (16 * (z.M : ℕ)) := by
      norm_cast; nlinarith only [lt, show o i ≤ z.N * q from le i, large, show z.N ≤ z.M by have := z.le; omega, Nat.zero_le j, Nat.zero_le d']
    rw [← e, L.fits.breadth_node, map_nsmul, nsmul_eq_mul]; push_cast; rw [z.cast_period]
    constructor <;> nlinarith only [this, four, l.breadth i, j.cast_nonneg (α := ℝ), d'.cast_nonneg (α := ℝ), (o i).cast_nonneg (α := ℝ)]
  refine (exists_stretch (𝔸 := X'.self.all.axes H') (A := S.free L.fits (q * z.period n) W) u v (x := (L.fits.scalar · (2 * 4 ^ n) 1)) (y := (L.fits.power · (2 * 4 ^ n)))
    (fun _ => rfl) (L.fits.noZero ·) (L.ample_pol n).axes (node (L.fits.scalar · (2 * 4 ^ n) 1) (L.pol n) fun _ => 2 * d') (N := z.N) (D := (d' + 1) ^ 2) (top := z.N * q)
    (e := z.L * (z.error n m η / (q : ℕ) ^ Fintype.card ι)) (fun j _ i => L.fits.generates i (nsmul_mem (L.ample_pol n).nef j))
    (fun c i => S.mono_eqn L.fits _ (g := ((2 * 4 ^ n : ℕ) : ℝ) • L.fits.tip (i, true)) (smul_nonneg (Nat.cast_nonneg _) le_sup_right) (by simp) c) ?free ?size ?near).elim
    fun Γ ⟨u, v, h⟩ => ?_
  case free =>
    intro j lt o le i
    have k := wide j lt o le _ (row j o).symm i
    refine isFreeAt_pair (S.gap_line (K := 2 * 4 ^ n) L.fits _ W le_rfl (e := (i, true)) ?_ ?_) <;>
      rw [map_add, map_smul, L.fits.breadth_tip_eq_ite, ite_eq_left rfl, smul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] <;> linarith only [k]
  case size =>
    refine fun j lt => ⟨fun i => (f.breadth i ((j + 1) • L.pol n) + 2 * d' * (2 * 4 ^ n)) / ((q * z.period n : ℕ+) : ℕ), fun _ => 2 * 4 ^ n / ((q * z.period n : ℕ+) : ℕ),
      len (W.obj (L.fits.mid ((j + 1) • L.pol n))), fun o le => ?_⟩
    rw [row, S.len_free L.fits fun i => by constructor <;> linarith only [wide j lt o le _ rfl i, four], L.fits.mid_node]
    exact congrArg (· * _) (prod_congr rfl fun i _ => by rw [L.fits.breadth_node]; push_cast; ring)
  case near =>
    intro j lt o le c e
    rw [row] at e
    have tip {x : ℝ} (p : 0 ≤ x) e : x • L.fits.tip e ∈ (X'.self.all.rich H').nef := PointedCone.smul_mem _ p (f.convex_pole e)
    have mem : c ∈ (L.stage R n).window (2 * z.N) := by
      have top i : (0 : ℝ) ≤ (z.N - (o i + 2 * d') * 2) * 4 ^ n :=
        mul_nonneg (sub_nonneg.2 (by norm_cast; linarith only [z.long, show o i ≤ (d' + 1) ^ 2 + 1 from le i])) four.le
      refine ⟨Set.mem_of_eq_of_mem (show c - L.pol n = _ from ?_) (add_mem (nsmul_mem (L.ample_pol n).nef j)
        (sum_mem fun i (_ : i ∈ univ) => nsmul_mem (tip (2 * 4 ^ n).cast_nonneg (i, true)) (o i + 2 * d'))),
        Set.mem_of_eq_of_mem (show (2 * z.N) • L.pol n - c = _ from ?_) (add_mem (add_mem (nef_sub (m := j + 1) (L.ample_pol n).nef lt) (nsmul_mem L.ample.nef z.N))
          (sum_mem fun i (_ : i ∈ univ) => Set.mem_of_eq_of_mem (x := (z.N * 4 ^ n : ℝ) • ∑ b, L.fits.tip (i, b) - (o i + 2 * d') • ((2 * 4 ^ n : ℕ) : ℝ) • L.fits.tip (i, true))
            (by rw [Fintype.sum_bool]; module) (add_mem (tip (top i) (i, true)) (tip (x := z.N * 4 ^ n) (by positivity) (i, false)))))⟩
      · rw [e, L.fits.node_eq]; module
      rw [e, L.fits.node_eq, sum_sub_distrib, ← smul_sum, pol, Lines.Fits.ends, Fintype.sum_prod_type]; module
    obtain ⟨iso, k⟩ := near c (sub_add_cancel c (L.pol n) ▸ add_mem mem.1 (L.ample_pol n).nef : c ∈ (X'.self.all.rich H').nef) mem.2
    refine ⟨iso, k (l.isRow mem), (l.defect_free_period_le w q ⟨fun i => ?_, ?_⟩).trans (le_mul_of_one_le_left (by positivity) (mod_cast z.pos.2))⟩
    · have := ((l.isRow mem).breadth i).2
      rw [map_sub, IsAmple.axes_h]
      simp only [e, L.fits.breadth_node, map_nsmul, nsmul_eq_mul] at this ⊢; push_cast at this ⊢
      constructor <;> nlinarith only [this, four, l.breadth i, j.cast_nonneg (α := ℝ), d'.cast_nonneg (α := ℝ), (o i).cast_nonneg (α := ℝ), z.L.cast_nonneg (α := ℝ)]
    refine (Dom.of_abs L.nef_mid (x := j + 1 - d') ?_).congr rfl (by rw [map_sub, e, L.fits.mid_node, IsAmple.axes_h, map_nsmul, map_nsmul, mid_pol]; module)
    exact abs_sub_le_of_nonneg_of_le (by positivity) (by norm_cast; omega) d'.cast_nonneg (by norm_cast; nlinarith only [z.long, Nat.zero_le z.L, Nat.zero_le d'])
  refine ⟨Γ, u, v, fun j mem => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (mem_Icc.1 mem).1
  obtain ⟨o, e⟩ := Nat.exists_eq_add_of_lt (show 2 * d' + (j + 1) < (j + 1) * q by nlinarith only [large, Nat.zero_le j, Nat.zero_le d'])
  have := h j (mem_Icc.1 mem).2 (o + 1) (mem_Icc.2 ⟨le_add_self, le_trans (by omega) (Nat.mul_le_mul_right q (mem_Icc.1 mem).2)⟩)
  rw [row, ← L.fits.spanError_node] at this
  refine le_of_eq_of_le (congrArg _ ?_) (this.trans ?_)
  · replace e : ((j + 1) * (q : ℕ) : ℝ) = 2 * d' + (j + 1) + o + 1 := mod_cast e
    rw [pol, pol, ← next]; linear_combination (norm := module) (e * 4 ^ n) • L.fits.ends
  grw [show (8 * ((z.N * q : ℕ) + 1) : ℝ) ≤ 16 * z.N * (q : ℕ) by norm_cast; nlinarith only [z.pos.1, q.pos], mul_pow _ ((q : ℕ) : ℝ), Sizes.stretch_def]
  exact le_of_eq (by field_simp)

theorem exists_common (lt : n + d' < n') : ∃ Q, L.Has Q ∧ (z.period n' : ℕ) ^ Fintype.card ι * size (L.pol n) Q ≤ (z.period n : ℕ) ^ Fintype.card ι * (z.L * m) ∧
    ∀ {t B σ}, (IsTestValue (L.stage R n) z.N (L.norm B n) t σ → |(z.period n : ℕ) ^ Fintype.card ι * σ (S.free L.fits (z.period n) W) -
      (z.period n' : ℕ) ^ Fintype.card ι * t Q| ≤ z.gain * B * (2 * (z.N * (z.L * z.error n m η)))) ∧
    (IsTestValue (L.stage R n') z.N (L.norm B n') t σ →
      |(z.period n' : ℕ) ^ Fintype.card ι * (σ (S.free L.fits (z.period n') W) - t Q)| ≤ z.gain * B * (3 * (z.N * (z.stretch * z.error n m η)))) := by
  obtain ⟨q, large, next, e⟩ : ∃ q : ℕ+, 2 * d' + 2 ≤ q ∧ ((q : ℕ) * 4 ^ n : ℝ) = 4 ^ n' ∧ z.period n' = q * z.period n := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (le_self_add.trans lt.le)
    exact ⟨4 ^ j, le_trans (by omega) (Nat.mul_le_pow (a := 4) (by simp) j), by simp [pow_add], by simp only [Sizes.period, pow_add, mul_left_comm]⟩
  obtain ⟨Q, r⟩ := l.exists_rounded w q
  obtain ⟨⟨Z, u, v, h⟩, Z', u', v', near⟩ := And.intro (l.exists_span w large next r) r.near
  refine ⟨Q, r.has, by grw [r.size, e]; push_cast; rw [mul_pow]; exact le_of_eq (by field_simp), fun {t B σ} => ⟨fun k => ?_, fun k => scale_le (L := L) ?_⟩⟩; swap
  · rw [e]; exact k.spanError_le (has_iff.2 r.has) u v h
  have y := k.span (has_iff.2 r.has) u' v' fun j m =>
    have m := mem_window (l := L.stage R n) (Icc_subset_Icc_right (Nat.le_mul_of_pos_left _ two_pos) m)
    (near (j • L.pol n) (nsmul_mem (L.ample_pol n).nef j) m.2).imp_right (· (l.isRow m))
  rw [l.testExtension_free_period_mul k q, e]
  generalize σ (S.free L.fits (q * z.period n) W) = x at y
  refine le_of_eq_of_le (congrArg _ (by push_cast; ring)) (scale_le (L := L) (n := n) (x := (q : ℕ) ^ Fintype.card ι * (x - t Q)) ?_)
  grw [abs_mul, y, abs_of_nonneg (by positivity)]; exact le_of_eq (by field_simp)

theorem descent (lt : n + d' < n') {t σ σ'} (h : IsTestValue (L.stage R n) z.N (L.norm B n) t σ) (h' : IsTestValue (L.stage R n') z.N (L.norm B n') t σ') :
    |(z.period n : ℕ) ^ Fintype.card ι * σ (S.free L.fits (z.period n) W) - (z.period n' : ℕ) ^ Fintype.card ι * σ' (S.free L.fits (z.period n') W)| ≤
      z.gain * B * (z.N * (2 * z.L + 3 * z.stretch) * z.error n m η) := by
  obtain ⟨Q, -, -, k⟩ := l.exists_common w lt
  exact (abs_sub_le ..).trans ((add_le_add (k.1 h) ((abs_sub_comm ..).trans_le ((congrArg abs (mul_sub ..)).symm.trans_le (k.2 h')))).trans_eq (by ring))

end Levels.Late
end FormsAsCovers.Summit.Far.Line
