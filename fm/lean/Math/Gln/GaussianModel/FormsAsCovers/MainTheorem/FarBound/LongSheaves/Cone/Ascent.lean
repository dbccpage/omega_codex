import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.Local.Line.Value.Main

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open CategoryTheory Limits RamanujanBound RamanujanBound.Axes Transport Finset Filter Topology GenericFibreTheory.Rational Tests.Filtration Robustness.Ranks _root_.FormsAsCovers.Summit.Far.Line
open Levels (pol mid_pol)
open Grand.Limit (Divisors IsConvex)
open Language.Thick (coh)
open Transport.Frame (irreg)
open scoped Grand.GradedComplexes

variable {P P' ι : Type} [Divisors P] [Divisors P'] [Fintype ι] [DecidableEq ι] {d d' : ℕ} {X : Summit.Model P d} {X' : Summit.Model P' d'} {f : Lines ι X X'}
  {H : (convex P).Convex} {H' : (convex P').Convex} {Y : X.Over} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] (L : Levels f H H') (z : Sizes d d' (Fintype.card ι))
  (W : WideMod Y H R) (m η : ℝ)

def IsNearlyRegularAlongRay (c : Deg H) : Prop := ∃ 𝔹 : Axes (Y.wide.deg H) d, 𝔹.h = L.fits.mid L.h ∧
  ∀ j : ℤ, |j| ≤ reach d d' (Fintype.card ι) → ∀ a, a = c + j • 𝔹.h → koszulHomologyLength₃ 𝔹 W a ≤ η ∧ len (W.obj a) ≤ m

def IsStraight : Prop := ∀ j : ℤ, j.natAbs ≤ 2 * z.N + z.L → IsNearlyRegularAlongRay L W m η (j • L.fits.mid L.h)

def IsKilled (Q : (X'.self.all.axes H').Mod R) : Prop := ∀ y ∈ L.kill, Shear.sec y.cen y.g Q = 0

structure IsRounding (n : ℕ) (M : (L.stage R n).Mod) (e : ℝ) (Q : (X'.self.all.axes H').Mod R) : Prop where
  killed : IsKilled L Q
  near : ∃ (Z : (L.stage R n).Mod) (u : Z ⟶ M) (v : Z ⟶ coh 0 Q), ∀ c : Deg H', IsConvex c.1 → IsConvex ((2 * z.N) • L.pol n - c).1 → IsIso (u.app c) ∧
    (L.IsRow n (2 * z.N) c → (∀ t < z.L, IsNearlyRegularAlongRay L W m η (L.fits.mid c + t • L.fits.mid L.h)) → isoError (v.app c) + irreg Q c ≤ z.L * e)

structure IsBounded (n : ℕ) (t : (X'.self.all.axes H').Mod R → ℝ) (B : ℝ) : Prop where
  nonneg : 0 ≤ B
  add ⦃E F G⦄ : IsExt E F G → IsKilled L E → IsKilled L F → IsKilled L G → t F = t E + t G
  le ⦃E⦄ : IsKilled L E → |t E| ≤ L.norm B n * size (L.pol n) E

variable (R) in
abbrev loose (n : ℕ) : Stage d' := { L.stage R n with κ := ⟨∅, L.kill, ∅⟩ }

variable {L z W m η} {S : Shift f Y} {n n' : ℕ} {c : Deg H'} {t : (X'.self.all.axes H').Mod R → ℝ} {B : ℝ}

omit [Algebra ℚ R] in
theorem IsStraight.at (w : IsStraight L z W m η) (j : ℤ) (l : j.natAbs ≤ 2 * z.N + z.L) {a} (e : a = j • L.fits.mid L.h) : IsNearlyRegularAlongRay L W m η a := e ▸ w j l

theorem IsStraight.nonneg (w : IsStraight L z W m η) : 0 ≤ m ∧ 0 ≤ η :=
  let ⟨_, _, h⟩ := w 0 (by simp); (h 0 (by simp) _ rfl).symm.imp (len_nonneg _).trans (koszulHomologyLength_nonneg₂ ..).trans

theorem has_loose {Q} : (loose R L n).κ.Has (L.pol n) Q ↔ IsKilled (R := R) L Q := ⟨(·.2), fun h => ⟨tendsto_const_nhds.congr fun _ => (@Real.iSup_of_isEmpty _ ⟨fun s => s.2.1⟩ _).symm, h, fun _ => False.elim⟩⟩

variable (l : L.Late z n)
include l

theorem IsBounded.exists_isTestExtension_of_isBounded (h : IsBounded L n t B) : ∃ σ, IsTestValue (loose R L n) z.N (L.norm B n) t σ := z.worth rfl { l.isSmall (R := R) z.pos.1 le_self_add with }
  (fun _ _ _ e x y w => h.add e x.2 y.2 w.2) (div_nonneg h.1 (by simp)) fun _ q => h.le q.2

theorem flaw_free_le_error (row : L.IsRow n (2 * z.N + z.L) c) (w : IsNearlyRegularAlongRay L W m η (L.fits.mid c)) : koszulHomologyLength₃ (L.ample_pol n).axes (S.free L.fits (z.period n) W) c ≤ z.error n m η := by
  obtain ⟨𝔹, e, ex⟩ := w
  have two := l.two_le
  obtain ⟨K, lo, hi⟩ : ∃ K : ℕ, K ≤ (4 ^ n - 2 ^ n : ℝ) / 8 ∧ (4 ^ n - 2 ^ n : ℝ) / 8 < K + 1 := ⟨_, Nat.floor_le (by linarith), Nat.lt_floor_add_one _⟩
  have top : ((2 * z.N + z.L : ℕ) + reach d d' (Fintype.card ι) : ℝ) ≤ (z.M : ℕ) := mod_cast z.le
  have one : (1 : ℝ) ≤ (z.M : ℕ) := mod_cast z.M.pos
  refine (S.defect_free_le (K := K) L.fits _ W (L.ample_pol n).axes (L.ample_pol n) 𝔹 (e.trans (L.mid_pol n).symm) (δ := 16 * (z.M : ℕ) * 2 ^ n) (m := m) (η := η) ?_ (by positivity)
    (fun i => ⟨le_trans (by linarith) (l.breadth i).1, ?_⟩) (fun i => ⟨by linarith [row.breadth i], ?_⟩) fun j small a eq => ?_).trans_eq ?_
  · refine (add_nonneg (sub_nonneg.2 l.up_le) (smul_nonneg (show (0 : ℝ) ≤ 4 ^ n - 2 ^ n - 8 * K by linarith) L.ends_nonneg)).trans_eq ?_
    rw [IsAmple.axes_h, pol, e]; push_cast; module
  · rw [IsAmple.axes_h, pol, map_add, map_smul, L.fits.breadth_ends, smul_eq_mul, f.breadth_eq]; nlinarith only [l.slope (i, true), l.slope (i, false), two, hi, one]
  · grw [z.cast_period, (row.breadth i).2, IsAmple.axes_h, (l.breadth i).2, ← add_mul, top]; nlinarith only [one, two]
  · exact ex j small a eq
  rw [z.cast_period, Sizes.error, show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]; field_simp

theorem defect_free_period_le_of_ray (q : ℕ+) (row : L.IsRow n (2 * z.N + z.L) c) (w : IsNearlyRegularAlongRay L W m η (L.fits.mid c)) :
    koszulHomologyLength₃ (L.ample_pol n).axes (S.free L.fits (q * z.period n) W) c ≤ z.error n m η / (q : ℕ) ^ Fintype.card ι := by
  obtain ⟨P, ψ, x, y⟩ := Levels.exists_tiling n W L S q (z.period n)
  refine (le_div_iff₀' (by simp)).2 ((x (koszulHomologyLength₃ (L.ample_pol n).axes · c) fun _ _ => defect_biprod ..).symm.trans_le ((defect_le_add_of_isoError_le ψ fun j m =>
    y _ (l.within (l.isRow_add row le_rfl) (le_trans (by unfold reach; omega) z.le) le_rfl)).1.trans ?_))
  rw [mul_zero, add_zero]; exact flaw_free_le_error l row w

variable (w : IsStraight L z W m η)
include w

theorem exists_rounding (kill : ∀ y ∈ L.kill, ∀ T a c, (S.free L.fits T W).act a c y.x = 0) (q : ℕ+) :
    ∃ Q, IsRounding L z W m η n (S.free L.fits (q * z.period n) W) (z.error n m η / (q : ℕ) ^ Fintype.card ι) Q := by
  obtain ⟨Q, h⟩ := z.bare (L.stage R n) (S.free L.fits (q * z.period n) W)
  obtain ⟨Z, u, v, near⟩ := h.near
  exact ⟨Q, fun y m => h.kill y ((l.isSmall (R := R) z.pos.2 le_add_self).kill y m) fun _ _ => kill y m .., Z, u, v, fun c x y => (near c x y).imp_right fun h row k => h _ fun j o =>
    ⟨defect_free_period_le_of_ray l q (l.isRow (mem_window (l := L.stage R n) (mem_Icc.2 (by omega)))) (w.at (j + 1) (by omega) (by rw [map_nsmul, mid_pol]; module)),
      defect_free_period_le_of_ray l q (l.isRow_add row (Nat.add_le_add_left o.le _)) (by rw [map_add, map_nsmul, mid_pol]; exact k j o)⟩⟩

theorem IsRounding.abs_sub_le_of_isRounding {M e Q a σ} (r : IsRounding L z W m η n M e Q) (k : IsTestValue (loose R L n) z.N a t σ) : |σ M - t Q| ≤ 2 * (a * (z.N * (z.L * e))) := by
  obtain ⟨Z, u, v, near⟩ := r.near
  refine k.span (has_loose.2 r.killed) u v fun j i => ?_
  have m := mem_window (l := L.stage R n) (Icc_subset_Icc_right (Nat.le_mul_of_pos_left _ two_pos) i); have := (mem_Icc.1 i).2
  exact (near (j • L.pol n) (nsmul_mem (L.ample_pol n).nef j) m.2).imp_right (· (l.isRow m) fun t lt => w.at (j + t) (by omega) (by rw [map_nsmul, mid_pol]; module))

set_option maxHeartbeats 1600000 in
theorem exists_stretched {q : ℕ+} (large : 2 * d' + 2 ≤ q) (next : ((q : ℕ) * 4 ^ n : ℝ) = 4 ^ n') {Q}
    (r : IsRounding L z W m η n (S.free L.fits (q * z.period n) W) (z.error n m η / (q : ℕ) ^ Fintype.card ι) Q) :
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
    have short : d' < z.N := by nlinarith only [z.long, Nat.zero_le d']
    refine ⟨iso, k (l.isRow mem) fun t lt' => w.at (j + 1 + t) (by omega) (by rw [e, L.fits.mid_node, map_nsmul, mid_pol]; module),
      (defect_free_period_le_of_ray l q ⟨fun i => ?_, ?_⟩ (w.at (j + 1 - d') (by omega) (by rw [map_sub, e, L.fits.mid_node, IsAmple.axes_h, map_nsmul, map_nsmul, mid_pol]; module))).trans (le_mul_of_one_le_left (by positivity) (mod_cast z.pos.2))⟩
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

theorem ascent (kill : ∀ y ∈ L.kill, ∀ T a c, (S.free L.fits T W).act a c y.x = 0) (lt : n + d' < n') (low : IsBounded L n t B) (high : IsBounded L n' t B) {Q Q'}
    (r : IsRounding L z W m η n (S.free L.fits (z.period n) W) (z.error n m η) Q) (r' : IsRounding L z W m η n' (S.free L.fits (z.period n') W) (z.error n' m η) Q') :
    |(z.period n : ℕ) ^ Fintype.card ι * t Q - (z.period n' : ℕ) ^ Fintype.card ι * t Q'| ≤ z.gain * B * (z.N * (6 * z.L + 3 * z.stretch) * z.error n m η) := by
  obtain ⟨q, large, next, e⟩ : ∃ q : ℕ+, 2 * d' + 2 ≤ q ∧ ((q : ℕ) * 4 ^ n : ℝ) = 4 ^ n' ∧ z.period n' = q * z.period n := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (le_self_add.trans lt.le)
    exact ⟨4 ^ j, le_trans (by omega) (Nat.mul_le_pow (a := 4) (by simp) j), by simp [pow_add], by simp only [Sizes.period, pow_add, mul_left_comm]⟩
  have l' := l.mono (le_self_add.trans lt.le)
  obtain ⟨⟨σ, k⟩, ⟨σ', k'⟩, E, s⟩ := And.intro (low.exists_isTestExtension_of_isBounded l) (And.intro (high.exists_isTestExtension_of_isBounded l') (exists_rounding l w kill q))
  obtain ⟨⟨Z, u, v, h⟩, M, ψ, sum, iso⟩ := And.intro (exists_stretched l w large next s) (Levels.exists_tiling n W L S q (z.period n))
  have same := (sub_eq_zero.1 (abs_nonpos_iff.1 ((k.near ψ fun j m => iso _ (l.within_pol m)).trans_eq (by simp)))).symm.trans (sum σ k.sum)
  have a := Levels.scale_le (z := z) (L := L) ((r.abs_sub_le_of_isRounding l w k).trans_eq (mul_left_comm ..))
  have b := Levels.scale_le (z := z) (L := L) ((r'.abs_sub_le_of_isRounding l' w k').trans_eq (mul_left_comm ..))
  have c := Levels.scale_le (z := z) (L := L) (k'.spanError_le (has_loose.2 s.killed) u v h)
  have g := Levels.scale_le (z := z) (L := L) (n := n) (B := B) (x := (q : ℕ) ^ Fintype.card ι * (σ (S.free L.fits (q * z.period n) W) - t E)) (y := 2 * (z.N * (z.L * z.error n m η)))
    (by grw [abs_mul, s.abs_sub_le_of_isRounding l w k, abs_of_nonneg (by positivity)]; exact le_of_eq (by field_simp))
  have less : z.gain * B * (z.N * (z.L * z.error n' m η)) ≤ z.gain * B * (z.N * (z.L * z.error n m η)) := by
    have := w.nonneg.1; have := low.nonneg; unfold Sizes.error Sizes.gain; gcongr; exacts [one_le_two, by omega]
  rw [same] at a; rw [← e] at c
  have pow : (z.period n' : ℕ) ^ Fintype.card ι * t E = (z.period n : ℕ) ^ Fintype.card ι * ((q : ℕ) ^ Fintype.card ι * t E) := by rw [e]; push_cast; ring
  rw [abs_le] at a b c g ⊢; constructor <;> linarith only [a, b, c, g, less, pow]

end FormsAsCovers.Summit.Far.Wide
