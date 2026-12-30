import Gln.GaussianModel.FormsAsCovers.SheafTests.TotalSpace.ClippedTests

noncomputable section

namespace FormsAsCovers.Tests

open Filter Space Sheaves
open MvPolynomial (X aeval)

variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k m n : ℕ} {Y : Space P} {B H Φ : P → ℝ} {R s : ℝ}

namespace Patch

variable (π : Patch Y k Λ) {w : Weight Λ} {x : Fin k ⊕ Fin k → P → ℝ}

abbrev sides : Fin k ⊕ Fin k → P → ℝ := Sum.elim π.a π.b

theorem weigh_sides (w) : ∀ i, weigh π.label w (π.sides i) ∈ Y.Div := Sum.rec (π.weigh_a w) (π.weigh_b w)

theorem pos_of_sides {p} : ∀ {i}, π.sides i p ≠ 0 → 0 < π.e p
  | .inl i, h => ((π.left.nonneg i p).lt_of_ne' h).trans_le (π.left.le i p)
  | .inr i, h => ((π.right.nonneg i p).lt_of_ne' h).trans_le (π.right.le i p)

variable (x) in
def formWith (i j : Fin k) : Poly P := X (x (.inl i)) * geom (k - 1) (X (π.a i)) (-X (π.b j)) - X (x (.inr j)) * (-X (π.b j)) ^ (k - 2)

theorem normLE_formWith {T : Sheaves P} (l : 1 ≤ R) (a : ∀ i, T.Dom R (π.sides i)) (b : ∀ i, T.Dom R (x i)) (i j) :
    T.NormLE (aeval T.log (π.formWith x i j)) (k * T.price R ^ (k - 1)) := by
  have log {u} (d : T.Dom R u) := (normLE_todd_log l d).2
  have neg {x a} (h : T.NormLE x a) : T.NormLE (-x) a := by simpa only [map_neg, map_one, abs_neg, abs_one, one_mul, neg_mul] using (normLE_const (-1)).mul h
  have one : T.NormLE 1 1 := by simpa only [map_one, abs_one] using T.normLE_const 1
  have pow (n : ℕ) : T.NormLE ((-T.log (π.b j)) ^ n) (T.price R ^ n) := n.rec (by simpa) fun n h => by rw [pow_succ, pow_succ]; exact h.mul (neg (log (a (.inr j))))
  have g (n : ℕ) : T.NormLE (geom (n + 1) (T.log (π.a i)) (-T.log (π.b j))) ((n + 1) * T.price R ^ n) := by
    induction n with
    | zero => simpa [geom_succ]
    | succ n h => rw [geom_succ]; exact ((pow _).add ((log (a (.inl i))).mul h)).mono (le_of_eq (by push_cast; ring))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' π.two_le
  convert ((log (b (.inl i))).mul (g m)).add (neg ((log (b (.inr j))).mul (pow m))) using 1
  · simp [formWith, geom, sub_eq_add_neg]
  · simp; ring

theorem isTest_dom (a : ∀ i, Y.Dominates H (π.sides i)) (b : ∀ i, Y.Dominates H (x i)) (d : B ∈ Y.Div) (q : 0 ≤ B) (cv : Y.ConvexOn {p | 0 < B p} (-B)) (pos : 0 ≤ s)
    (e : ∀ i p, 0 < B p → weigh π.label w (π.sides i) p = s * x i p) : ∀ᶠ T in Y.rich, ∀ ⦃R c : ℝ⦄ ⦃χ t⦄, 1 ≤ R → R • T.H - H ∈ T.Nef → T.IsTest (T.LiesOn B) c χ →
      π.IsFar T w B χ t → T.IsTest (T.LiesOn B) (k * T.price R ^ k * s * c) t := by
  have same (i) := (cls_congr (v := s • x i) (e i) (π.weigh_sides w i) (Y.Div.smul_mem s (b i).div)).trans (cls_smul s (b i).div)
  have null (i j) : π.form w i j - .C s * π.formWith x i j ∈ Y.null B := by
    simp only [Space.mem_null, form, formWith, map_sub, map_mul, mk_X, mk_C]
    rw [show Y.cls B (weigh π.label w (π.a i)) = _ from same (.inl i), show Y.cls B (weigh π.label w (π.b j)) = _ from same (.inr j)]; ring
  filter_upwards [eventually_all.2 (a · |>.eventually), eventually_all.2 (b · |>.eventually), eventually_all.2 fun i => eventually_all.2 fun j => eventually_null (null i j) d,
    eventually_countable_forall.2 fun n => eventually_isTest _ (π.part_div d n) d q cv _ (π.exists_part B n) (by linarith [n.cast_nonneg (α := ℝ)])]
    with T a b null cov R c χ t l r test far
  obtain ⟨n, z⟩ := far.main
  have p := price_degreeNormBound_pos (T := T) l
  have := test.2
  refine (cov n _ (s * (k * T.price R ^ (k - 1) * c)) (by positivity) far.1 ?_).of_le ?_
  · rintro (_ | ⟨i, j⟩) N m
    · have := T.mass_nonneg N; rw [z N (m.mono fun p _ => min_le_right ..), abs_zero]; positivity
    have on : T.LiesOn B N := m.mono fun p _ => min_le_left ..
    have eq := null i j test on
    rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, op_mul, op_C] at eq
    rw [far.cycle on (m.mono fun p _ => min_le_right ..), eq, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg pos, mul_assoc s]
    exact mul_le_mul_of_nonneg_left ((π.normLE_formWith l (a · R r) (b · R r) i j (thick_liesOn _) test).le on) pos
  have := cost_cut_constant_pos (T := T) le_rfl
  grw [cost_auxFunction_mono_of_nonneg zero_le_one l, cost_price_sheavesConstant_sq_le_normConstant l, ← pow_sub_one_mul (n := k) (by have := π.two_le; omega)]
  exact le_of_eq (by ring)

end Patch

namespace Atlas.Net

variable {A : Atlas Y k Λ ι L} (N : A.Net) {f g : L → ℝ} {S : Set L} {c : ℝ}

variable (g) in
def reweighted (l : ℕ) (i : Fin k ⊕ Fin k) : P → ℝ := weigh (A.patch (N.chart l)).label (A.weight (N.chart l) (N.part l * g)) ((A.patch (N.chart l)).sides i)

theorem reweighted_eq (s : g ∈ A.smooth) (l i p) : N.reweighted g l i p = (N.part l * g) (A.point (N.chart l) p) * (A.patch (N.chart l)).sides i p :=
  mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun ne => weight_eq (N.part_smooth l s) (Patch.pos_of_sides _ ne))

variable (B g n Φ) in
def Tames : Prop := ∀ l < n, ∀ i, ∃ x, Y.Dominates Φ x ∧ ∀ p, 0 < B p → N.reweighted g l i p = x p

theorem isTest_tamed (h : N.Bounded H m) (b : A.Admits S B c) (cv : Y.ConvexOn {p | 0 < B p} (-B)) (smooth : g ∈ A.smooth) (z : g.support ⊆ S) (fin : ∀ l ≥ n, N.part l * g = 0)
    (convex : Φ ∈ Y.Convex) (tames : N.Tames n B Φ g) (C : ℕ) (one : 1 ≤ R) {θ : ℝ} (pos : 0 < θ) : ∃ t ≥ (0 : ℝ), ∀ᶠ T in Y.rich, T.C = C → R • T.H - (H + t • Φ) ∈ T.Nef →
      ∀ ⦃a χ⦄, T.IsTest (T.LiesOn B) a χ → T.IsTest (T.LiesOn B) (θ * a) (N.test T g B χ) := by
  obtain ⟨e, price⟩ := price_exists_degreeNormBound_eq_pow C
  choose s s0 small using fun l : ℕ => exists_pos_mul_lt (show 0 < θ / 2 / 2 ^ l by positivity) (k * ((2 * ((l + 1) ^ m * R)) ^ e) ^ k)
  obtain ⟨t, t0, big⟩ := ((eventually_ge_atTop (0 : ℝ)).and ((eventually_all_finset (.range n)).2 fun l _ => eventually_ge_atTop |(s l)⁻¹|)).exists
  have more := Y.Convex.smul_mem t0 convex
  have large (l : ℕ) : 1 ≤ (l + 1 : ℝ) ^ m := one_le_pow₀ (by simp)
  have each (l i) : ∃ x, Y.Dominates (t • Φ) x ∧ ∀ p, 0 < B p → N.reweighted g l i p = s l * x p := by
    obtain lt | ge := lt_or_ge l n
    · obtain ⟨x, dom, e⟩ := tames l lt i
      exact ⟨_, dom.smul (big l (Finset.mem_range.2 lt)), fun p q => (e p q).trans (mul_inv_cancel_left₀ (s0 l).ne' _).symm⟩
    · exact ⟨0, by simpa [Dominates] using more, fun p _ => by rw [N.reweighted_eq smooth, fin l ge]; simp⟩
  choose x dom eq using each
  have sides (l : ℕ) (i) : Y.Dominates ((l + 1 : ℝ) ^ m • (H + t • Φ)) ((A.patch (N.chart l)).sides i) := by
    have : Y.Weighs _ ((l + 1 : ℝ) ^ m • H) ((A.patch (N.chart l)).sides i) := i.rec (h l).left (h l).right
    replace := this 1 (by simp)
    rw [show ∀ u, weigh (A.patch (N.chart l)).label 1 u = u from fun _ => funext fun _ => one_mul _] at this
    exact this.mono (by rw [smul_add, add_sub_cancel_left]; exact Y.Convex.smul_mem (by positivity) more)
  refine ⟨t, t0, ?_⟩
  filter_upwards [N.isFar b smooth z, eventually_countable_forall.2 fun l => (A.patch (N.chart l)).isTest_dom (x := x l) (sides l)
    (fun i => one_smul ℝ (x l i) ▸ ((dom l i).mono (H' := H + t • Φ) (by rw [add_sub_cancel_right]; exact h.convex)).smul (abs_one.trans_le (large l))) b.div b.nonneg cv (s0 l).le (eq l)]
    with T far le const nef a χ test
  have sum := (hasSum_geometric_two' θ).mul_right a
  rw [← sum.tsum_eq]
  exact (Objects.IsTest.tsum (fun l => (le l (one_le_mul_of_one_le_of_one_le (large l) one) (by rw [mul_smul, ← smul_sub]; exact T.Nef.smul_mem (by positivity) nef) test
    (far l a χ test)).of_le (mul_le_mul_of_nonneg_right (price T const _ ▸ (small l).le) test.2)) sum.summable).2

theorem exists_shrink (h : N.Bounded H m) (C : ℕ) : ∃ d : ℕ, ∃ E ≥ 0, ∀ {S B c f K ε}, A.Admits S B c → Y.ConvexOn {p | 0 < B p} (-B) → N.Rapid S f → 0 < K →
    N.Decays f (2 * d) (K ^ 2) → 0 < ε → ∃ g ∈ A.smooth, ∃ n, (∀ x, |f x| ≤ ε ^ 2 → g x = 0) ∧ ∀ R ≥ (1 : ℝ), ∀ Φ ∈ Y.Convex, N.Tames n B Φ g → ∃ t ≥ (0 : ℝ), ∀ᶠ T in Y.rich,
      T.C = C → R • T.H - (H + t • Φ) ∈ T.Nef → ∀ ⦃a χ⦄, T.IsTest (T.LiesOn B) a χ → T.IsTest (T.LiesOn B) (E * R ^ d * (ε * K) * a) (N.test T f B χ) := by
  obtain ⟨d, E, bound⟩ := N.exists_bound h C
  refine ⟨d, |E| + 1, by positivity, fun {S B c f K ε} admits cv rapid hK decays hε => ?_⟩
  have pos := pow_pos hε 2
  set g : L → ℝ := fun x => max (-ε ^ 2) (min (ε ^ 2) (f x))
  have le (x) : |g x| ≤ ε ^ 2 ∧ |g x| ≤ |f x| ∧ |f x - g x| ≤ |f x| := by grind
  have zero (x) (l : |f x| ≤ ε ^ 2) : (f - g) x = 0 := by rw [Pi.sub_apply]; grind
  have smooth : g ∈ A.smooth := fun i => have ⟨w, e⟩ := rapid.smooth i
    ⟨.mk _ ((w.lipschitz.const_min (ε ^ 2)).const_max (-ε ^ 2)), fun p q => by simp [g, e p q]⟩
  have part {g} (s : g ∈ A.smooth) (l : ∀ x, |g x| ≤ |f x|) : N.Rapid S g := ⟨s, fun x ne => rapid.support (abs_pos.1 ((abs_pos.2 ne).trans_le (l x))),
    fun d => (rapid.decays d).imp fun _ h => ⟨h.1, fun j x m => (l x).trans (h.2 j x m)⟩⟩
  have a := part smooth (le · |>.2.1)
  have b := part (sub_mem rapid.smooth smooth) (le · |>.2.2)
  have quick : N.Decays g d (ε * K) := ⟨by positivity, fun j x m => le_of_sq_le_sq (by
    rw [sq]; exact (mul_le_mul (le x).1 ((le x).2.1.trans (decays.2 j x m)) (abs_nonneg _) pos.le).trans_eq (by rw [pow_mul']; field_simp)) (by positivity)⟩
  obtain ⟨M, -, slow⟩ := rapid.decays 1
  refine ⟨_, b.smooth, ⌈M / ε ^ 2⌉₊, zero, fun R one Φ convex tames => ?_⟩
  obtain ⟨t, t0, rest⟩ := N.isTest_tamed h admits cv b.smooth b.support (fun l late => funext fun x => mul_eq_zero.2 <| or_iff_not_imp_left.2 fun ne => zero x <|
    (slow l x fun j lt e => ne (N.part_eq_zero lt e)).trans (by rw [pow_one, div_le_comm₀ (by positivity) pos]; linarith [Nat.ceil_le.1 late])) convex tames C one
    (θ := R ^ d * (ε * K)) (by positivity)
  refine ⟨t, t0, ?_⟩
  filter_upwards [bound admits cv smooth a.support quick, N.linear h admits cv a b 1 1, rest, eventually_nef (Y.Convex.smul_mem t0 convex)] with T bound linear rest more const nef a χ test
  have sum := (bound const R a χ one (by simpa only [← sub_sub, sub_add_cancel] using add_mem nef more) test).2.add (rest const nef test)
  replace linear {M} (on) := linear a χ test M on
  simp only [one_smul, add_sub_cancel, one_mul] at linear
  have := test.nonneg
  refine Objects.IsTest.of_le ⟨fun _ _ _ e x y z => by rw [linear x, linear y, linear z]; exact sum.1 e x y z, sum.2, fun x => by rw [linear x]; exact sum.le x⟩ ?_
  grw [← le_abs_self E]; exact le_of_eq (by ring)

end Atlas.Net

end FormsAsCovers.Tests
