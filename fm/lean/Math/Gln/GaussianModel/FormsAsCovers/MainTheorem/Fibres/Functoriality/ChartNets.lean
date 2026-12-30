import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.Atlas
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.InverseImage
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.Main

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Hecke FormsAsCovers.Tube NumberField Filter Topology Finset
open Grand (Chain HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Infinity.True.Finite (on)
open scoped Matrix.Norms.Operator

section
variable {P Λ ι L : Type} [PseudoMetricSpace Λ] {k m m' : ℕ} {Y : Space P} {A : Atlas Y k Λ ι L} {S : Set L} {B H H' : P → ℝ} {f : L → ℝ} {a K : ℝ} {d : ℕ}

theorem part_le {N : A.Net} (h : N.Decays f d K) (l : ℕ) (x) : |(N.part l * f) x| ≤ K / (l + 1) ^ d := by
  have := h.1
  by_cases z : N.part l x = 0
  · rw [Pi.mul_apply, z, zero_mul, abs_zero]; positivity
  · grw [Pi.mul_apply, abs_mul, N.abs_part, one_mul, h.2 l x fun j h e => z (N.part_eq_zero h e)]

theorem net_congr (N N' : A.Net) (h : N.Bounded H m) (h' : N'.Bounded H' m') (b : A.Admits S B a) (cv : Y.ConvexOn {p | 0 < B p} (-B)) (r : N.Rapid S f) (r' : N'.Rapid S f) :
    ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn B) a χ → ∀ M, T.LiesOn B M → N.test T f B χ M = N'.test T f B χ M := by
  have sub l : (N'.part l * f).support ⊆ S := fun _ z => r.2 (right_ne_zero_of_mul z)
  have sum x : HasSum (fun l => 1 * (N'.part l * f) x) (f x) := by
    by_cases! e : ∃ j, N'.bump j x = 1
    · obtain ⟨j, e⟩ := e
      have := hasSum_sum_of_ne_finset_zero (L := .unconditional ℕ) (s := range (j + 1)) (f := (N'.part · x)) fun l o => N'.part_eq_zero (by simpa using o) e
      rw [← Finset.sum_apply, N'.sum_part, Pi.sub_apply, N'.prod_eq_zero j.lt_succ_self e] at this
      simpa using this.mul_right (f x)
    obtain ⟨K, -, k⟩ := r'.3 1
    simp [abs_nonpos_iff.1 (ge_of_tendsto' (by simpa [div_eq_mul_inv] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul K) fun l => k l x fun j _ => e j)]
  have fast d : ∃ K : ℕ → ℝ, Summable (fun i => |1| * K i) ∧ ∀ i, N.Decays (N'.part i * f) d (K i) := by
    obtain ⟨⟨K, p, k⟩, K', k'⟩ := And.intro (r.3 (2 + d)) (r'.3 (2 + d))
    have p' := k'.1
    refine ⟨fun i => (K + K') / (i + 1) ^ 2, by simpa [div_eq_mul_inv] using ((summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)).mul_left (K + K'),
      fun i => ⟨by positivity, fun l x out => ?_⟩⟩
    rw [div_div]
    obtain le | le := le_total i l
    · grw [Pi.mul_apply, abs_mul, N'.abs_part, one_mul, k l x out, pow_add]; gcongr; linarith
    · grw [part_le k', pow_add]; gcongr; linarith
  filter_upwards [Infinity.True.tendsto_test N h b cv r.1 (fun l => ⟨N'.part_smooth l r.1, sub l⟩) sum fast, N'.isTest h' b cv r', N'.isFar b r.1 r.2,
    eventually_countable_forall.2 fun l => (N.isFar_test b (N'.part_smooth l r.1) (sub l) (N'.part_core l f)).and ((A.patch (N'.chart l)).unique b.div)]
    with T lim ⟨_, s⟩ far k a χ t M o
  exact tendsto_nhds_unique ((lim a χ t M o).congr fun _ => sum_congr rfl fun l _ => (one_mul _).trans ((k l).2 _ _ _ _ ((k l).1 a χ t) (far l a χ t) M o))
    ((s a χ t).1 M o).hasSum.tendsto_sum_nat

end

variable {n N : ℕ} {P Q : Type} [Divisors P] [Divisors Q] {Ω : Set P} {c : P → Chain n} {τ : P → ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N]
  {f : Lattices n N → ℝ} {σ C : ℝ} {e : ℕ}

variable (f e C) in
def Falls : Prop := 0 < C ∧ ∀ z, f z ≠ 0 → ∃ x ∈ frames n, span N x = z ∧ size x.1 ^ e * |f z| ≤ C

variable (f σ) in
structure IsRapid : Prop where
  smooth : IsSmooth f
  near : f.support ⊆ {z | |spot z - σ| ≤ 1 / 4}
  falls (e : ℕ) : ∃ C, Falls f C e

variable (N Ω c τ) in
structure ChartNet where
  chart : ℕ → Chart N Ω c τ
  bump : ℕ → Lattices n N → ℝ
  smooth (l) : IsSmooth (bump l)
  mem (l x) : bump l x ∈ Set.Icc 0 1
  core (l) : (bump l).support ⊆ (chart l).core
  cover : ∃ A > (0 : ℝ), ∃ M : ℕ, ∀ x ∈ frames n, ∃ l : ℕ, l + 1 ≤ (A * size x.1) ^ M ∧ bump l (span N x) = 1
  bounded : ∃ (H : Ω → ℝ) (m : ℕ), ∀ l : ℕ, (chart l).patch.Bounded ((l + 1 : ℝ) ^ m • H)

variable [NeZero n]

variable (n N e) in
theorem exists_falls : ∃ B, ∀ {f : Lattices n N → ℝ} {C}, Cusp.Bound f e C → Falls f (B * C) e := by
  obtain ⟨B, pos, red⟩ := Cusp.exists_size n N
  refine ⟨B ^ e, fun b => ⟨mul_pos (by positivity) b.pos, fun z ne => ?_⟩⟩
  obtain ⟨g, rfl⟩ := b.support ne
  obtain ⟨x, m, eq, l⟩ := red g
  have := size_pos x.1
  exact ⟨x, m, eq, by grw [l, mul_pow, mul_assoc, b.le]⟩

theorem IsShort.isRapid (w : IsShort f σ) : IsRapid f σ := 
  ⟨fun x m => (w.1.frames x m).imp fun _ h g g' a b _ _ => h g g' a b (by linarith) (by linarith), fun _ => w.2, fun e => ⟨_, (exists_falls n N e).choose_spec (w.1.bound e).choose_spec⟩⟩

omit [NeZero n] in
theorem Chart.duration_le (h : Places Ω c τ) (i : Chart N Ω c τ) {p} (q : 0 < i.patch.e p) :
    duration (look (view (c p) 1) (move i.frame.1 (i.patch.label p))) ≤ τ p (spot (i.point p)) := by
  have s := i.isChart.stays q
  have t := h.tropical p (Frame.toGL (move i.frame.1 (i.patch.label p))) (mul_mem i.frame.2 (i.isChart.linear q) : _ ∈ frames n)
  rw [view_toGL, position_toGL] at t
  obtain ⟨j, l⟩ := (t s).le
  exact ((le_add_of_nonneg_right (s.age_nonneg _)).trans (le_add_of_nonneg_right (s.mirror.age_nonneg _))).trans l

omit [NeZero n] in
theorem Chart.lt_graph (h : Places Ω c τ) (i : Chart N Ω c τ) {p} (q : 0 < i.patch.e p) : (c p).zp N < τ p (spot (i.point p)) := by
  linarith [i.duration_le h q, i.isChart.le q, view_zParameter (c := c p) (h := 1) (N := N)]

omit [NeZero n] in
theorem Chart.add_main (i : Chart N Ω c τ) {p} (q : 0 < i.patch.e p) (m : i.point p ∈ i.core) : i.patch.e p + i.patch.main p = τ p (spot (i.point p)) - (c p).zp N := by
  rw [i.isChart.main q, (Chart.of_core q m).1, view_zParameter]; exact sub_add_sub_cancel' ..

theorem admits_atlas {S} (h : IsFibre (Ω := Ω) N c τ S) (σ) : ∃ C, (atlas N Ω c τ).Admits {z | |spot z - σ| ≤ 1 / 4} S C := by
  obtain ⟨C, pos, k⟩ := ((eventually_gt_atTop 0).and (h.under σ)).exists
  refine ⟨C, h.div, h.nonneg, pos, fun i p q m l => le_of_le_of_eq ?_ (congrArg (C * ·) (i.add_main q m).symm)⟩
  have t := i.lt_graph h.toPlaces q
  obtain z | z := le_or_gt (S p) 0
  · exact z.trans (mul_pos pos (sub_pos.2 t)).le
  · rw [h.level p z] at t ⊢; rw [sub_zero]; exact k p _ z l t

def Chart.of (K : Charts Ω c τ N) (h : frames n) : Chart N Ω c τ := ⟨h, K.δ, K.patch h, K.units, { K.isChart _ with near := fun q => ((K.isChart _).near q).trans K.small }⟩

namespace ChartNet
variable (W : ChartNet N Ω c τ)

def net : (atlas N Ω c τ).Net := ⟨W.chart, W.bump, fun l => (W.smooth l).mem, W.mem, W.core, fun i => by
  obtain ⟨A, pos, M, one⟩ := W.cover
  refine ⟨⌈(A * (size i.frame.1.1 * 2)) ^ M⌉₊, fun p q => (one _ (mul_mem i.frame.2 (i.isChart.linear q))).imp fun l k => ⟨Nat.lt_ceil.2 ((lt_add_one _).trans_le (k.1.trans ?_)), k.2⟩⟩
  have := size_pos i.frame.1.1; have := size_pos (i.frame.1 * (Flat.frame (i.patch.label p), 1)).1
  gcongr
  exact size_mul.trans (by gcongr; exact size_le (by linarith [i.isChart.near q]))⟩

theorem decays (d : ℕ) : ∃ (e : ℕ) (B : ℝ), ∀ {f C}, Falls f C e → W.net.Decays f d (B * C) := by
  obtain ⟨A, pos, M, one⟩ := W.cover
  refine ⟨M * d, A ^ (M * d), fun {f C} ⟨p, h⟩ => ⟨by positivity, fun l z out => ?_⟩⟩
  by_cases ne : f z = 0
  · rw [ne, abs_zero]; positivity
  obtain ⟨x, m, rfl, le⟩ := h z ne
  obtain ⟨j, a, b⟩ := one x m
  grw [le_div_iff₀' (by positivity), ← le, ← mul_assoc, ← mul_pow, pow_mul, ← a, not_lt.1 (out j · b)]

theorem rapid (w : IsRapid f σ) : W.net.Rapid {z | |spot z - σ| ≤ 1 / 4} f := ⟨w.1.mem, w.2, fun d => let ⟨e, _, h⟩ := W.decays d; ⟨_, h (w.3 e).choose_spec⟩⟩

def of (K : Charts Ω c τ N) : ChartNet N Ω c τ where
  chart l := .of K (K.net.chart l)
  bump := K.net.bump
  smooth l x _ := by
    obtain ⟨δ, pos, h, eq⟩ := K.net_bump l
    have e g : span N (x * (g, 1)) = ((((mark N x).1 * g, (mark N x).2) : Marked n N) : Lattices n N) := by obtain ⟨_, _⟩ := x; simp [span, mark]
    exact (bump_lipschitz pos h (mark N x)).imp fun C k g g' _ _ a _ => by simpa only [e, eq] using k g g' (by linarith)
  mem := K.net.mem
  core := K.net.core
  cover := ⟨2, two_pos, K.exists_bumps.choose_spec.2⟩
  bounded := K.net_bounded

theorem test_of (K : Charts Ω c τ N) : (of K).net.test = K.net.test := rfl

end ChartNet

variable {Ω' : Set Q} {ρ : Q → P}

def Chart.pull (i : Chart N Ω c τ) (h : MapsTo Ω' Ω ρ) (U : Flat.IsUnits fun p => c (ρ p)) : Chart N Ω' (fun p => c (ρ p)) fun p => τ (ρ p) :=
  have k := i.isChart
  ⟨i.frame, i.δ, h.patch i.patch, U, k.frame, k.near, k.linear, @fun p => k.stays (p := h.map p), @fun p => k.accurate (p := h.map p), k.le, k.a, k.b, k.main, @fun p _ => k.core (p := h.map p)⟩

def ChartNet.pull (W : ChartNet N Ω c τ) (h : MapsTo Ω' Ω ρ) (U : Flat.IsUnits fun p => c (ρ p)) : ChartNet N Ω' (fun p => c (ρ p)) fun p => τ (ρ p) :=
  ⟨fun l => (W.chart l).pull h U, W.bump, W.smooth, W.mem, W.core, W.cover, let ⟨H, m, b⟩ := W.bounded; ⟨H ∘ h.map, m, fun l => h.bounded (b l)⟩⟩

namespace IsSpecial
variable {Z : P → ℝ} {pr : P → Pair n} {d : ℕ} [NeZero d] (h : IsSpecial Z N pr)
include h

theorem test_eq_net_test (eq : Ω = sharp pr) (W : ChartNet N Ω (fun p => (pr p).chain) fun p => graph (pr p).det) (w : IsRapid f σ) : ∀ᶠ I in inner Ω Z d,
    ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ → ∀ M, test pr I.S f Z χ (I.ι M) = W.net.test I.T f (on _ Z) (χ ∘ I.ι) M := by
  subst eq
  obtain ⟨⟨_, _, b⟩, ⟨_, _, b'⟩, _, adm⟩ := And.intro (ChartNet.of h.charts).bounded (And.intro W.bounded (admits_atlas h.fibre σ))
  filter_upwards [h.inner_test (f := f) (fun i => w.1.mem (.of h.charts i)) w.2, eventually_inner_of_rich (net_congr (ChartNet.of h.charts).net W.net b b' adm h.fibre.convexOn (ChartNet.rapid _ w) (W.rapid w))]
    with I e k a χ t M using (e t M).trans (k a _ (I.isTest_iff.2 t) M (I.liesOn M))

theorem inner_charts (K : Infinity.True.FiniteCharts N pr) (w : IsShort f σ) : ∀ᶠ I in inner (sharp pr) Z d,
    ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ → ∀ M, test pr I.S f Z χ (I.ι M) = K.net.test I.T f (on _ Z) (χ ∘ I.ι) M := h.test_eq_net_test rfl (.of K) w.isRapid

end IsSpecial
end FormsAsCovers.Summit.Fibres
