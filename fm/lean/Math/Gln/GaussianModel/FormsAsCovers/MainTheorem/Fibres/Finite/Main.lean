import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Finite.PatchTest
import Gln.GaussianModel.FormsAsCovers.SheafTests.CrossingNumbers.FarTestsCommute
import Gln.GaussianModel.FormsAsCovers.Period.Main
import Gln.GaussianModel.FormsAsCovers.Period.Divisors.LiesOver

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Space FormsAsCovers.Tests.Hecke Filter NumberField
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph step IsGauss)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True (FiniteCharts IsFamily)
open FormsAsCovers.Infinity.True.Finite (on)
open GaussianFoundations.Ideles (Place)

variable {P : Type} [Divisors P] {Z D : P → ℝ} {d : ℕ} [NeZero d]

variable (P) in
abbrev Operator := ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ

variable (d Z) in
structure IsLocal (Φ : Operator P) : Prop where
  bound : ∀ᶠ T in theories P d, ∃ E, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z) (E * a) (Φ T χ)
  linear : ∀ᶠ T in theories P d, ∀ ⦃a a' χ χ'⦄, T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z) a' χ' →
    ∀ (r s : ℝ) M, T.LiesOn Z M → Φ T (r • χ + s • χ') M = r * Φ T χ M + s * Φ T χ' M
  act : ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ → ∀ x M, T.LiesOn Z M → Φ T (T.act x χ) M = T.act x (Φ T χ) M
  congr {D : P → ℝ} : D ∈ (whole P).Div → ∀ᶠ T in theories P d, ∀ ⦃a a' χ χ'⦄, T.IsTest (T.LiesOn Z) a χ → T.IsTest (T.LiesOn Z) a' χ' →
    (∀ M, T.LiesOn Z M → T.LiesOn D M → χ M = χ' M) → ∀ M, T.LiesOn Z M → T.LiesOn D M → Φ T χ M = Φ T χ' M

theorem isLocal_id : IsLocal Z d fun _ => id :=
  ⟨.of_forall fun _ => ⟨1, by simp⟩, .of_forall (by simp), .of_forall (by simp), fun _ => .of_forall fun _ _ _ _ _ _ _ => id⟩

theorem IsLocal.comp {Φ Ψ} (h : IsLocal Z d Φ) (k : IsLocal Z d Ψ) (z : Z ∈ (whole P).Div) : IsLocal Z d fun T χ => Φ T (Ψ T χ) where
  bound := by filter_upwards [h.bound, k.bound] with T ⟨E, a⟩ ⟨E', b⟩ using ⟨E * E', fun c _ t => mul_assoc E E' c ▸ a (b t)⟩
  linear := by
    filter_upwards [k.bound, h.linear, k.linear, h.congr z] with T ⟨_, b⟩ l l' c _ _ χ χ' t t' r s M m
    exact (c (b ((t.smul r).add (t'.smul s))) (((b t).smul r).add ((b t').smul s)) (fun M m _ => l' t t' r s M m) M m m).trans (l (b t) (b t') r s M m)
  act := by
    filter_upwards [k.bound, h.act, k.act, h.congr z] with T ⟨_, b⟩ l l' c _ χ t x M m
    exact (c (b ((thick_liesOn Z).exists_act t x).choose_spec) ((thick_liesOn Z).exists_act (b t) x).choose_spec (fun M m _ => l' t x M m) M m m).trans (l (b t) x M m)
  congr div := by filter_upwards [k.bound, h.congr div, k.congr div] with T ⟨_, b⟩ c c' _ _ _ _ t t' e using c (b t) (b t') (c' t t' e)

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero n] [NeZero N] {pr : P → Pair n} {f g : Lattices n N → ℝ} {σ : ℝ}

variable (N pr Z) in
structure IsSpecial : Prop where
  node : IsNode (sharp pr) Z
  fibre : IsFibre N (fun p => (pr p).chain) (fun p => graph (pr p).det) (on (sharp pr) Z)

section
variable [IsGauss (Fld n)] (h : IsFamily pr)
include h

omit [NeZero N] in
theorem places (rank : 2 ≤ frank n) : Places (sharp pr) (fun p => (pr p).chain) fun p => graph (pr p).det :=
  ⟨⟨h.chains.2, h.chains.3⟩, rank, fun p => (pr p).fixed, fun p => p.2, fun p => h.tropical p⟩

omit [NeZero N] [NeZero n] in
theorem isNode_special (𝔭) : IsNode (sharp pr) (special pr 𝔭) where
  out := by
    obtain ⟨G, rfl⟩ := Period.exists_good (n := n) (N := 1) (𝔭 := 𝔭) (by simpa using 𝔭.isPrime.one_notMem)
    exact ⟨_, Set.mem_of_eq_of_mem (funext fun p => (Graph.val_anomalyExponent (pr p).det G.b).symm) (h.dets.unit _),
      _, Set.mem_of_eq_of_mem (funext fun p => (Graph.val_fmirror_anomalyExponent (pr p).det G.b).symm) (h.dets.unit _),
      funext fun p => congr(min $((Period.Local.zeros_fieldAnomaly G (pr p).det_fixed).1) $((Period.Local.zeros_fieldAnomaly G (pr p).det_fixed.isFixed_fieldMirror).1))⟩
  mem p q := (Graph.z_eq_of_fieldAnomaly (pr p).first).symm.trans (Graph.GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left (lt_min_iff.1 q).1 Graph.GraphBandOrders.step_pos.le))

omit [NeZero N] in
theorem on_legs (rank : 2 ≤ frank n) (G : Good n N) : on (sharp pr) (leg pr G.v) = G.Z _ (fun p => (pr p).chain) ∧
    on (sharp pr) (leg' pr G.v) = G.Z' _ (fun p => (pr p).chain) ∧ on (sharp pr) (special pr G.v) = G.S _ fun p => (pr p).chain :=
  have e := G.orders (places h rank)
  ⟨funext fun p => (e p).1, funext fun p => (e p).2, funext fun p => congr(min $((e p).1) $((e p).2))⟩

theorem isSpecial (rank : 2 ≤ frank n) {𝔭 : Place (Fld n)} (good : ↑N ∉ 𝔭.asIdeal) : IsSpecial (special pr 𝔭) N pr := by
  obtain ⟨G, rfl⟩ := Period.exists_good good
  exact ⟨isNode_special h _, (on_legs h rank G).2.2 ▸ G.fibre (places h rank)⟩

end

theorem isShort_weightAt {φ} (t : Cusp.IsTame N φ) (a s) : IsShort (Period.weightAt (n := n) N φ a s) (-Period.snap s) := ⟨Period.isWeight_weightAt t a s, Period.weightAt_near⟩

theorem IsShort.rapid (w : IsShort f σ) (K : FiniteCharts N pr) : K.net.Rapid {z | |spot z - σ| ≤ 1 / 4} f := w.1.rapid K fun _ => w.2

namespace IsSpecial
variable (h : IsSpecial Z N pr)

def charts : FiniteCharts N pr := Nonempty.some ⟨h.fibre.charts⟩

theorem test_eq (T f χ M) : test pr T f Z χ M = ∑' l, term h.charts T f Z χ l M := dite_eq_left (Nonempty.intro h.charts)

include h

theorem admits (K : FiniteCharts N pr) (s : f ∈ K.atlas.smooth) (near : f.support ⊆ {z | |spot z - σ| ≤ 1 / 4}) (l) :
    ∃ c, (K.patch (K.net.chart l)).Admits (K.atlas.weight (K.net.chart l) (K.net.part l * f)) (on _ Z) c :=
  (h.fibre.admits K σ).imp fun _ b => b.patch (K.net.part_smooth l s) (K.net.part_core l f) fun _ z => near (right_ne_zero_of_mul z)

theorem inner_term (K : FiniteCharts N pr) (s : f ∈ K.atlas.smooth) (near : f.support ⊆ {z | |spot z - σ| ≤ 1 / 4}) :
    ∀ᶠ I in inner (sharp pr) Z d, ∀ l ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ →
      IsFar (K.patch (K.net.chart l)) I.S (K.atlas.weight (K.net.chart l) (K.net.part l * f)) Z χ (term K I.S f Z χ l) ∧
        term K I.S f Z χ l ∘ I.ι = K.net.term I.T f (on _ Z) (χ ∘ I.ι) l :=
  eventually_countable_forall.2 fun l => (inner_far h.1.div (h.admits K s near l).choose_spec).mono fun _ k _ _ t =>
    have := Classical.epsilon_spec (k t).1; ⟨this, (k t).2 this⟩

theorem inner_test (s : f ∈ h.charts.atlas.smooth) (near : f.support ⊆ {z | |spot z - σ| ≤ 1 / 4}) : ∀ᶠ I in inner (sharp pr) Z d,
    ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ → ∀ M, test pr I.S f Z χ (I.ι M) = h.charts.net.test I.T f (on _ Z) (χ ∘ I.ι) M :=
  (h.inner_term _ s near).mono fun _ k _ _ t M => (h.test_eq ..).trans (tsum_congr fun l => congrFun (k l t).2 M)

theorem terms (K : FiniteCharts N pr) (w : IsShort f σ) : ∀ᶠ T in theories P d, ∃ E : ℕ → ℝ, Summable E ∧ ∀ l ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ →
    IsFar (K.patch (K.net.chart l)) T (K.atlas.weight (K.net.chart l) (K.net.part l * f)) Z χ (term K T f Z χ l) ∧
      T.IsTest (T.LiesOn Z) (E l * a) (term K T f Z χ l) := h.1.of_inner <| by
  obtain ⟨⟨_, _, b⟩, _, adm⟩ := And.intro K.net_bounded (h.fibre.admits K σ)
  filter_upwards [h.inner_term K (w.rapid K).1 (w.rapid K).2, eventually_inner_of_rich (K.net.exists_terms b adm h.fibre.convexOn (w.rapid K))] with I e ⟨E, s, k⟩
  exact ⟨E, s, fun l a χ t => ⟨(e l t).1, I.isTest_iff.1 ((e l t).2 ▸ k l a _ (I.isTest_iff.2 t))⟩⟩

theorem isLocal (w : IsShort f σ) : IsLocal Z d fun T => test pr T f Z := by
  have k := h.terms (d := d) h.charts w
  have c {D} (div : D ∈ (whole P).Div) := eventually_theories_of_rich (d := d) (eventually_countable_forall.2 fun l => far_congr (h.charts.patch (h.charts.net.chart l)) h.1.div div)
  rw [show (fun T => test pr T f Z) = fun T χ M => _ from funext₃ fun T => h.test_eq T f]
  refine ⟨k.mono fun T ⟨E, s, k⟩ => ⟨∑' l, E l, fun a χ t => ?_⟩, ?_, ?_, fun div => ?_⟩
  · exact tsum_mul_right (a := a) (f := E) ▸ (Objects.IsTest.tsum (fun l => (k l t).2) (s.mul_right a)).2
  · filter_upwards [k, c h.1.div] with T ⟨E, s, k⟩ c a a' χ χ' t t' x y M m
    have sum {a χ} (t : T.IsTest _ a χ) := ((Objects.IsTest.tsum (fun l => (k l t).2) (s.mul_right a)).1 M m).hasSum
    exact (tsum_congr fun l => c l (k l ((t.smul x).add (t'.smul y))).1 ((k l t).1.linear (k l t').1 x y) (by simp) M m m).trans
      (((sum t).mul_left x).add ((sum t').mul_left y)).tsum_eq
  · filter_upwards [k, c h.1.div] with T ⟨E, s, k⟩ c a χ t x M m
    exact (tsum_congr fun l => c l (k l ((thick_liesOn Z).exists_act t x).choose_spec).1 ((k l t).1.act x) (by simp) M m m).trans
      ((thick_liesOn Z).hasSum_act (fun M m => ((Objects.IsTest.tsum (fun l => (k l t).2) (s.mul_right a)).1 M m).hasSum) x m).tsum_eq
  · filter_upwards [k, c div] with T ⟨_, _, k⟩ c _ _ _ _ t t' e M x y using tsum_congr fun l => c l (k l t).1 (k l t').1 e M x y

theorem comm (w : IsShort f σ) {Φ} (loc : IsLocal Z d Φ) : ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ →
    ∀ M, T.LiesOn Z M → test pr T f Z (Φ T χ) M = Φ T (test pr T f Z χ) M := by
  let π l := h.charts.patch (h.charts.net.chart l)
  filter_upwards [h.terms h.charts w, loc.bound, loc.linear, loc.act, eventually_theories_of_rich (eventually_countable_forall.2 fun l => far_congr (π l) h.1.div h.1.div),
    eventually_countable_forall.2 fun x : ℕ × _ × _ => loc.congr (up_div ((π x.1).piece x.2.1 x.2.2)),
    eventually_countable_forall.2 fun x : ℕ × ℕ => loc.congr (sub_mem h.1.div (Submodule.smul_mem _ (x.2 : ℝ) (outer_div (π x.1))))]
    with T ⟨E, s, k⟩ ⟨B, b⟩ linear act unique piece main a χ t M m
  rw [h.test_eq, funext (h.test_eq T f χ)]
  refine Eq.trans (tsum_congr fun l => ?_) (hasSum_map_tsum_of_bounded_linear (Φ := (Φ T · M)) (E := B * T.mass M) (fun a χ t => ((b t).le m).trans_eq (by ring))
    (fun a a' χ χ' t t' => by simpa using linear t t' 1 1 M m) (fun l => (k l t).2) (s.mul_right a)).tsum_eq
  obtain ⟨far, t'⟩ := k l t
  refine unique l (k l (b t)).1 ⟨(b t').1, fun {i j M} x y => ?_, far.main.imp fun j z M y => ?_⟩ (fun _ _ _ => rfl) M m m
  · exact (piece (l, i, j) t' ((thick_liesOn Z).exists_op t _).choose_spec (fun _ => far.cycle) M x y).trans (act t _ M x)
  have x : T.LiesOn Z M := y.mono fun p _ => sub_le_self _ (mul_nonneg j.cast_nonneg (outer_nonneg _ p))
  exact (main (l, j) t' ((t.smul 0).add (t.smul 0)) (fun M _ y => by simp [z M y]) M x y).trans ((linear t t 0 0 M x).trans (by simp))

theorem linear (w : IsShort f σ) (v : IsShort g σ) (r s : ℝ) : ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ →
    ∀ M, T.LiesOn Z M → test pr T (r • f + s • g) Z χ M = r * test pr T f Z χ M + s * test pr T g Z χ M := h.1.of_inner <| by
  obtain ⟨⟨_, _, b⟩, _, adm⟩ := And.intro h.charts.net_bounded (h.fibre.admits h.charts σ)
  have x := w.rapid h.charts; have y := v.rapid h.charts
  filter_upwards [h.inner_test x.1 x.2, h.inner_test y.1 y.2, eventually_inner_of_rich (h.charts.net.linear b adm h.fibre.convexOn x y r s),
    h.inner_test (σ := σ) (add_mem (Subalgebra.smul_mem _ x.1 r) (Subalgebra.smul_mem _ y.1 s)) (Function.support_subset_iff'.2 fun p n => by
      simp [Function.support_subset_iff'.1 x.2 p n, Function.support_subset_iff'.1 y.2 p n])] with I e e' l k a χ t
  exact I.forall_iff.2 fun M => by rw [e t, e' t, k t, l a _ (I.isTest_iff.2 t) M (I.liesOn M)]

theorem congr_weight {σ'} (w : IsShort f σ) (v : IsShort g σ') (div : D ∈ (whole P).Div)
    (eq : ∀ p z, 0 < Z p → 0 < D p → 0 < graph (pr p).det (spot z) → f z = g z) : ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ →
      ∀ M, T.LiesOn Z M → T.LiesOn D M → test pr T f Z χ M = test pr T g Z χ M := h.1.of_inner <| by
  obtain ⟨⟨_, _, b⟩, ⟨c, adm⟩, c', adm'⟩ := And.intro h.charts.net_bounded (And.intro (h.fibre.admits h.charts σ) (h.fibre.admits h.charts σ'))
  have both : h.charts.atlas.Admits ({z | |spot z - σ| ≤ 1 / 4} ∪ {z | |spot z - σ'| ≤ 1 / 4}) (on _ Z) (c + c') := by
    refine ⟨adm.1, adm.2, add_pos adm.3 adm'.3, fun i p x y z => ?_⟩
    have : 0 ≤ on _ Z p := adm.2 p
    obtain z | z := z
    · have l := adm.le i p x y z; nlinarith [nonneg_of_mul_nonneg_right (this.trans l) adm.3, adm'.3]
    · have l := adm'.le i p x y z; nlinarith [nonneg_of_mul_nonneg_right (this.trans l) adm'.3, adm.3]
  have x := w.1.rapid h.charts (Z := {z | |spot z - σ| ≤ 1 / 4} ∪ {z | |spot z - σ'| ≤ 1 / 4}) fun _ z => .inl (w.2 z)
  have y := v.1.rapid h.charts (Z := {z | |spot z - σ| ≤ 1 / 4} ∪ {z | |spot z - σ'| ≤ 1 / 4}) fun _ z => .inr (v.2 z)
  have meet := inf_div h.1.div div
  filter_upwards [h.inner_test x.1 (w.rapid h.charts).2, h.inner_test y.1 (v.rapid h.charts).2, eventually_inner_of_rich (h.charts.net.linear b both h.fibre.convexOn x y 1 (-1)),
    inner_mem (sup_div meet (zero_mem _)), inner_whole (eventually_theories_of_rich (eventually_inf h.1.div div)),
    eventually_inner_of_rich (h.charts.net.vanishes both (add_mem (Subalgebra.smul_mem _ x.1 (1 : ℝ)) (Subalgebra.smul_mem _ y.1 (-1 : ℝ)))
      (Function.support_subset_iff'.2 fun p n => by simp [Function.support_subset_iff'.1 x.2 p n, Function.support_subset_iff'.1 y.2 p n]) (on_div meet) le_rfl
      fun i p q e _ z => (z (by
        simp [eq p (h.charts.atlas.point i p) (lt_min_iff.1 q).1 (lt_min_iff.1 q).2 (((pr p).chain.fibreWeight_nonneg N).trans_lt (h.fibre.lt_graph h.charts e))])).elim)]
    with I e e' l m inf zero a χ t
  refine I.forall_iff.2 fun M k => ?_
  replace k := inf _ (I.inside.mem M) k
  rw [← liesOn_sup_zero, ← I.inside.liesOn m le_sup_right] at k
  linarith [e t M, e' t M, l a _ (I.isTest_iff.2 t) M (I.liesOn M), zero a _ (I.isTest_iff.2 t) M (I.liesOn M) (liesOn_sup_zero (T := I.T) ▸ k)]

end IsSpecial
end FormsAsCovers.Summit.Fibres
