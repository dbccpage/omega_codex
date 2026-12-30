import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ChartNets
import Gln.GaussianModel.FormsAsCovers.Period.FibreIndependence

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves NumberField Filter Finset
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on)
open FormsAsCovers.Summit.Exact (Pulls)
open MvPolynomial (supported rename)

variable {P P' Q : Type} {Z u : Q → ℝ} {ρ : P → Q} {ρ' : P' → Q} {T : Sheaves P} {T' : Sheaves P'} {G : T.Ob → T'.Ob} {V : Submodule ℝ (Q → ℝ)} {ζ : Tests.Poly Q}
  {d d' : ℕ} [NeZero d] [NeZero d']

variable (Z ρ ρ' T T' G V) in
structure Commutes : Prop where
  div {u : Q → ℝ} : u ∈ V → u ∘ ρ ∈ T.Div ∧ u ∘ ρ' ∈ T'.Div
  ext {A B C : T.Ob} : T.Ext A B C → T.LiesOn (Z ∘ ρ) A → T.LiesOn (Z ∘ ρ) C → T'.Ext (G A) (G B) (G C)
  twist {u : Q → ℝ} {M : T.Ob} : u ∈ V → T.LiesOn (Z ∘ ρ) M → G (T.twist (u ∘ ρ) M) = T'.twist (u ∘ ρ') (G M)
  liesOn {D : Q → ℝ} {M : T.Ob} : D ∈ V → 0 ≤ D → T.LiesOn (Z ∘ ρ) M → T.LiesOn (D ∘ ρ) M → T'.LiesOn (D ∘ ρ') (G M)

namespace Commutes
variable (h : Commutes Z ρ ρ' T T' G V) (mem : Z ∈ V) (pos : 0 ≤ Z) {χ : T'.Ob → ℝ}
include h mem pos

theorem additive (a : T'.Additive (T'.LiesOn (Z ∘ ρ')) χ) : T.Additive (T.LiesOn (Z ∘ ρ)) (χ ∘ G) :=
  fun _ _ _ e x y z => a (h.ext e x z) (h.liesOn mem pos x x) (h.liesOn mem pos y y) (h.liesOn mem pos z z)

theorem op (m : ζ ∈ supported ℝ V) (a : T'.Additive (T'.LiesOn (Z ∘ ρ')) χ) :
    ∀ M, T.LiesOn (Z ∘ ρ) M → T'.op (ζ.rename (· ∘ ρ')) χ (G M) = T.op (ζ.rename (· ∘ ρ)) (χ ∘ G) M := by
  have q := thick_liesOn (T := T) (Z ∘ ρ)
  induction m using Algebra.adjoin_induction generalizing χ with intro M o
  | algebraMap c => simp
  | add _ _ _ _ x y => simp only [map_add, LinearMap.add_apply, Pi.add_apply, x a M o, y a M o]
  | mul _ _ _ _ x y => rw [map_mul, op_mul, x ((thick_liesOn _).additive_op a _) M o, map_mul (rename _), op_mul]; exact q.op_congr (y a) _ o
  | mem _ m =>
    obtain ⟨u, m, rfl⟩ := m
    have one (χ : T'.Ob → ℝ) M (o : T.LiesOn (Z ∘ ρ) M) : T'.act (1 - T'.shift (-u ∘ ρ')) χ (G M) = T.act (1 - T.shift (-u ∘ ρ)) (χ ∘ G) M := by
      simp [act_shift (neg_mem (h.div m).1), act_shift (neg_mem (h.div m).2), show G (T.twist (-u ∘ ρ) M) = T'.twist (-u ∘ ρ') (G M) from h.twist (neg_mem m) o]
    rw [MvPolynomial.rename_X, MvPolynomial.rename_X, Period.op_X_eq q (h.additive mem pos a) o (le_max_left _ (2 * T'.C)),
      Period.op_X_eq (thick_liesOn _) a (h.liesOn mem pos o o) (le_max_right (2 * T.C) _)]
    clear a
    induction (Polynomial.X * (exists_logPoly (max (2 * T.C) (2 * T'.C))).choose) using Polynomial.induction_on generalizing χ with
    | C c => simp only [Polynomial.aeval_C, AlgHom.commutes]; rfl
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, Pi.add_apply, a, b]
    | monomial n c a =>
      rw [pow_succ, ← mul_assoc]; simp only [map_mul _ _ Polynomial.X, map_mul T'.act, map_mul T.act, Module.End.mul_apply, a, Polynomial.aeval_X]
      exact q.act_congr (one χ) _ o

end Commutes

variable [Divisors Q]

variable (Z) in
structure Formula where
  ι : Type
  [finite : Fintype ι]
  F : ℕ → ι → Q → ℝ
  ζ : ℕ → ι → Tests.Poly Q
  eff : Z ∈ (whole Q).Div ∧ 0 ≤ Z
  div (l x) : F l x ∈ (whole Q).Div ∧ 0 ≤ F l x
  mem (l x) : ζ l x ∈ supported ℝ (whole Q).Div
  cover (l) : ∃ c ≥ 0, ∀ p, 0 < Z p → ∃ x, Z p ≤ c * F l x p

variable (ρ T) in
def Formula.Gives (Φ : Formula Z) (χ t : T.Ob → ℝ) : Prop := ∃ s : ℕ → T.Ob → ℝ, (∀ l, T.Additive (T.LiesOn (Z ∘ ρ)) (s l)) ∧ ∀ M, T.LiesOn (Z ∘ ρ) M →
  HasSum (s · M) (t M) ∧ ∀ l x, T.LiesOn (Φ.F l x ∘ ρ) M → s l M = T.op ((Φ.ζ l x).rename (· ∘ ρ)) χ M

instance : CountableInterFilter (spaces Q) := by unfold spaces; infer_instance

theorem spaces_mem (m : u ∈ (whole Q).Div) : ∀ᶠ V in spaces Q, u ∈ V := CountableGenerateSets.basic (Set.mem_image_of_mem (fun u => {V : Submodule ℝ (Q → ℝ) | u ∈ V}) m)

theorem spaces_supported (m : ζ ∈ supported ℝ (whole Q).Div) : ∀ᶠ V : Submodule ℝ _ in spaces Q, ζ ∈ supported ℝ V :=
  ((eventually_all_finset _).2 fun _ k => spaces_mem (MvPolynomial.mem_supported.1 m k)).mono fun _ => MvPolynomial.mem_supported.2

theorem tendsto_spaces {ι : Type*} {l : Filter ι} [CountableInterFilter l] {V : ι → Submodule ℝ (Q → ℝ)} (h : ∀ u ∈ (whole Q).Div, ∀ᶠ i in l, u ∈ V i) : Tendsto V l (spaces Q) :=
  le_countableGenerate_iff_of_countableInterFilter.2 (Set.image_subset_iff.2 h)

theorem Formula.comp (Φ : Formula Z) : ∀ᶠ V in spaces Q, ∀ {P P' : Type} {ρ : P → Q} {ρ' : P' → Q} {T T' G χ t}, Commutes Z ρ ρ' T T' G V →
    T'.Additive (T'.LiesOn (Z ∘ ρ')) χ → Φ.Gives ρ' T' χ t → Φ.Gives ρ T (χ ∘ G) (t ∘ G) := by
  have := Φ.finite
  filter_upwards [spaces_mem Φ.eff.1, eventually_countable_forall.2 fun l => eventually_all.2 fun x => (spaces_mem (Φ.div l x).1).and (spaces_supported (Φ.mem l x))]
    with V z m _ _ ρ ρ' T T' G χ t h add ⟨s, a, k⟩
  refine ⟨(s · ∘ G), fun l => h.additive z Φ.eff.2 (a l), fun M o => (k _ (h.liesOn z Φ.eff.2 o o)).imp_right fun e l x y => ?_⟩
  exact (e l x (h.liesOn (m l x).1 (Φ.div l x).2 o y)).trans (h.op z Φ.eff.2 (m l x).2 add M o)

variable [Divisors P] [Divisors P']

theorem div_comp (h : Pulls ρ) (d : u ∈ (whole Q).Div) : u ∘ ρ ∈ (whole P).Div := let ⟨_, a, b⟩ := mem_span_cone.1 d; mem_span_cone.2 ⟨_, h a, h b⟩

theorem Formula.unique (Φ : Formula Z) (h : Pulls ρ) : ∀ᶠ T in (whole P).rich, ∀ ⦃χ χ' t t'⦄, Φ.Gives ρ T χ t → Φ.Gives ρ T χ' t' →
    (∀ M, T.LiesOn (Z ∘ ρ) M → χ M = χ' M) → ∀ M, T.LiesOn (Z ∘ ρ) M → t M = t' M := by
  have := Φ.finite
  choose c pos le using Φ.cover
  filter_upwards [eventually_countable_forall.2 fun l => eventually_cover _ (div_comp h Φ.eff.1) (fun x => div_comp h (Φ.div l x).1) _ (fun p => le l (ρ p)) (pos l)]
    with T cover χ χ' t t' ⟨s, a, k⟩ ⟨s', a', k'⟩ e M o
  refine (k M o).1.unique ((k' M o).1.congr_fun fun l => sub_eq_zero.1 (cover l _ ((a l).sub (a' l)) (fun x N m => sub_eq_zero.2 ?_) M o))
  have o := m.mono fun _ _ => inf_le_left
  have y := m.mono fun _ _ => inf_le_right
  rw [(k N o).2 l x y, (k' N o).2 l x y, (thick_liesOn _).op_congr e _ o]

theorem rename_mem {σ τ : Type} {s : Set σ} {t : Set τ} {ζ : MvPolynomial σ ℝ} {g} (m : ζ ∈ supported ℝ s) (h : s.MapsTo g t) : ζ.rename g ∈ supported ℝ t :=
  MvPolynomial.mem_supported.2 fun _ k => let ⟨_, a, e⟩ := MvPolynomial.mem_vars_rename _ _ k; e ▸ h (MvPolynomial.mem_supported.1 m a)

theorem rename_congr {σ τ : Type} {s : Set σ} {ζ : MvPolynomial σ ℝ} {g g' : σ → τ} (m : ζ ∈ supported ℝ s) (h : s.EqOn g g') : ζ.rename g = ζ.rename g' :=
  AlgHom.adjoin_le_equalizer (rename g) (rename g') (Set.forall_mem_image.2 fun _ k => by simp [h k]) m

theorem inner_whole_op {Ω : Set Q} (m : ζ ∈ supported ℝ (whole Q).Div) : ∀ᶠ I in inner Ω Z d, ∀ ⦃χ⦄, I.S.Additive (I.S.LiesOn Z) χ →
    ∀ M, I.S.op ζ χ (I.ι M) = I.T.op (ζ.rename (on Ω)) (χ ∘ I.ι) M :=
  have d {u} (k : u ∈ ζ.vars) := MvPolynomial.mem_supported.1 m k
  ((eventually_all_finset _).2 fun _ k => (inner_mem (d k)).and (eventually_inner_of_rich (eventually_div (on_div (d k))))).mono fun I k _ a =>
    congrFun (I.inside.op (MvPolynomial.mem_supported.2 k) a)

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N] [NeZero n] {pr : Q → Pair n} {f : Lattices n N → ℝ} {σ : ℝ}

theorem IsSpecial.exists_formula (h : IsSpecial Z N pr) (w : IsRapid f σ) : ∃ Φ : Formula Z, ∀ {P : Type} [Divisors P] {ρ : P → Q} {d} [NeZero d], Pulls ρ →
    IsSpecial (Z ∘ ρ) N (fun p => pr (ρ p)) → ∀ᶠ T in theories P d, ∀ ⦃a χ⦄, T.IsTest (T.LiesOn (Z ∘ ρ)) a χ → Φ.Gives ρ T χ (test (fun p => pr (ρ p)) T f (Z ∘ ρ) χ) := by
  have W := ChartNet.of h.charts
  obtain ⟨c, adm⟩ := admits_atlas h.fibre σ
  have pc := adm.pos
  let π l := (W.chart l).patch
  let v l := (atlas N (sharp pr) _ _).weight (W.chart l) (W.net.part l * f)
  let Φ : Formula Z := {
    ι := Option (Fin (frank n) × Fin (frank n))
    F l x := x.elim ((Z - c • outer (π l)) ⊔ 0) fun x => up ((π l).piece x.1 x.2)
    ζ l x := x.elim 0 fun x => ((π l).form (v l) x.1 x.2).rename up
    eff := ⟨h.1.div, h.1.nonneg⟩
    div l := Option.rec ⟨sup_div (sub_mem h.1.div (Submodule.smul_mem _ _ (outer_div _))) (zero_mem _), le_sup_right⟩ fun _ => ⟨up_div _, up_nonneg ((π l).piece_nonneg _ _)⟩
    mem l := Option.rec (zero_mem _) fun _ => rename_mem (form_mem _ _ _ _) fun _ _ => up_div _
    cover l := ⟨2 * c * (frank n * frank n) + 2, by positivity, fun p q => by
      have : NeZero (frank n) := ⟨by have := (π l).two_le; omega⟩
      obtain ⟨x, big⟩ := Finite.exists_max fun x : Fin (frank n) × Fin (frank n) => up ((π l).piece x.1 x.2) p
      have le : outer (π l) p ≤ frank n * frank n * up ((π l).piece x.1 x.2) p := by simpa [outer] using sum_le_sum (s := univ) fun x _ => big x
      have pos : 0 ≤ up ((π l).piece x.1 x.2) p := up_nonneg ((π l).piece_nonneg _ _) p
      obtain k | k := le_total (Z p) (2 * c * outer (π l) p)
      · exact ⟨some x, by grw [k, le]; dsimp; linarith⟩
      · exact ⟨none, by dsimp; grw [← le_max_left]; nlinarith [show (0 : ℝ) ≤ c * (frank n * frank n) by positivity]⟩⟩ }
  refine ⟨Φ, fun {P _ ρ d _} pulls h' => h'.1.of_inner ?_⟩
  have maps : MapsTo (sharp fun p => pr (ρ p)) (sharp pr) ρ := ⟨pulls, fun p => p.2⟩
  let W' := W.pull maps h'.fibre.units
  obtain ⟨⟨_, _, b⟩, _, adm'⟩ := And.intro W'.bounded (admits_atlas h'.fibre σ)
  have r := W'.rapid w
  have eq l {p} (q : 0 < (π l).e p) := Atlas.weight_eq (i := W.chart l) (W.net.part_smooth l w.1.mem) q
  filter_upwards [h'.test_eq_net_test rfl W' w, eventually_inner_of_rich (W'.net.isFar adm' r.1 r.2), eventually_inner_of_rich (W'.net.isTest b adm' h'.fibre.convexOn r),
    eventually_countable_forall.2 fun l => (eventually_inner_of_rich ((maps.patch (π l)).vanishes (w := v l) adm'.div (on_div (div_comp pulls (Φ.div l none).1)) pc.le fun p q e z => by
      replace z : (W.net.part l * f) _ ≠ 0 := eq l (p := maps.map p) e ▸ z
      have x : Z (ρ p) ≤ c * ((π l).e (maps.map p) + (π l).main (maps.map p)) := adm.le _ _ e (W.net.part_core l f z) (w.2 (right_ne_zero_of_mul z))
      have y : _ ≤ outer (π l) (ρ p) := le_outer (π l) (maps.map p)
      exact (max_eq_left ((lt_max_iff.1 q).resolve_right (lt_irrefl 0)).le).trans_le (show Z (ρ p) - c * outer (π l) (ρ p) ≤ c * (π l).main (maps.map p) by nlinarith))).and
      (eventually_all.2 fun x : Option _ => (inner_mem (div_comp pulls (Φ.div l x).1)).and (inner_whole_op (rename_mem (Φ.mem l x) fun _ => div_comp pulls)))]
    with I same far ⟨_, sum⟩ k a χ t
  have t' := I.isTest_iff.2 t
  replace far l : (maps.patch (π l)).IsFar I.T (v l) _ _ _ := (far l a _ t').congr fun p q => (Atlas.weight_eq (W'.net.part_smooth l r.1) q).trans (eq l (p := maps.map p) q).symm
  refine ⟨fun l => I.extend (W'.net.term I.T f (on _ (Z ∘ ρ)) (χ ∘ I.ι) l), fun l => I.additive_iff.1 (by simpa using (far l).1), I.forall_iff.2 fun M => ?_⟩
  simp only [I.extend_apply, same t]
  refine ⟨((sum a _ t').1 M (I.liesOn M)).hasSum, fun l x o => ?_⟩
  rw [← I.inside.liesOn ((k l).2 x).1 fun _ => (Φ.div l x).2 _] at o
  obtain _ | x := x
  · simpa [Φ] using (k l).1 a _ _ (t'.mono fun M _ => I.liesOn M) (far l) M (I.liesOn M) o
  rw [((k l).2 _).2 t.1, (far l).cycle (i := x.1) (j := x.2) (I.liesOn M) (o.mono fun p _ => (congrFun (on_up ((π l).piece_div _ _)) (maps.map p)).le), maps.form]
  simp only [Φ, Option.elim, MvPolynomial.rename_rename]
  exact congrArg (I.T.op · _ M) (rename_congr (form_mem (π l) (v l) x.1 x.2) fun u m => funext fun p => (congrFun (on_up m) (maps.map p)).symm)

theorem IsSpecial.functor (h : IsSpecial Z N pr) (w : IsRapid f σ) (a : Pulls ρ) (a' : Pulls ρ') (b : IsSpecial (Z ∘ ρ) N fun p => pr (ρ p))
    (b' : IsSpecial (Z ∘ ρ') N fun p => pr (ρ' p)) : ∀ᶠ x in spaces Q ×ˢ theories P d ×ˢ theories P' d', ∀ ⦃G c c' χ χ'⦄, Commutes Z ρ ρ' x.2.1 x.2.2 G x.1 →
      x.2.1.IsTest (x.2.1.LiesOn (Z ∘ ρ)) c χ → x.2.2.IsTest (x.2.2.LiesOn (Z ∘ ρ')) c' χ' → (∀ M, x.2.1.LiesOn (Z ∘ ρ) M → χ' (G M) = χ M) →
        ∀ M, x.2.1.LiesOn (Z ∘ ρ) M → test (fun p => pr (ρ' p)) x.2.2 f (Z ∘ ρ') χ' (G M) = test (fun p => pr (ρ p)) x.2.1 f (Z ∘ ρ) χ M := by
  obtain ⟨Φ, k⟩ := h.exists_formula w
  filter_upwards [Φ.comp.prod_mk (((k a b).and (eventually_theories_of_rich (Φ.unique a))).prod_mk (k a' b'))] with x ⟨comp, ⟨k, unique⟩, k'⟩ G _ _ χ χ' g t t'
    using unique (comp g t'.1 (k' t')) (k t)

end FormsAsCovers.Summit.Fibres
