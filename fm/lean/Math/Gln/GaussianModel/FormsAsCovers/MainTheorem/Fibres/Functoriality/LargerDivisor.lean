import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ExactFunctor

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves NumberField Filter
open Grand (HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on)

variable {P Λ : Type} {Ω : Set P} {L Z D : P → ℝ} {k d : ℕ} [NeZero d]

open Polynomial in
theorem todd_sub_mem {T : Sheaves P} {C} (le : T.C ≤ C) (div : D ∈ T.Div) : T.todd D - aeval (1 - T.shift (-D)) (exists_logPoly (2 * C)).choose ∈ T.triv := by
  have k n (l : 2 * T.C ≤ n) := (exists_logPoly n).choose_spec (ℝ[X] ⧸ Ideal.span {(X : ℝ[X]) ^ (2 * T.C)}) (Ideal.Quotient.mkₐ ℝ _ X)
    (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton.2 (pow_dvd_pow X l)))
  have eq := neg_injective ((k _ le_rfl).symm.trans (k (2 * C) (by omega)))
  simp only [aeval_algHom_apply, ← map_mul, aeval_X_left_apply] at eq
  replace eq := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 eq)
  rw [← mul_sub, ← mul_pow_sub_one (by have := T.one_le; omega), mul_dvd_mul_iff_left X_ne_zero] at eq
  replace eq := _root_.map_dvd (aeval (1 - T.shift (-D))) eq
  rw [map_pow, aeval_X, map_sub] at eq
  exact Ideal.mem_of_dvd _ eq (pow_pred_mem_triv (neg_mem div))

namespace Inner
variable (I : Inner Ω L d)

theorem commutes (Z) : Commutes Z Subtype.val id I.T I.S I.ι (I.V ⊓ I.T.Div.comap (on Ω)) :=
  ⟨fun m => ⟨m.2, I.inside.div m.1⟩, fun e _ _ => I.inside.ext.2 e, fun m _ => I.inside.twist m.1 _, fun m p _ => (I.inside.liesOn m.1 p).1⟩

theorem res (mem : D ∈ I.V) (div : on Ω D ∈ I.T.Div) (pos : 0 ≤ D) {t} (add : I.S.Additive (fun M => I.S.LiesOn L M ∧ I.S.LiesOn D M) t) (M) :
    I.S.res D t (I.ι M) = I.T.res (on Ω D) (t ∘ I.ι) M := by
  have one (χ : I.S.Ob → ℝ) : I.S.act (1 - I.S.shift (-D)) χ ∘ I.ι = I.T.act (1 - I.T.shift (-on Ω D)) (χ ∘ I.ι) := by
    ext M; simp [act_shift (neg_mem div), act_shift (I.inside.div (neg_mem mem)), ← I.inside.twist (neg_mem mem)]
  have all (q : Polynomial ℝ) : ∀ χ, I.S.act (q.aeval (1 - I.S.shift (-D))) χ ∘ I.ι = I.T.act (q.aeval (1 - I.T.shift (-on Ω D))) (χ ∘ I.ι) := by
    induction q using Polynomial.induction_on with intro χ
    | C c => simp only [Polynomial.aeval_C, AlgHom.commutes]; rfl
    | add _ _ a b => simp only [map_add, LinearMap.add_apply, ← a, ← b]; rfl
    | monomial n c a =>
      rw [pow_succ, ← mul_assoc]; simp only [map_mul _ _ Polynomial.X, map_mul I.S.act, map_mul I.T.act, Module.End.mul_apply, a, Polynomial.aeval_X, one]
  refine .trans ?_ (congrFun (all (exists_logPoly (2 * I.T.C)).choose t) (I.T.cone (on Ω D) M))
  simpa only [map_sub I.S.act, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, Function.comp_apply, res_apply, I.inside.cone mem pos] using (I.inside.thick.and (thick_liesOn D)).act_triv
    (todd_sub_mem I.inside.le (I.inside.div mem)) add ⟨I.inside.thick.cone ⟨I.inside.div mem, pos⟩ (I.inside.mem M), liesOn_cone ⟨I.inside.div mem, pos⟩ _⟩

end Inner

variable [Divisors P] [PseudoMetricSpace Λ]

theorem inner_isFar (π : Patch (space Ω) k Λ) (w) (div : Z ∈ (whole P).Div) (pos : 0 ≤ Z) : ∀ᶠ I in inner Ω L d, ∀ ⦃χ t⦄, I.S.Additive (I.S.LiesOn Z) χ →
    IsFar π I.S w Z χ t → π.IsFar I.T w (on Ω Z) (χ ∘ I.ι) (t ∘ I.ι) := by
  have lim := tendsto_spaces (l := inner Ω L d) (V := fun I => I.V ⊓ I.T.Div.comap (on Ω)) fun _ m => (inner_mem m).and (eventually_inner_of_rich (eventually_div (on_div m)))
  filter_upwards [lim.eventually ((spaces_mem div).and (eventually_all.2 fun x : _ × _ => (spaces_mem (up_div (π.piece x.1 x.2))).and
    (spaces_supported (rename_mem (g := up) (form_mem π w x.1 x.2) fun _ _ => up_div _)))),
    eventually_countable_forall.2 fun m : ℕ => inner_mem (sup_div (sub_mem div (Submodule.smul_mem _ (m : ℝ) (outer_div π))) (zero_mem _))] with I ⟨z, mem⟩ main χ t add far
  refine ⟨(I.commutes Z).additive z pos far.1, fun {i j M} x y => ?_, far.main.elim fun m h => ⟨m * (k * k), fun M x => h _ ?_⟩⟩
  · rw [← on_up (π.piece_div i j), I.inside.liesOn (mem (i, j)).1.1 (up_nonneg (π.piece_nonneg i j))] at y
    have := (I.commutes Z).op z pos (mem (i, j)).2 add M x
    rw [MvPolynomial.rename_rename, MvPolynomial.rename_rename, rename_congr (g := (· ∘ Subtype.val) ∘ up) (g' := id) (form_mem π w i j) fun _ => on_up, MvPolynomial.rename_id] at this
    exact (far.cycle ((I.inside.liesOn z.1 pos).1 x) y).trans this
  rw [← liesOn_sup_zero, ← I.inside.liesOn (main m) le_sup_right]
  refine x.mono fun p _ => le_max_of_le_left (sub_le_sub_left (?_ : m * outer π p ≤ _ * π.e p) _)
  have le (x : Fin k × Fin k) : up (π.piece x.1 x.2) p ≤ π.e p := (congrFun (on_up (π.piece_div x.1 x.2)) p).trans_le (π.piece_le _ _ p)
  grw [outer, Finset.sum_apply, Finset.sum_le_sum fun x _ => le x]
  simp [mul_assoc]

variable {n N : ℕ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] {pr : P → Pair n} {f : Lattices n N → ℝ} {σ : ℝ}

theorem isNode_leg [Graph.IsGauss (Fld n)] (h : Infinity.True.IsFamily pr) (𝔭) : IsNode (sharp pr) (leg pr 𝔭) where
  out := by
    obtain ⟨G, rfl⟩ := Period.exists_good (n := n) (N := 1) (𝔭 := 𝔭) (by simpa using 𝔭.isPrime.one_notMem)
    have m := Set.mem_of_eq_of_mem (funext fun p => (Graph.val_anomalyExponent (pr p).det G.b).symm) (h.dets.unit _)
    exact ⟨_, m, _, m, funext fun p => (Period.Local.zeros_fieldAnomaly G (pr p).det_fixed).1.trans (min_self _).symm⟩
  mem p q := (Graph.z_eq_of_fieldAnomaly (pr p).first).symm.trans (Graph.GraphBandOrders.sharp_of_pos (pos_of_mul_pos_left q Graph.GraphBandOrders.step_pos.le))

variable [NeZero N] [NeZero n]

theorem IsSpecial.inner_leg (h : IsSpecial Z N pr) (eq : Ω = sharp pr) (W : ChartNet N Ω (fun p => (pr p).chain) fun p => graph (pr p).det) (w : IsRapid f σ) :
    ∀ᶠ I in inner Ω L d, ∀ ⦃a χ⦄, I.S.IsTest (I.S.LiesOn Z) a χ → ∀ M, I.T.LiesOn (on Ω Z) M → test pr I.S f Z χ (I.ι M) = W.net.test I.T f (on _ Z) (χ ∘ I.ι) M := by
  subst eq
  obtain ⟨⟨_, _, b⟩, ⟨_, _, b'⟩, _, adm⟩ := And.intro (ChartNet.of h.charts).bounded (And.intro W.bounded (admits_atlas h.fibre σ))
  have far := h.1.of_inner (d := d) (p := fun T => ∀ l ⦃a χ⦄, T.IsTest (T.LiesOn Z) a χ →
    IsFar (h.charts.patch (h.charts.net.chart l)) T (h.charts.atlas.weight (h.charts.net.chart l) (h.charts.net.part l * f)) Z χ (term h.charts T f Z χ l))
    ((h.inner_term h.charts (f := f) (fun i => w.1.mem (.of h.charts i)) w.2).mono fun _ k l _ _ t => (k l t).1)
  filter_upwards [inner_whole far, inner_mem h.1.div, eventually_inner_of_rich (net_congr (ChartNet.of h.charts).net W.net b b' adm h.fibre.convexOn (ChartNet.rapid _ w) (W.rapid w)),
    eventually_inner_of_rich ((ChartNet.of h.charts).net.isFar adm w.1.mem w.2), eventually_countable_forall.2 fun l => (eventually_inner_of_rich ((h.charts.patch (h.charts.net.chart l)).unique adm.div)).and
      (inner_isFar (h.charts.patch (h.charts.net.chart l)) (h.charts.atlas.weight (h.charts.net.chart l) (h.charts.net.part l * f)) h.1.div h.1.nonneg)] with I far z k far' eq a χ t M o
  have t' := I.inside.isTest t fun _ => (I.inside.liesOn z h.1.nonneg).1
  rw [h.test_eq, ← k a _ t' M o]
  exact tsum_congr fun l => (eq l).1 _ _ _ _ ((eq l).2 t.1 (far l t)) (far' l a _ t') M o

end FormsAsCovers.Summit.Fibres
