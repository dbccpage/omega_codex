import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DiscsWithHoles.CauchyFormula
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DiscsWithHoles.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.AnalyticGerms.TaylorExpansion
open Filter Topology
open Metric (sphere)
noncomputable section
namespace ArtinSoluble.L.BerkovichSpaces.Hole
variable {p : ℕ} [hp : Fact p.Prime]

section
variable {I J : Type} {B θ r R : ℝ} {z c : ℂ_[p]} {N : Set (I → ℂ_[p])} {M : Set (Option I → ℂ_[p])} {F : (Option I → ℂ_[p]) → ℂ_[p]}

variable (p) in
theorem exists_norm (r0 : 0 ≤ r) (h : r < R) : ∃ c : ℂ_[p], r < ‖c‖ ∧ ‖c‖ < R := by
  obtain ⟨t, ht⟩ := NormedField.exists_one_lt_norm ℂ_[p]
  have R0 := r0.trans_lt h
  obtain ⟨n, n0, hn⟩ := ((eventually_gt_atTop 0).and ((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) ((div_lt_one R0).2 h)).eventually
    (gt_mem_nhds (inv_pos.2 (one_pos.trans ht))))).exists
  obtain ⟨c, -, a, b, -⟩ := rescale_to_shell ht (pow_pos R0 n) (one_ne_zero' ℂ_[p])
  obtain ⟨c, rfl⟩ := IsAlgClosed.exists_pow_nat_eq c n0
  rw [smul_eq_mul, mul_one, norm_pow] at a b
  rw [div_pow, div_lt_iff₀' (by positivity)] at hn
  exact ⟨c, lt_of_pow_lt_pow_left₀ n (norm_nonneg _) (hn.trans_le b), lt_of_pow_lt_pow_left₀ n R0.le a⟩

def prim (A : ℕ → ℂ_[p]) (z : ℂ_[p]) : ℂ_[p] := ∑' n, ((n + 1 : ℕ) : ℂ_[p])⁻¹ * z ^ (n + 1) * A n

theorem prim_le (h : ‖c‖ ≤ B) (le : ‖z‖ ≤ θ) (n : ℕ) : ‖((n + 1 : ℕ) : ℂ_[p])⁻¹ * z ^ (n + 1) * c‖ ≤ (n + 1 : ℕ) ^ 1 * θ ^ (n + 1) * B := by
  refine norm_mul_le_of_le (norm_mul_le_of_le ?_ (by rw [norm_pow]; gcongr)) h
  rw [norm_inv, ← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap', Padic.norm_eq_zpow_neg_valuation (NeZero.ne _), Padic.valuation_natCast,
    zpow_neg, inv_inv, zpow_natCast, pow_one]
  exact_mod_cast Nat.le_of_dvd n.succ_pos (pow_padicValNat_dvd (p := p))

theorem summable_prim (t0 : 0 ≤ θ) (t1 : θ < 1) (B : ℝ) : Summable fun n : ℕ => (n + 1 : ℕ) ^ 1 * θ ^ (n + 1) * B :=
  ((summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ 1 * θ ^ n) 1).2 (summable_pow_mul_geometric_of_norm_lt_one 1 ((Real.norm_of_nonneg t0).trans_lt t1))).mul_right B

theorem hasDerivAt_prim {A : ℕ → ℂ_[p]} (h : ∀ n, ‖A n‖ ≤ B) (lt : ‖z‖ < 1) : HasDerivAt (prim A) (ser A z) z := by
  obtain ⟨θ, t, t1⟩ := exists_between lt
  have t0 := (norm_nonneg _).trans t.le
  have su {z : ℂ_[p]} (le : ‖z‖ ≤ θ) := ((summable_prim t0 t1 B).of_norm_bounded fun n => prim_le (h n) le n).hasSum
  have ev : ∀ᶠ w in 𝓝[≠] z, ‖w‖ ≤ θ := nhdsWithin_le_nhds (tendsto_norm.eventually (ge_mem_nhds t))
  have d (n : ℕ) : HasDerivAt (fun z => ((n + 1 : ℕ) : ℂ_[p])⁻¹ * z ^ (n + 1) * A n) (z ^ n * A n) z :=
    (((hasDerivAt_pow _ z).const_mul _).mul_const _).congr_deriv (by simp [-Nat.cast_add])
  refine hasDerivAt_iff_tendsto_slope.2 ((tendsto_tsum_of_dominated_convergence ((summable_prim t0 t1 B).div_const θ)
    (fun n => (d n).tendsto_slope) ?_).congr' (ev.mono fun w le => (((su le).sub (su t.le)).const_smul (w - z)⁻¹).tsum_eq))
  filter_upwards [ev, self_mem_nhdsWithin] with w le (ne : w ≠ z) n
  have := (norm_nonneg _).trans_lt t
  refine ((congrArg _ ?_).trans_le (norm_mul_le_of_le (prim_le (h n) norm_one.le n) (IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (s := .range (n + 1)) (f := fun i => w ^ i * z ^ (n + 1 - 1 - i)) (pow_nonneg t0 n) fun i hi => ?_))).trans_eq (by field_simp; ring)
  · rw [geom₂_sum ne, slope_def_field]; ring
  · grw [norm_mul, norm_pow, norm_pow, le, t, Nat.add_sub_cancel, pow_mul_pow_sub θ (Finset.mem_range_succ_iff.1 hi)]

theorem prim_mem {l : Filter (I → ℂ_[p])} {A : ℕ → (I → ℂ_[p]) → ℂ_[p]} {q} (hN : N ∈ l) (hA : ∀ n, A n ∈ AnalyticGerms₂.alg N) (b : ∀ u ∈ N, ∀ n, ‖A n u‖ ≤ B)
    (hq : q ∈ AnalyticGerms₂.germs l) (t : Tendsto (‖q ·‖) l (𝓝 r)) (lt : r < 1) : (fun u => prim (A · u) (q u)) ∈ AnalyticGerms₂.germs l := by
  obtain ⟨θ, t0, t1⟩ := exists_between (max_lt one_pos lt)
  rw [max_lt_iff] at t0
  exact (Eventually.and hq ((eventually_smallSets_subset.2 hN).and (t.eventually (ge_mem_nhds t0.2)).smallSets)).mono fun N' ⟨a, le, k⟩ =>
    AnalyticGerms₂.series (fun n => mul_mem (mul_mem (AnalyticGerms₂.const ((n + 1 : ℕ) : ℂ_[p])⁻¹) (pow_mem a (n + 1))) (AnalyticGerms₂.mono (hA n) le))
      (summable_prim t0.1.le t1 B).tendsto_atTop_zero (fun n u m => prim_le (b u (le m) n) (k u m) n)
      fun u m => ((summable_prim t0.1.le t1 B).of_norm_bounded fun n => prim_le (b u (le m) n) (k u m) n).hasSum

theorem comp_poly {M : Set (J → ℂ_[p])} {F} (h : F ∈ AnalyticGerms₂.alg M) (Φ : (I → ℂ_[p]) → J → ℂ_[p])
    (e : ∀ j, ∃ P : MvPolynomial I ℂ_[p], ∀ u, P.eval u = Φ u j) (maps : ∀ u ∈ N, Φ u ∈ M) : (fun u => F (Φ u)) ∈ AnalyticGerms₂.alg N := by
  choose f e using e
  have (P : MvPolynomial J ℂ_[p]) (u) : (MvPolynomial.bind₁ f P).eval u = P.eval (Φ u) := by induction P using MvPolynomial.induction_on <;> simp [*]
  refine ⟨h.1.imp fun _ b u m => b _ (maps u m), fun ε e0 => ?_⟩
  obtain ⟨g, ⟨P, Q, a⟩, b⟩ := h.2 ε e0
  exact ⟨g ∘ Φ, ⟨P.bind₁ f, Q.bind₁ f, fun u m => by rw [this, this]; exact a _ (maps u m)⟩, fun u m => b _ (maps u m)⟩

def pr (u : I → ℂ_[p]) (z : ℂ_[p]) (o : Option I) : ℂ_[p] := o.elim z u
@[simp] theorem pr_comp_some_none (w : Option I → ℂ_[p]) : pr (w ∘ some) (w none) = w := by ext (_ | _) <;> rfl

theorem isAnalyticElement_comp_pr (h : F ∈ AnalyticGerms₂.alg M) {D : Set ℂ_[p]} (bd : ∀ z ∈ D, ‖z - c‖ ≤ R) (cl : IsClosed D) {u} (le : ∀ z ∈ D, pr u z ∈ M) : IsAnalyticElement₂ D (F ∘ pr u) := by
  have (P : MvPolynomial (Option I) ℂ_[p]) : ∃ Q : Polynomial ℂ_[p], ∀ z, Q.eval z = P.eval (pr u z) :=
    ⟨_, fun z => (MvPolynomial.optionEquivLeft_elim_eval _ _ u z P).symm⟩
  choose T e using this
  refine .lim 1 fun ε e0 => ?_
  obtain ⟨g, ⟨P, Q, a⟩, b⟩ := h.2 ε e0
  exact ⟨_, .frac (Metric.isBounded_closedBall.subset fun z m => mem_closedBall_iff_norm.2 (bd z m)) cl (T P) (T Q)
    fun z m => e Q z ▸ AnalyticGerms₂.ne_zero (a _ (le z m)).1, fun z m => by simpa [e, (a _ (le z m)).2] using b _ (le z m)⟩

structure Circ (F : (Option I → ℂ_[p]) → ℂ_[p]) (M : Set (Option I → ℂ_[p])) (N : Set (I → ℂ_[p])) (a : I) (c : ℂ_[p]) : Prop where
  ne : c ≠ 0
  mem : ∀ u ∈ N, ∀ z, ‖z - u a‖ = ‖c‖ → pr u z ∈ M
  el : ∀ u ∈ N, IsAnalyticElement₂ (sphere (u a) ‖c‖) (F ∘ pr u)
  bd : ∃ B, ∀ u ∈ N, ∀ m, ‖shnirelmanCoeff (u a) c (F ∘ pr u) m‖ ≤ B
  an : ∀ m, (fun u => shnirelmanCoeff (u a) c (F ∘ pr u) m) ∈ AnalyticGerms₂.alg N

theorem circ_of (h : F ∈ AnalyticGerms₂.alg M) {M'} (sub : M ⊆ M') {a : I} (c0 : c ≠ 0) (l1 : r < ‖c‖) (l2 : ‖c‖ < R)
    (le : ∀ u ∈ N, ∀ z, ‖z - u a‖ ≤ R → r ≤ ‖z - u a‖ → pr u z ∈ M) : Circ F M' N a c := by
  obtain ⟨B, bd⟩ := h.1
  have mem (u : I → ℂ_[p]) (m z) (e : ‖z - u a‖ = ‖c‖) := le u m z (e ▸ l2.le) (e ▸ l1.le)
  have el (u m) := isAnalyticElement_comp_pr h (fun z e => (mem_sphere_iff_norm.1 e).le) Metric.isClosed_sphere fun z e => mem u m z (mem_sphere_iff_norm.1 e)
  refine ⟨c0, fun u m z e => sub (mem u m z e), el, ⟨B, fun u m => (el u m).norm_shnirelmanCoeff_le c0 fun z e => bd _ (mem u m z (by simpa using e))⟩,
    fun n => AnalyticGerms₂.limit fun ε e0 => ?_⟩
  obtain ⟨b, b1, b2⟩ := exists_norm p (le_max_left 0 r) (max_lt (by simpa) l1)
  obtain ⟨C, C1, C2⟩ := exists_norm p (norm_nonneg _) l2
  rw [max_lt_iff] at b1
  have t : max ‖b / c‖ ‖c / C‖ < 1 := by simp [div_lt_one (b1.1.trans b2), div_lt_one ((norm_nonneg _).trans_lt C1), b2, C1]
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) t).mul_const B).eventually (ge_mem_nhds (a := ε) (by simpa))).exists
  replace le (u : I → ℂ_[p]) (m z) (h1 : ‖z - u a‖ ≤ ‖C‖) (h2) := le u m z (h1.trans C2.le) (b1.2.le.trans h2)
  refine ⟨fun u => avg (u a) c (k + n.natAbs) (mon (u a) c n * F ∘ pr u), ?_, fun u m => (IsAnalyticElement₂.uniform
    (isAnalyticElement_comp_pr h (fun _ h => h.1) (by rw [Set.setOf_and]; refine .inter ?_ ?_ <;> exact isClosed_le (by fun_prop) (by fun_prop)) fun z h => le u m z h.1 h.2)
    (fun z a b => bd _ (le u m z a b)) (norm_pos_iff.1 b1.1) b2 C1 (le_max_left ..) (le_max_right ..) t n k).trans hk⟩
  simp only [avg_apply, Pi.mul_apply, mon, add_sub_cancel_left]
  refine (AnalyticGerms₂.alg N).mul_mem (AnalyticGerms₂.const _) ?_
  rw [← Finset.sum_fn]
  refine sum_mem fun i _ => (AnalyticGerms₂.alg N).mul_mem (AnalyticGerms₂.const _) (comp_poly h _ ?_ fun u m => mem u m _ (root_mem _ i))
  rintro (_ | j); exacts [⟨.X a + .C (c * root p (k + n.natAbs) ^ i), by simp [pr]⟩, ⟨.X j, by simp [pr]⟩]

abbrev HasPartialDerivX (G : (Option I → ℂ_[p]) → ℂ_[p]) (v : ℂ_[p]) (w : Option I → ℂ_[p]) : Prop := HasDerivAt (G ∘ pr (w ∘ some)) v (w none)
end

open Polynomial (X)
open scoped Polynomial
variable {H : Type} [NormedField H] [NormedAlgebra ℂ_[p] H] [IsUltrametricDist H] {y : Pt p H[X]} {a b : H} {A : Set H}
  {F G : (Option H → ℂ_[p]) → ℂ_[p]} {M : Set (Option H → ℂ_[p])}

def Over (y : Pt p H[X]) : Prop := ∀ a, y (.C a) = ‖a‖
def vr (o : Option H) : H[X] := o.elim X Polynomial.C
abbrev ln (y : Pt p H[X]) : Filter (Option H → ℂ_[p]) := AnalyticGerms₂.nearTo fun P => y (MvPolynomial.aeval vr P)
abbrev ds (y : Pt p H[X]) (a : H) : ℝ := y (X - Polynomial.C a)
def rad (y : Pt p H[X]) : ℝ := ⨅ a, ds y a

theorem rad_le (a : H) : rad y ≤ ds y a := ciInf_le ⟨0, Set.forall_mem_range.2 fun _ => y.nonneg _⟩ a
theorem Over.norm_le (h : Over y) (a b : H) : ‖a - b‖ ≤ max (ds y a) (ds y b) := by
  rw [← h, ds, map_sub_rev y]; exact (congrArg y (by rw [map_sub]; ring)).trans_le (y.add_le _ _)
theorem Over.dist_le_max (h : Over y) (a b : H) : ds y a ≤ max (ds y b) ‖b - a‖ := by rw [← h]; exact (congrArg y (by rw [map_sub]; ring)).trans_le (y.add_le _ _)

theorem near_base : (base p H).near = AnalyticGerms₂.nearTo fun P => ‖(MvPolynomial.aeval id P : H)‖ := rfl
theorem tendsto_base (a b : H) : Tendsto (fun u => ‖u a - u b‖) (base p H).near (𝓝 ‖a - b‖) := by
  simpa using AnalyticGerms₂.tendsto_nearTo.1 (tendsto_id'.2 (near_base (p := p)).le) (.X a - .X b)
theorem tendsto_norm_sub_dist (y : Pt p H[X]) (a : H) : Tendsto (fun w => ‖w none - w a‖) (ln y) (𝓝 (ds y a)) := by
  simpa [vr] using AnalyticGerms₂.tendsto_nearTo.1 (tendsto_id (x := ln y)) (.X none - .X (some a))

theorem Over.tendsto (h : Over y) : Tendsto (· ∘ some) (ln y) (base p H).near := (AnalyticGerms₂.tendsto_nearTo.2 fun P => by
  have := AnalyticGerms₂.tendsto_nearTo.1 (tendsto_id (x := ln y)) (P.rename some)
  simp only [MvPolynomial.eval_rename, MvPolynomial.aeval_rename] at this
  rwa [← h, show Polynomial.C (MvPolynomial.aeval id P) = _ from MvPolynomial.comp_aeval_apply id (Polynomial.CAlgHom (R := ℂ_[p])) P]).trans near_base.ge

structure IsReps (y : Pt p H[X]) (A : Set H) : Prop where
  ds : ∀ a ∈ A, ds y a = rad y ∧ 0 < rad y
  sep : A.Pairwise fun a b => rad y ≤ ‖a - b‖
  all : ∀ b, Hole.ds y b = rad y → 0 < rad y → ∃ a ∈ A, ‖b - a‖ < rad y

theorem exists_reps (y : Pt p H[X]) (a : H) : ∃ A, IsReps y A ∧ (ds y a = rad y → 0 < rad y → a ∈ A) := by
  obtain ⟨A, le, m⟩ := zorn_subset_nonempty {A : Set H | (∀ a ∈ A, ds y a = rad y ∧ 0 < rad y) ∧ A.Pairwise fun a b => rad y ≤ ‖a - b‖}
    (fun c le ch _ => ⟨⋃₀ c, ⟨fun a ⟨A, h, m⟩ => (le h).1 a m, ch.pairwise_sUnion.2 fun _ h => (le h).2⟩, fun _ => Set.subset_sUnion_of_mem⟩)
    {b | b = a ∧ ds y b = rad y ∧ 0 < rad y} ⟨fun _ h => h.2, fun _ h _ k ne => absurd (h.1.trans k.1.symm) ne⟩
  refine ⟨A, ⟨m.1.1, m.1.2, fun b e pos => ?_⟩, fun e pos => le ⟨rfl, e, pos⟩⟩
  by_contra! k
  simpa [pos.not_ge] using k b (m.mem_of_prop_insert ⟨Set.forall_mem_insert.2 ⟨⟨e, pos⟩, m.1.1⟩,
    m.1.2.insert fun a h _ => ⟨k a h, norm_sub_rev b a ▸ k a h⟩⟩)

variable [IsAlgClosed H]

theorem Over.le_ln_of_tendsto (h : Over y) {l : Filter (Option H → ℂ_[p])} (h1 : Tendsto (· ∘ some) l (base p H).near)
    (h2 : ∀ a : H, Tendsto (fun w => ‖w none - w a‖) l (𝓝 (ds y a))) : l ≤ ln y := by
  rw [near_base, AnalyticGerms₂.tendsto_nearTo] at h1
  let φ : MvPolynomial H ℂ_[p] →+* H := (MvPolynomial.aeval id).toRingHom
  let T : Submonoid (MvPolynomial H ℂ_[p])[X] :=
    { carrier := {Q | Tendsto (fun w => ‖Q.eval₂ (MvPolynomial.eval (w ∘ some)) (w none)‖) l (𝓝 (y (Q.map φ)))}
      one_mem' := by simpa using tendsto_const_nhds
      mul_mem' := fun a b => by simpa using Tendsto.mul a b }
  have add {f g : (Option H → ℂ_[p]) → ℂ_[p]} {r} (a : Tendsto (‖f ·‖) l (𝓝 r)) (b : Tendsto (‖g ·‖) l (𝓝 0)) : Tendsto (fun w => ‖f w + g w‖) l (𝓝 r) :=
    a.congr_dist (squeeze_zero (fun _ => dist_nonneg) (fun w => (dist_norm_norm_le _ _).trans (by simp)) b)
  have hX : Tendsto (‖· none‖) l (𝓝 (ds y 0)) := by simpa only [sub_add_cancel] using add (h2 0) (g := (· (some 0))) (by simpa using h1 (.X 0))
  suffices k : ∀ Q, Q ∈ T by
    refine tendsto_id'.1 (AnalyticGerms₂.tendsto_nearTo.2 fun P => ?_)
    have : (MvPolynomial.optionEquivLeft _ _ P).map φ = MvPolynomial.aeval vr P := by
      induction P using MvPolynomial.induction_on with
      | C a => simp [φ]
      | add _ _ a b => simp [a, b]
      | mul_X P i a => rw [map_mul, map_mul, Polynomial.map_mul, a]; cases i <;> simp [φ, vr]
    rw [← this]
    exact Tendsto.congr (fun w => by rw [← Polynomial.eval_map, ← MvPolynomial.optionEquivLeft_elim_eval]; exact congrArg (fun w => ‖P.eval w‖) (pr_comp_some_none w)) (k _)
  intro Q
  obtain ⟨Q', t, (e : Q'.map φ = _)⟩ : Q.map φ ∈ T.map (Polynomial.mapRingHom φ) := by
    rw [(IsAlgClosed.splits (Q.map φ)).eq_prod_roots]
    exact mul_mem ⟨.C (.X (Q.map φ).leadingCoeff), by simpa [T, φ, h _] using h1 (.X (Q.map φ).leadingCoeff), by simp [φ]⟩
      (multiset_prod_mem _ (Multiset.forall_mem_map_iff.2 fun a _ => ⟨X - .C (.X a), by simpa [T, φ] using h2 a, by simp [φ]⟩))
  refine Tendsto.congr (fun w => by simp) (e ▸ add t (g := fun w => (Q - Q').eval₂ (MvPolynomial.eval (w ∘ some)) (w none)) ?_)
  simp only [← tendsto_zero_iff_norm_tendsto_zero, Polynomial.eval₂_eq_sum_range]
  refine (tendsto_finsetSum _ (a := 0) fun i _ => tendsto_zero_iff_norm_tendsto_zero.2 ?_).trans_eq (by simp)
  have : MvPolynomial.aeval id ((Q - Q').coeff i) = (0 : H) := (Polynomial.coeff_map φ i).symm.trans (by rw [Polynomial.map_sub, e]; simp)
  simpa only [this, norm_mul, norm_pow, norm_zero, zero_mul] using (h1 ((Q - Q').coeff i)).mul (hX.pow i)

theorem tri (a b c : ℂ_[p]) : ‖a - c‖ ≤ max ‖a - b‖ ‖b - c‖ := by simpa using IsUltrametricDist.norm_add_le_max (a - b) (b - c)

theorem Over.basis (h : Over y) (hA : IsReps y A) (hM : M ∈ ln y) : ∀ᶠ s : Finset A in atTop, ∀ᶠ R in 𝓝 (rad y), ∀ᶠ r in 𝓝 (rad y), ∀ b, ds y b < R →
    ∀ᶠ u in (base p H).near, ∀ z ∈ discWithHoles₂ (u b) R s (fun j => u j) r, pr u z ∈ M := by
  obtain ⟨l, hl⟩ : ∃ l : Filter (Option H → ℂ_[p]), ∀ M, M ∈ l ↔ ∀ᶠ s : Finset A in atTop, ∀ᶠ R in 𝓝 (rad y), ∀ᶠ r in 𝓝 (rad y), ∀ b, ds y b < R →
      ∀ᶠ u in (base p H).near, ∀ z ∈ discWithHoles₂ (u b) R s (fun j => u j) r, pr u z ∈ M :=
    ⟨atTop.bind fun s : Finset A => (𝓝 (rad y)).bind fun R => (𝓝 (rad y)).bind fun r => (𝓟 {b | ds y b < R}).bind fun b =>
      (base p H).near.bind fun u => (𝓟 (discWithHoles₂ (u b) R s (fun j => u j) r)).map (pr u), fun _ => Iff.rfl⟩
  refine (hl M).1 (h.le_ln_of_tendsto (fun N m => (hl _).2 ?_) (fun a => tendsto_order.2 ⟨fun t lt => ?_, fun t lt => (hl _).2 ?_⟩) hM)
  · exact .of_forall fun _ => .of_forall fun _ => .of_forall fun _ _ _ => eventually_of_mem m fun _ m _ _ => m
  · obtain t0 | t0 := lt_or_ge t 0
    · exact .of_forall fun _ => t0.trans_le (norm_nonneg _)
    refine (hl _).2 ?_
    obtain e | l := (rad_le (y := y) a).eq_or_lt
    · rw [← e] at lt
      obtain ⟨j, hj, l⟩ := hA.all a e.symm (t0.trans_lt lt)
      refine (eventually_ge_atTop {⟨j, hj⟩}).mono fun s le => .of_forall fun R => ?_
      filter_upwards [lt_mem_nhds lt, lt_mem_nhds l] with r r1 r2 b _
      filter_upwards [(tendsto_base a j).eventually (gt_mem_nhds r2)] with u hu z m
      exact r1.trans_le ((le_max_iff.1 ((m.2 ⟨j, hj⟩ (le (by simp))).trans (tri z (u a) _))).resolve_right hu.not_ge)
    refine .of_forall fun s => (gt_mem_nhds l).mono fun R hR => .of_forall fun r b hb => ?_
    filter_upwards [(tendsto_base b a).eventually (lt_mem_nhds ((max_lt lt hR).trans_le
      ((le_max_iff.1 (h.dist_le_max a b)).resolve_left (hb.trans hR).not_ge)))] with u hu z m
    exact (max_lt_iff.1 hu).1.trans_le (norm_eq_of (c := z - u a) (m.1.trans_lt (max_lt_iff.1 hu).2)).ge
  · refine .of_forall fun s => (gt_mem_nhds ((rad_le a).trans_lt lt)).mono fun R hR => .of_forall fun r b hb => ?_
    filter_upwards [(tendsto_base b a).eventually (gt_mem_nhds ((h.norm_le b a).trans_lt (max_lt (hb.trans hR) lt)))] with u hu z m
    exact (tri z (u b) (u a)).trans_lt (max_lt (m.1.trans_lt hR) hu)

theorem Over.expand (h : Over y) (hA : IsReps y A) (hF : F ∈ AnalyticGerms₂.germs (ln y)) (hM : M ∈ ln y) (s₀ : Finset A) :
    ∃ s ≥ s₀, ∃ N ∈ (base p H).near, ∃ (b : H) (C c : ℂ_[p]), ds y b < ‖C‖ ∧ Circ F M N b C ∧ (∀ j ∈ s, ‖c‖ < ds y j ∧ Circ F M N j c) ∧
      ∀ᶠ w in ln y, F w = ser (fun n => shnirelmanCoeff (w b) C (F ∘ pr (w ∘ some)) (-n)) ((w none - w b) / C) +
        ∑ j ∈ s, c / (w none - w j.1) * ser (fun n => shnirelmanCoeff (w j.1) c (F ∘ pr (w ∘ some)) (n + 1)) (c / (w none - w j.1)) := by
  obtain ⟨M', m, an, sub⟩ := (Eventually.and hF (eventually_smallSets_subset.2 hM)).exists_mem_of_smallSets
  obtain ⟨s, le, k⟩ := ((eventually_ge_atTop s₀).and (h.basis hA m)).exists
  obtain ⟨R, hR, k⟩ := k.exists_gt
  obtain ⟨r, hr, k⟩ := k.exists_lt
  obtain ⟨b, hb⟩ := exists_lt_of_ciInf_lt hR
  obtain ⟨C, C1, C2⟩ := exists_norm p (y.nonneg _) hb
  obtain ⟨R', R1, R2⟩ := exists_between C1
  obtain ⟨r', r1, r2⟩ : ∃ r' > max 0 r, ∀ _ : A, r' < rad y := by
    obtain _ | ⟨⟨j⟩⟩ := isEmpty_or_nonempty A
    exacts [(exists_gt _).imp fun _ h => ⟨h, isEmptyElim⟩, (exists_between (max_lt (hA.ds j j.2).2 hr)).imp fun _ h => ⟨h.1, fun _ => h.2⟩]
  obtain ⟨c, c1, c2⟩ := exists_norm p (le_max_left ..) r1
  rw [max_lt_iff, norm_pos_iff] at c1
  have sep {R r} (hR : ds y b < R) (hr : ∀ _ : A, r < rad y) : ∀ᶠ u in (base p H).near, Sep (u b) R s (fun j => u j) r :=
    s.eventually_all.2 fun j _ => .and (.of_forall fun _ => (hr j).trans ((rad_le b).trans_lt hR)) <|
      ((tendsto_base j.1 b).eventually (gt_mem_nhds ((h.norm_le j b).trans_lt (max_lt ((hA.ds j j.2).1 ▸ (rad_le b).trans_lt hR) hR)))).and <|
      s.eventually_all.2 fun i _ => eventually_imp_distrib_left.2 fun ne =>
        (tendsto_base j.1 i).eventually (lt_mem_nhds ((hr j).trans_le (hA.sep j.2 i.2 (Subtype.coe_ne_coe.2 (Ne.symm ne)))))
  have lt (j : A) : ‖c‖ < ds y j := (hA.ds j j.2).1 ▸ c2.trans (r2 j)
  refine ⟨s, le, _, (k b hb).and (sep R1 r2), b, C, c, C1,
    circ_of an sub (norm_pos_iff.1 ((y.nonneg _).trans_lt C1)) R2 C2 fun u m z l1 l2 => m.1 z ⟨l1, fun j hj => (c1.2.trans c2).le.trans (m.2.outer l2 j hj)⟩,
    fun j hj => ⟨lt j, circ_of an sub c1.1 c1.2 c2 fun u m z l1 l2 => m.1 z ⟨((m.2.inner hj l1).1.trans (R2.trans C2)).le, fun i hi =>
      (em (i = j)).elim (fun e => e ▸ l2) fun ne => (c1.2.trans c2).le.trans ((m.2.inner hj l1).2 i hi ne).le⟩⟩, ?_⟩
  filter_upwards [h.tendsto.eventually (k b hb), h.tendsto.eventually (sep C1 fun j => c2.trans (r2 j)), (tendsto_norm_sub_dist y b).eventually (gt_mem_nhds C1),
    s.eventually_all.2 fun j _ => (tendsto_norm_sub_dist y j).eventually (lt_mem_nhds (lt j))] with w m sp z1 z2
  refine (congrArg F (pr_comp_some_none w).symm).trans (IsAnalyticElement₂.expand (isAnalyticElement_comp_pr an (fun _ h => h.1) ?_
    fun z h => m z ⟨h.1.trans C2.le, fun j hj => c1.2.le.trans (h.2 j hj)⟩) sp c1.1 z1 z2)
  simp only [discWithHoles₂, Set.setOf_and, Set.setOf_forall]
  refine .inter ?_ (isClosed_biInter fun j _ => ?_) <;> exact isClosed_le (by fun_prop) (by fun_prop)

theorem lin_mem (y : Pt p H[X]) (a : H) : (fun w => w none - w a) ∈ AnalyticGerms₂.germs (ln y) :=
  sub_mem ((AnalyticGerms₂.thick_nearTo _).coord none) ((AnalyticGerms₂.thick_nearTo _).coord (some a))
theorem inv_mem (h : 0 < ds y a) : (fun w => (w none - w a)⁻¹) ∈ AnalyticGerms₂.germs (ln y) :=
  AnalyticGerms₂.germs_inv (lin_mem y a) (half_pos h) ((tendsto_norm_sub_dist y a).eventually (le_mem_nhds (half_lt_self h)))

theorem Over.coker (h : Over y) (hA : IsReps y A) (hF : F ∈ AnalyticGerms₂.germs (ln y)) : ∃ (s : Finset A) (c : A → (H → ℂ_[p]) → ℂ_[p]),
    (∀ j ∈ s, c j ∈ AnalyticGerms₂.germs (base p H).near) ∧ ∃ G ∈ AnalyticGerms₂.germs (ln y), ∀ᶠ w in ln y, HasPartialDerivX G (F w - ∑ j ∈ s, c j (w ∘ some) * (w none - w j.1)⁻¹) w := by
  obtain ⟨s, -, N, hN, b, C, c, lt, out, inn, e⟩ := h.expand hA hF univ_mem ∅
  have key {a c q r} (k : Circ F .univ N a c) (e : ℕ → ℤ) (hq : q ∈ AnalyticGerms₂.germs (ln y)) (t : Tendsto (‖q ·‖) (ln y) (𝓝 r)) (lt : r < 1) :
      ∃ G ∈ AnalyticGerms₂.germs (ln y), ∀ᶠ w in ln y, ∀ v, HasPartialDerivX q v w → HasPartialDerivX G (ser (fun n => shnirelmanCoeff (w a) c (F ∘ pr (w ∘ some)) (e n)) (q w) * v) w := by
    obtain ⟨B, bd⟩ := k.bd
    refine ⟨_, prim_mem (l := ln y) (h.tendsto hN) (fun n => comp_poly (k.an (e n)) (· ∘ some) (fun j => ⟨.X (some j), by simp⟩) fun _ m => m)
      (fun w m n => bd _ m (e n)) hq t lt, ?_⟩
    filter_upwards [h.tendsto hN, t.eventually (gt_mem_nhds lt)] with w m lt v d
    exact (hasDerivAt_prim (fun n => bd _ m (e n)) lt).comp_of_eq _ d (by simp)
  obtain ⟨G, G1, G2⟩ := key (q := fun w => (w none - w b) / C) out (-·) (mul_mem (lin_mem y b) (algebraMap_mem _ C⁻¹))
    (by simpa using (tendsto_norm_sub_dist y b).div_const ‖C‖) ((div_lt_one (norm_pos_iff.2 out.ne)).2 lt)
  have (j) (hj : j ∈ s) : ∃ G ∈ AnalyticGerms₂.germs (ln y), ∀ᶠ w in ln y,
      HasPartialDerivX G (c / (w none - w j.1) * ser (fun n => shnirelmanCoeff (w j.1) c (F ∘ pr (w ∘ some)) (n + 1)) (c / (w none - w j.1)) -
        c * shnirelmanCoeff (w j.1) c (F ∘ pr (w ∘ some)) 1 * (w none - w j.1)⁻¹) w := by
    obtain ⟨lt, k⟩ := inn j hj
    obtain ⟨B, bd⟩ := k.bd
    have pos := (norm_nonneg _).trans_lt lt
    obtain ⟨G, G1, G2⟩ := key (q := fun w => c / (w none - w j.1)) k (fun n => (n + 1 : ℕ) + 1) (mul_mem (algebraMap_mem _ c) (inv_mem pos))
      (by simp only [norm_div]; exact tendsto_const_nhds.div (tendsto_norm_sub_dist y j) pos.ne') ((div_lt_one pos).2 lt)
    refine ⟨_, Subalgebra.smul_mem _ G1 (-c), ?_⟩
    filter_upwards [G2, h.tendsto hN, (tendsto_norm_sub_dist y j).eventually (lt_mem_nhds lt)] with w d m lt
    have pos := (norm_nonneg _).trans_lt lt
    rw [← div_lt_one pos, ← norm_div] at lt
    replace bd (n : ℕ) : ‖shnirelmanCoeff (w j.1) c (F ∘ pr (w ∘ some)) (n + 1)‖ ≤ B := bd _ m _
    refine ((d _ ((hasDerivAt_const _ c).div ((hasDerivAt_id' _).sub_const (w j.1)) (norm_pos_iff.1 pos))).const_mul (-c)).congr_deriv ?_
    rw [(hasSum_ser bd lt).unique (HasSum.zero_add (((hasSum_ser (fun n => bd (n + 1)) lt).mul_left (c / (w none - w j.1))).congr_fun fun n => by ring))]
    simp only [Nat.cast_zero, zero_add, pr_comp_some_none]; generalize w none - w j.1 = t; ring
  choose! g g1 g2 using this
  refine ⟨s, fun j u => c * shnirelmanCoeff (u j) c (F ∘ pr u) 1, fun j hj => AnalyticGerms₂.mem_germs.2 ⟨N, hN, mul_mem (AnalyticGerms₂.const c) ((inn j hj).2.an 1)⟩, _,
    add_mem (Subalgebra.smul_mem _ G1 C) (sum_mem g1), ?_⟩
  filter_upwards [e, G2, s.eventually_all.2 g2] with w e d k
  rw [Finset.sum_fn, e, add_sub_assoc, ← Finset.sum_sub_distrib]
  exact HasDerivAt.add (((d _ (((hasDerivAt_id' _).sub_const (w b)).div_const C)).const_mul C).congr_deriv (by have := out.ne; field_simp)) (HasDerivAt.fun_sum k)

theorem Over.kernel (h : Over y) (hG : G ∈ AnalyticGerms₂.germs (ln y)) (d : ∀ᶠ w in ln y, HasPartialDerivX G 0 w) :
    ∃ c ∈ AnalyticGerms₂.germs (base p H).near, ∀ᶠ w in ln y, G w = c (w ∘ some) := by
  obtain ⟨A, hA, -⟩ := exists_reps y 0
  obtain ⟨s, -, N, hN, b, C, c, -, out, inn, e⟩ := h.expand hA hG d ∅
  refine ⟨_, AnalyticGerms₂.mem_germs.2 ⟨N, hN, out.an 0⟩, ?_⟩
  filter_upwards [e, h.tendsto hN] with w e m
  have key {a c} (k : Circ G {w | HasPartialDerivX G 0 w} N a c) {n : ℤ} (n0 : n ≠ 0) : shnirelmanCoeff (w a) c (G ∘ pr (w ∘ some)) n = 0 := by
    have el : IsAnalyticElement₂ (sphere (w a) ‖c‖) (G ∘ pr (w ∘ some)) := k.el _ m
    have dm (z) (e : ‖z - w a‖ = ‖c‖) : HasDerivAt (mon (w a) c n) (n * ((z - w a) / c) ^ (n - 1) * (1 / c)) z :=
      (hasDerivAt_zpow n _ (.inl (div_ne_zero (sub_ne k.ne e) k.ne))).comp (h := fun z => (z - w a) / c) z (((hasDerivAt_id' z).sub_const (w a)).div_const c)
    have t := (((IsAnalyticElement₂.mon k.ne n).mul el).residue k.ne fun z e =>
      (dm z e).mul
        (show HasDerivAt (G ∘ pr (w ∘ some)) 0 z from k.mem _ m z e)).of_eq (g := (n / c) • (mon (w a) c n * G ∘ pr (w ∘ some))) fun z e => by
      have := k.ne; have := sub_ne k.ne e
      simp [mon, zpow_sub_one₀ (div_ne_zero this k.ne)]; field_simp
    simpa [n0, k.ne] using tendsto_nhds_unique ((el.mean k.ne n).const_mul (n / c)) (t.congr fun _ => map_smul ..)
  rw [e, Finset.sum_eq_zero fun j hj => by simp [ser, key (inn j hj).2 (Nat.cast_add_one_ne_zero _)], ser,
    tsum_eq_single 0 fun n n0 => by rw [key out (by simpa), mul_zero]]; simp

variable (y a) in
def noRes : Submodule ℂ_[p] ((Option H → ℂ_[p]) → ℂ_[p]) where
  carrier := {F | ∀ c ≠ 0, ‖c‖ < rad y → ∀ᶠ u in (base p H).near, HasMean (u a) c (mon (u a) c 1 * F ∘ pr u) 0}
  zero_mem' := by simp [HasMean]
  add_mem' f g c c0 lt := ((f c c0 lt).and (g c c0 lt)).mono fun u h => by simpa [HasMean, Pi.add_comp, mul_add] using h.1.add h.2
  smul_mem' t _ f c c0 lt := (f c c0 lt).mono fun u h => by simpa [HasMean, Pi.smul_comp] using h.const_mul t

theorem mean_frac (g : (H → ℂ_[p]) → ℂ_[p]) {u : H → ℂ_[p]} {c} (c0 : c ≠ 0) (h : ‖u b - u a‖ ≠ ‖c‖) :
    HasMean (u a) c (mon (u a) c 1 * (fun w => g (w ∘ some) * (w none - w b)⁻¹) ∘ pr u) (g u * (c⁻¹ * windingNumber (u a) c (u b))) :=
  .of_eq (((mean_pole c0 h).const_mul _).congr fun k => ((avg (u a) c k).map_smul _ _).symm) fun _ _ => mul_left_comm ..

theorem mem_noRes (g : (H → ℂ_[p]) → ℂ_[p]) (h : rad y ≤ ‖b - a‖) : (fun w => g (w ∘ some) * (w none - w b)⁻¹) ∈ noRes y a := fun c c0 lt =>
  ((tendsto_base b a).eventually (lt_mem_nhds (lt.trans_le h))).mono fun u l => by simpa [windingNumber, l.not_gt] using mean_frac g c0 l.ne'

theorem Over.residue (h : Over y) (hA : IsReps y A) (ha : a ∈ A) (hG : G ∈ AnalyticGerms₂.germs (ln y)) (hF : F ∈ noRes y a) {g : (H → ℂ_[p]) → ℂ_[p]}
    (d : ∀ᶠ w in ln y, HasPartialDerivX G (g (w ∘ some) * (w none - w a)⁻¹ + F w) w) : ∀ᶠ u in (base p H).near, g u = 0 := by
  obtain ⟨s, le, N, hN, b, C, c, -, -, inn, -⟩ := h.expand hA hG d {⟨a, ha⟩}
  obtain ⟨lt, k⟩ := inn ⟨a, ha⟩ (le (by simp))
  filter_upwards [hN, hF c k.ne (lt.trans_eq (hA.ds a ha).1)] with u m t
  simpa [windingNumber, k.ne] using tendsto_nhds_unique ((mean_frac (u := u) (a := a) (b := a) g k.ne (.symm (by simpa using k.ne))).add t)
    (((k.el u m).residue k.ne (k.mem u m)).congr fun _ => by rw [← map_add, ← mul_add]; rfl)

end ArtinSoluble.L.BerkovichSpaces.Hole
