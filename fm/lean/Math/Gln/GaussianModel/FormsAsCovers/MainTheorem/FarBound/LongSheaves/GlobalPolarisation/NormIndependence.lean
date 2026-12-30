import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.GlobalPolarisation.CurvatureAtInfinity

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Long
open RamanujanBound RamanujanBound.Axes Filter Topology Transport Scales
open Real (exp)
open Grand.Limit (Divisors IsConvex)
open FormsAsCovers.Tests (Cox)
open FormsAsCovers.Tests.Space (mem_div eventually_nef)
open FormsAsCovers.Near (NormOn)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars)

variable {P : Type} [Divisors P] {d e j : ℕ} [NeZero d] {b : Band P} {C F Φ : P → ℝ} {U : (convex P).Convex} {c w K N : ℝ} {k : List (LinePolynomialData d b)} {f : LinePolynomialData d b → ℕ → Tests.Poly P}

structure IsPure (e : ℕ) (N : ℝ) (U : (convex P).Convex) (F : P → ℝ) (x : LinePolynomialData d b) (θ : ℕ → Tests.Poly P) : Prop where
  global : ∀ᶠ T in (whole P).rich, Exact.Fit (Exact.modelConstantsCost d) T → ∃ A > 0, ∀ᶠ j in atTop, NormOn T (fun _ => True) (θ j) A
  pole : ∀ᶠ T in (whole P).rich, Exact.Fit (Exact.modelConstantsCost d) T → ∀ ε > 0, ∀ᶠ j in atTop, NormOn T (T.LiesOn (-x.υ)) (θ j) ε
  lean {l C} : 2 ≤ l → b.Under l (N / 2) C {x.υ} → ∀ᶠ T in (whole P).rich, Exact.Fit (Exact.modelConstantsCost d) T → T.H - U.1 ∈ T.Nef → ∀ R ≥ (1 : ℝ), R • T.H - F ∈ T.Nef →
    ∀ K ≥ (1 : ℝ), T.H - K • (x.υ ⊔ 0) ∈ T.Nef → ∀ ε > 0, ∀ᶠ j in atTop, Exact.NormLocal T C (θ j) (b.B * (K⁻¹ + (R * exp (-l / (4 * e))) ^ e)) ε

def points (k : List (LinePolynomialData d b)) : P → ℝ := (k.map (·.υ ⊔ 0)).sum

theorem convex_points : ∀ k : List (LinePolynomialData d b), IsConvex (points k) ∧ ∀ x ∈ k, IsConvex (points k - x.υ ⊔ 0)
  | [] => ⟨.zero, nofun⟩
  | x :: k => ⟨x.convex.add (convex_points k).1, List.forall_mem_cons.2 ⟨by simpa [points] using (convex_points k).1,
      fun y m => (x.convex.add ((convex_points k).2 y m)).congr fun _ => (add_sub_assoc ..).symm⟩⟩

variable (pure : ∀ x ∈ k, IsPure e N U F x (f x))
include pure

theorem always_pole {x} (mem : x ∈ k) : ∀ᶠ H in polars P, Always d H 0 {-x.υ} fun _ χ m => ∀ ε > 0, |product d H k f χ| ≤ ε * m := by
  filter_upwards [eventually_stage (d := d) ((pure x mem).pole.and (k.finite_toSet.eventually_all.2 fun x m => (pure x m).global))] with H all _ _ F R _ _ _ h E am _ thick on ε ε0
  obtain ⟨S, pole, all⟩ := all R am
  obtain ⟨M, e, mass, chi⟩ := S.exists_out thick
  obtain ⟨A, A1, broad⟩ := ((eventually_ge_atTop (1 : ℝ)).and (k.finite_toSet.eventually_all.2 fun x m => (all x m S.fit).elim fun A l => (eventually_ge_atTop A).mono fun B le =>
    S.broad (θ := f x) (a := B) (l.2.mono fun _ l _ _ t M _ => by have := t.2; have := S.T.mass_nonneg M; grw [l t trivial, le]) (l.1.trans_le le))).exists
  have wall : Layers.Within (Layers.limit H (Cox.const d 0) (f x)) M (ε / A ^ k.length * S.T.mass M) := S.const ▸ within_limit S.div
    ((pole S.fit (ε / A ^ k.length) (by positivity)).mono fun j h c χ t => (h t (S.lies.2 (e ▸ on _ rfl))).trans_eq (by ring))
  have := Layers.Mild.factor (f := fun x : LinePolynomialData d b => Layers.limit H (Cox.const d 0) (f x)) S.div A1 broad mem wall one_pos (S.test fun _ => True)
  rw [S.chi, mass, chi] at this
  exact this.trans_eq (by field_simp)

variable (cF : IsConvex F) (one : 1 ≤ K) (two : 2 ≤ j) (under : b.Under j (N / 2) C (lines k))
include cF one two under

theorem always_deep (mem : w ∈ Set.Ioc 0 1) (small : (exp (-j / (4 * e)) / w) ^ e ≤ K⁻¹) :
    ∀ᶠ H in polars P, Always d H (U.1 + K • points k + w • F) {C} fun _ χ m => |product d H k f χ| ≤ (2 * (2 * b.B / K)) ^ k.length * m := by
  have B1 := b.one_le; have w0 := mem.1; have K0 := zero_le_one.trans one; have cK := (convex_points k).1.const_mul K0
  refine always_product (by positivity) (fun x m => ?_) ((IsConvex.add U.2 cK).add (cF.const_mul w0.le))
  filter_upwards [(pure x m).global, (pure x m).lean two (under.one m), eventually_nef (Y := whole P) U.2, eventually_nef (Y := whole P) cF,
    eventually_nef (Y := whole P) (convex_points k).1, eventually_nef (Y := whole P) ((convex_points k).2 x m)] with T global lean u v all rest fit nef
  replace v := T.Nef.smul_mem w0.le v; replace all := T.Nef.smul_mem K0 all
  refine ⟨(global fit).imp fun _ => And.right, fun ε ε0 => (lean fit (by convert add_mem nef (add_mem v all) using 1; module) w⁻¹ (one_le_inv_iff₀.2 mem)
    (by convert T.Nef.smul_mem (inv_pos.2 w0).le (add_mem nef (add_mem u all)) using 1; match_scalars <;> field_simp <;> ring) K one
    (by convert add_mem nef (add_mem (add_mem u v) (T.Nef.smul_mem K0 rest)) using 1; module) ε ε0).mono fun _ l _ _ _ M s t on => ?_⟩
  have := t.2; have := T.mass_nonneg M
  grw [l s t on, inv_mul_eq_div, small]; apply le_of_eq; ring

theorem exists_norm (e0 : 0 < e) (cΦ : IsConvex Φ) (N1 : 1 ≤ N) (c0 : 0 ≤ c) (mem : w ∈ Set.Ioc 0 1) (small : (exp (-j / (4 * e)) / (w * (1 - exp (-1 / (4 * e))))) ^ e ≤ K⁻¹)
    (core : ∀ p, 0 < C p → 0 < b.z p → (∀ x ∈ k, |x.υ p| ≤ N * b.V p) → Φ p ≤ F p + c * (b.V p - (j + 2) * b.z p)) :
    ∃ G ∈ Set.Icc Φ (F ⊔ Φ + (1 - exp (-1 / (4 * e)))⁻¹ • c • b.z), IsConvex G ∧ ∀ᶠ H in polars P, Always d H ((2 : ℝ) • (U.1 + K • points k + w • G)) {C}
      fun _ χ m => |product d H k f χ| ≤ 4 ^ Cox.const d 0 * (4 ^ Cox.const d 0 * (2 * (2 * b.B / K)) ^ k.length) * m := by
  have z0 : 0 ≤ b.z := le_sup_right.trans b.eq.le; have B1 := b.one_le; have w0 := mem.1
  have q1 : exp (-1 / (4 * e)) < 1 := Real.exp_lt_one_iff.2 (div_neg_of_neg_of_pos (by simp) (by positivity))
  have gap := sub_pos.2 q1
  obtain ⟨G, range, cG, each⟩ := exists_graded (z := c • b.z) cF cΦ (b.convex_z.const_mul c0) (smul_nonneg c0 z0) ⟨Real.exp_pos _, q1⟩
  have least (l : List (LinePolynomialData d b)) : ∃ I ≤ C, IsConvex (-I) ∧ (∀ x ∈ l, I ≤ N • b.V + x.υ) ∧ ∀ p, I p = C p ∨ ∃ x ∈ l, I p = N * b.V p + x.υ p := by
    induction l with
    | nil => exact ⟨C, le_rfl, under.1, nofun, by simp⟩
    | cons x l ih =>
    obtain ⟨I, le, concavity, all, eq⟩ := ih
    refine ⟨I ⊓ (N • b.V + x.υ), inf_le_left.trans le, (concavity.max ((b.concave.const_mul (zero_le_one.trans N1)).add (.of_unit (neg_mem x.unit)))).congr fun p => ?_,
      List.forall_mem_cons.2 ⟨inf_le_right, fun y m => inf_le_left.trans (all y m)⟩, fun p => ?_⟩
    · simp [← max_neg_neg, add_comm]
    have := eq p; simp only [Pi.inf_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; grind
  obtain ⟨I, le, concavity, above, eq⟩ := least k
  have on p (l : 0 < I p) := under.on (l.trans_le (le p))
  have main := always_graded (d := d) (t := (product d · k f)) (G := w • G) (V := b.V - (j : ℝ) • b.z) (U := U.1 + K • points k) (w := fun i => w * ((1 - exp (-1 / (4 * e))) * exp (-1 / (4 * e)) ^ i))
    (a := (2 * (2 * b.B / K)) ^ k.length) concavity cF cΦ b.convex_z (IsConvex.add U.2 ((convex_points k).1.const_mul (by positivity))) z0 c0 (by positivity)
    (sub_mem (Exact.div_of_concave b.concave) (Submodule.smul_mem _ _ (mem_div (Y := whole P) b.convex_z))) (fun p l => ⟨(le p).trans (on p l).1, fun i (lt : b.V p - j * b.z p < _) => by
      have pos := (l.trans_le (le p)).trans_le (on p l).1; have z : 0 < b.z p := pos_of_mul_pos_right (pos.trans lt) (by positivity)
      have V0 : 0 < N * b.V p := mul_pos (by positivity) (lt_of_le_of_lt (by positivity) (sub_pos.1 pos))
      linarith [mul_le_mul_of_nonneg_left lt.le c0, core p (l.trans_le (le p)) z fun x m =>
        abs_le.2 ⟨by linarith [show I p ≤ N * b.V p + x.υ p from above x m p], by linarith [(on p l).2 _ ⟨x, m, rfl⟩]⟩]⟩)
    (fun _ => by dsimp; positivity) (by simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le q1).const_mul _).const_mul w)
    (fun i => ((each i).const_mul w0.le).congr fun _ => by dsimp; ring) fun i =>
    always_deep (j := j + i) pure cF one (by omega) ⟨(concavity.max (b.concave.add (b.convex_z.const_mul (j + i).cast_nonneg))).congr fun p => by simp [← max_neg_neg]; ring_nf,
      fun p l => ⟨inf_le_right.trans_eq (by simp; ring), (on p (lt_inf_iff.1 l).1).2⟩⟩
      ⟨by positivity, by grw [mem.2, pow_le_one₀ (Real.exp_pos _).le q1.le]; simpa using (Real.exp_pos _).le⟩
      (le_of_eq_of_le (by rw [show -((j + i : ℕ) : ℝ) / (4 * e) = -j / (4 * e) + i * (-1 / (4 * e)) by push_cast; ring, Real.exp_add, Real.exp_nat_mul]; field_simp) small)
  refine ⟨G, range, cG, ?_⟩
  have := k.finite_toSet.to_subtype
  filter_upwards [main, k.finite_toSet.eventually_all.2 fun x => always_pole pure, eventually_pieces d (o := 0) .zero le_rfl under.1
    (G := fun x : Option {x | x ∈ k} => x.elim I (-·.1.υ)) (Option.rec (Exact.div_of_concave concavity) fun x => mem_div (Y := whole P) (IsConvex.of_unit (neg_mem x.1.unit))) fun p l => by
      by_contra! bad
      have a : 2 * I p < C p := bad none
      obtain e | ⟨x, m, e⟩ := eq p; · linarith
      have low := (under.on l).1.trans (sub_le_self _ (mul_nonneg j.cast_nonneg (z0 p)))
      nlinarith [show 2 * -x.υ p < C p from bad (some ⟨x, m⟩)]] with H main pole cut _ _ Γ R _ _ _ h E am big thick lies
  have nef : IsConvex (h.1 - 0) := by simpa using! am.nef
  refine cut (t := fun E => product d H k f E.obj.chi) am nef (fun _ _ _ e _ _ _ => test_ext _ e) _ (by positivity) ?_ E ⟨thick, off_zero, lies C rfl⟩
  rintro (_ | x) E sits on <;> replace on := on.mono (fun _ _ => inf_le_right)
  exacts [main am big sits.1 (Set.forall_mem_singleton.2 on), pole _ x.2 am nef sits.1 (Set.forall_mem_singleton.2 on) _ (by positivity)]

end FormsAsCovers.Summit.Far.Long
