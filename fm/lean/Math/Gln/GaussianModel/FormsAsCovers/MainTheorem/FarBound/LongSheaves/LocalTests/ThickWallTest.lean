import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.ExtensionByZero

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests (Cox Sheaves Filtration)
open FormsAsCovers.Tests.Space (mem_div)
open FormsAsCovers.Near (NormOn)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Summit.Near (hilbertOf)
open Fibres (polars derive)
open Layers (limit)
open Hall.Angles.Ordinary (small_mul)

variable {P ι : Type} [Divisors P] {d : ℕ} [NeZero d] {b : Band P} {l : ℕ} {β : ℂ} {w c ε : ℝ} {C U : P → ℝ} {s : Set (P → ℝ)} {θ : ℕ → Tests.Poly P} {a : ℝ} {H : (convex P).Convex}

variable (d U s θ a) in
def Broad : Prop := ∀ᶠ T in (whole P).rich, Exact.Fit (Exact.modelConstantsCost d) T → T.H - U ∈ T.Nef → ∀ᶠ j in atTop, NormOn T (fun M => ∀ C ∈ s, T.LiesOn C M) (θ j) a

variable (b c l C) in
structure Band.Under (lines : Set (P → ℝ)) : Prop where
  concave : IsConvex (-C)
  on ⦃p⦄ : 0 < C p → C p ≤ b.V p - l * b.z p ∧ ∀ υ ∈ lines, υ p < c * b.V p

variable (c θ) in
structure LinePolynomialData.IsFat (x : LinePolynomialData d b) : Prop where
  global : ∃ A, Broad d b.U ∅ θ A
  lean : ∀ ε > 0, ∀ᶠ l : ℕ in atTop, ∀ ⦃C⦄, b.Under l c C {x.υ} → ∀ᶠ T in (whole P).rich, Exact.Fit (Exact.modelConstantsCost d) T → T.H - (b.U + (l : ℝ) • b.z) ∈ T.Nef →
    ∀ N ≥ (1 : ℝ), T.H - N • (x.υ ⊔ 0) ∈ T.Nef → ∀ᶠ j in atTop, Exact.NormLocal T C (θ j) (b.B / N) ε
  near : ∀ ε > 0, Broad d b.U {b.z, b.V - x.υ ⊔ 0} (θ - x.θ) ε

theorem within_limit {T : Sheaves P} {M : T.Ob} (div : T.Div = Deg H) (h : ∀ᶠ j in atTop, ∀ ⦃c χ⦄, T.IsTest (fun _ => True) c χ → |T.op (θ j) χ M| ≤ c * a) :
    Layers.Within (limit H T.C θ) M a := fun _ χ _ t =>
  (congrArg abs (Layers.limit_apply ..)).trans_le (Layers.abs_limit_le (h.mono fun j h => Layers.derive_apply div (θ j) χ ▸ h t))

theorem abs_prod_le {T : Sheaves P} {M : T.Ob} (div : T.Div = Deg H) {θ : ι → ℕ → Tests.Poly P} {k : List ι} (Φ : ℕ → (T.Ob → ℝ) → Prop) {χ} (first : Φ 0 χ)
    (step : ∀ i ∈ k, ∀ᶠ j in atTop, ∀ n < k.length, ∀ χ, Φ n χ → Φ (n + 1) (T.op (θ i j) χ)) (last : ∀ χ, Φ k.length χ → |χ M| ≤ a) :
    |(k.map (limit H T.C <| θ ·)).prod (hilbertOf H χ M) 0| ≤ a := by
  induction k generalizing Φ χ with
  | nil => simpa [hilbertOf, T.twist_zero] using last χ first
  | cons i k ih =>
  rw [List.forall_mem_cons] at step
  refine (congrArg abs (Layers.limit_apply (θ i) ((k.map (limit H T.C <| θ ·)).prod _))).trans_le (Layers.abs_limit_le (step.1.mono fun j h => ?_))
  rw [← Module.End.mul_apply, show derive H T.C (θ i j) * _ = _ * derive H T.C (θ i j) from
    (Layers.steady H).list_prod_mem (L := k.map (limit H T.C <| θ ·)) (List.forall_mem_map.2 fun _ _ => Layers.lifted_mem _) _ ⟨_, rfl⟩, Module.End.mul_apply,
    show derive H T.C (θ i j) (hilbertOf H χ M) = _ from Fibres.derive_eq div _ χ M]
  exact ih (Φ <| · + 1) (h 0 (by simp) χ first) (fun i m => (step.2 i m).mono fun _ h n l => h _ (by simpa)) last

namespace Stage
variable {A : Type} [Ring A] {F : Filtration (convex P) d A} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {h : Deg H} (S : Stage F R h)

theorem above (c : IsConvex U) (k : IsConvex (h.1 - U)) : S.T.H - U ∈ S.T.Nef := by simpa using S.sub_mem (r := 1) c (by simpa)

theorem broad (k : ∀ᶠ j in atTop, NormOn S.T (fun M => ∀ C ∈ (∅ : Set _), S.T.LiesOn C M) (θ j) a) (p : 0 < a) : Layers.Mild S.T (limit H (Cox.const d 0) θ) a :=
  S.const ▸ .of_limit S.div (by simpa using k) p

end Stage

theorem Broad.mono (h : Broad d U s θ a) (l : a ≤ c) : Broad d U s θ c :=
  Eventually.mono h fun T h f u => (h f u).mono fun _ h _ _ t M q => (h t q).trans (by have := t.2; have := T.mass_nonneg M; gcongr)

variable {k : List (LinePolynomialData d b)} {f : LinePolynomialData d b → ℕ → Tests.Poly P} (fat : ∀ x ∈ k, x.IsFat c (f x)) (low : IsConvex (b.U - b.Z))

variable (k) in
abbrev lines : Set (P → ℝ) := {υ | ∃ x ∈ k, x.υ = υ}

theorem Band.Under.one (h : b.Under l c C (lines k)) {x} (m : x ∈ k) : b.Under l c C {x.υ} := ⟨h.1, fun _ p => (h.2 p).imp_right fun h _ e => h _ ⟨x, m, e.symm⟩⟩

include fat

theorem exists_broad : ∃ A ≥ b.B, ∀ x ∈ k, Broad d b.U ∅ (f x) A :=
  ((eventually_ge_atTop _).and (k.finite_toSet.eventually_all.2 fun x m => let ⟨A, h⟩ := (fat x m).global; (eventually_ge_atTop A).mono fun _ => h.mono)).exists

theorem eventually_abs_product_le_thickWall {K : ℝ} (one : 1 ≤ K) : ∀ᶠ l : ℕ in atTop, ∀ ⦃C⦄, b.Under l c C (lines k) → ∀ᶠ H in polars P, Always d H (b.U + (l : ℝ) • b.z) {C} fun h χ m =>
    (∀ x ∈ k, IsConvex (h - K • (x.υ ⊔ 0))) → |product d H k f χ| ≤ ((b.B + 1) / K) ^ k.length * m := by
  obtain ⟨A, big, broad⟩ := exists_broad fat
  have B1 := b.one_le; have A1 := B1.trans big
  filter_upwards [k.finite_toSet.eventually_all.2 fun x m => (fat x m).lean (K * (K * A) ^ k.length)⁻¹ (by positivity)] with l lean C under
  filter_upwards [eventually_stage (d := d) (k.finite_toSet.eventually_all.2 fun x m => (lean x m (under.one m)).and (broad x m))] with H all _ _ F R _ _ _ h E am u thick on long
  obtain ⟨S, all⟩ := all R am
  obtain ⟨M, e, mass, chi⟩ := S.exists_out thick
  have cz := b.convex_z.const_mul l.cast_nonneg
  have more : IsConvex (h.1 - b.U) := (u.add cz).congr fun _ => by dsimp; ring
  rw [← mass, ← chi, ← S.chi, product, ← S.const]
  refine abs_prod_le S.div (fun n χ => S.T.IsTest (fun _ => True) (A ^ n) χ ∧ S.T.IsTest (S.T.LiesOn C) (((b.B + 1) / K) ^ n) χ) (by simpa using ⟨S.test _, S.test _⟩)
    (fun x m => ?_) fun χ t => t.2.le (S.lies.2 (e ▸ on C rfl))
  filter_upwards [(all x m).1 S.fit (S.above (b.convex.1.add cz) u) K one (S.above (x.convex.const_mul (by positivity)) (long x m)),
    (all x m).2 S.fit (S.above b.convex.1 more)] with j lean broad n lt χ ⟨s, t⟩
  have add := S.T.thick_top.additive_op s.1 (f x j)
  refine ⟨⟨add, by positivity, fun _ => (broad s fun _ => False.elim).trans_eq (by ring)⟩, add.mono fun _ _ => trivial, by positivity,
    fun on => (lean s t on).trans (mul_le_mul_of_nonneg_right ?_ (S.T.mass_nonneg _))⟩
  grw [← pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le one A1) lt.le, pow_succ', add_div b.B 1 K, add_mul]
  refine add_le_add le_rfl (le_of_eq_of_le (b := 1 / K * (1 / K) ^ n) (by simp only [mul_pow, div_pow, one_pow]; field_simp) (by gcongr _ * ?_ ^ _; exact le_add_of_nonneg_left (by positivity)))

theorem eventually_ends {x} (mem : x ∈ k) (e : Bool) (ε0 : 0 < ε) : ∀ᶠ l : ℕ in atTop, ∀ ⦃C⦄, b.Under l c C (lines k) →
    Normed d (b.U + (l : ℝ) • b.z) {bif e then x.υ else -x.υ, C} (product d · k f) ε := by
  obtain ⟨A, big, broad⟩ := exists_broad fat
  have B1 := b.one_le; have A1 := B1.trans big
  obtain ⟨η, η0, small⟩ := (small_mul (A ^ k.length * 2 * cost d 1) ε0).exists_gt
  obtain ⟨N, one, tiny⟩ := ((eventually_ge_atTop 1).and ((tendsto_const_div_atTop_nhds_zero_nat b.B).eventually_le_const η0)).exists
  filter_upwards [(fat x mem).lean η η0] with l lean C under
  refine (Normed.flat (N := N) (a := A ^ k.length * (2 * η)) (U := b.U + (l : ℝ) • b.z) (u := bif e then x.υ else 0) (G := bif e then x.υ else -x.υ) ?_ (by positivity) x.convex
    (mem_div (Y := whole P) (IsConvex.of_unit (e.rec (neg_mem x.unit) x.unit))) (e.rec (zero_mem _) x.unit)
    (e.rec (fun _ q => max_eq_right (neg_pos.1 q).le) fun _ q => max_eq_left q.le)).mono (by linarith)
  filter_upwards [eventually_stage (d := d) ((lean (under.one mem)).and (k.finite_toSet.eventually_all.2 broad))] with H all _ _ F R _ _ _ h E am u thick on
  obtain ⟨S, lean, all⟩ := all R am
  obtain ⟨M, e, mass, chi⟩ := S.exists_out thick
  have cz := b.convex_z.const_mul l.cast_nonneg; have cυ := x.convex.const_mul N.cast_nonneg
  have more : IsConvex (h.1 - b.U) := ((u.add cz).add cυ).congr fun _ => by dsimp; ring
  have wall : Layers.Within (limit H (Cox.const d 0) (f x)) M (2 * η * S.T.mass M) := S.const ▸ within_limit S.div
    ((lean S.fit (S.above (b.convex.1.add cz) ((u.add cυ).congr fun _ => by dsimp; ring)) N (mod_cast one)
      (S.above cυ ((u.add (b.convex.1.add cz)).congr fun _ => by dsimp; ring))).mono fun j h c χ t => by
        have := t.2; have := S.T.mass_nonneg M
        grw [h t (t.mono fun _ _ => trivial) (S.lies.2 (e ▸ on C rfl)), tiny]; linarith)
  replace wall := Layers.Mild.factor (f := fun x : LinePolynomialData d b => limit H (Cox.const d 0) (f x)) S.div A1
    (fun x m => S.broad (all x m S.fit (S.above b.convex.1 more)) (by positivity)) mem wall
  have := wall one_pos (S.test fun _ => True)
  rw [S.chi, mass, chi] at this
  exact this.trans_eq (by ring)

include low in
theorem normed_thin (ε0 : 0 < ε) : Normed d b.U (insert b.z {b.V - x.υ ⊔ 0 | x ∈ k}) (fun H => product d H k f - global k H) ε := by
  obtain ⟨A, big, broad⟩ := exists_broad fat
  have B1 := b.one_le; have A1 := B1.trans big
  obtain ⟨η, η0, small⟩ := (small_mul (A ^ k.length * k.length) ε0).exists_gt
  filter_upwards [eventually_stage (d := d) (k.finite_toSet.eventually_all.2 fun x m => (x.exact.mild b.convex.1 b.convex.2 (by positivity) le_rfl).and
    (Eventually.and ((fat x m).near η η0) (broad x m)))] with H all _ _ F R _ _ _ h E am u thick on
  obtain ⟨S, all⟩ := all R am
  obtain ⟨M, e, mass, chi⟩ := S.exists_out thick
  have nef := S.above b.convex.1 u
  have near (x : LinePolynomialData d b) (m : x ∈ k) : Layers.Within (limit H (Cox.const d 0) (f x) - limit H (Cox.const d 0) x.θ) M (η * S.T.mass M) := by
    rw [← limit_sub, ← S.const]
    exact within_limit S.div (((all x m).2.1 S.fit nef).mono fun j h c χ t =>
      (h t fun C i => S.lies.2 (e ▸ on C (i.imp_right fun i => ⟨x, m, Eq.symm i⟩))).trans_eq (by ring))
  replace near := Layers.Mild.change (f := fun x : LinePolynomialData d b => limit H (Cox.const d 0) (f x)) (g := fun x : LinePolynomialData d b => limit H (Cox.const d 0) x.θ) S.div A1
    (fun x m => S.broad ((all x m).2.2 S.fit nef) (by positivity))
    (fun x m => one_smul ℝ (limit H _ x.θ) ▸ (((all x m).1 S rfl u 1 le_rfl ((u.add low).congr fun _ => by simp)).mono (b := A) (by simpa)).everywhere
      (by positivity) fun _ _ => False.elim) near
  have := near one_pos (S.test fun _ => True)
  rw [S.chi, mass, chi] at this
  exact this.trans (le_of_eq_of_le (by simp [mul_assoc]) (mul_le_mul_of_nonneg_right small.le (size_nonneg h E)))

include low in
theorem eventually_near_glued_test (ε0 : 0 < ε) : ∀ᶠ l : ℕ in atTop, ∀ ⦃β w C⦄, b.Good β w l → b.Holds (b.sector β w l) C → b.Under l c C (lines k) →
    ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃h : Deg H⦄ ⦃t : (F.axes H).Mod R → ℝ⦄,
      IsAmple (F.rich H) h → IsConvex (h.1 - b.U) → IsGlued k 0 C (inner k C) (single k H β) t →
        ∀ E, Sits 0 C E → |t E - product d H k f E.obj.chi| ≤ 4 ^ Cox.const d 0 * (b.error k.length w l + ε) * size h E := by
  have := cost_twist_constant_pos d 1
  filter_upwards [k.finite_toSet.eventually_all.2 fun _ m => eventually_ends fat m true (div_pos ε0 this)] with l wall β w C good holds under
  filter_upwards [k.finite_toSet.eventually_all.2 fun x m => ((wall x m under).flat (by positivity) b.convex_z (mem_div (Y := whole P) (IsConvex.of_unit b.unit)) b.unit
    fun p q => (b.z_eq p).trans (max_eq_left q.le)).mono (div_mul_cancel₀ ε this.ne').le, normed_thin fat low ε0, eventually_inner k good holds,
    eventually_compare k .zero le_rfl holds.1 (Exact.div_of_concave (holds.inner k).1) holds.cover] with H wall thin near compare A _ F R _ _ _ h t am u glued
  have e0 := good.error_nonneg k.length
  refine compare _ am (IsConvex.congr am.nef (by simp)) glued _ (by positivity) (fun E s on => ?_) fun x m E s on => ?_
  · rw [add_mul]
    refine (abs_sub_le _ (global k H E.obj.chi) _).trans (add_le_add (by simpa using near am u s.1 (by simpa) 1 le_rfl ((u.add low).congr fun _ => by simp))
      ((abs_sub_comm ..).trans_le (thin am u s.1 ?_)))
    rintro _ (rfl | ⟨x, m, rfl⟩) <;> refine on.mono fun p q => ?_ <;> obtain ⟨le, ⟨-, deep⟩, lt⟩ := (holds.inner k).2 q
    · exact le
    have := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ l from mod_cast good.deep) (q.le.trans le); have lt := lt x m
    dsimp; generalize inner k C p = y at q le; clear * - this lt q le deep; grind
  refine (wall x m am u s.1 ?_).trans (by linarith [mul_nonneg e0 (size_nonneg h E)])
  rintro _ (rfl | rfl | rfl)
  exacts [s.3.mono fun p q => by have := b.z_eq p ▸ (holds.2 q).1; clear * - q this; grind, on, s.3]

end FormsAsCovers.Summit.Far.Scales
