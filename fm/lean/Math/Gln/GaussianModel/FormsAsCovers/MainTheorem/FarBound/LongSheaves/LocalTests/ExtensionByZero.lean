import Gln.GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.LocalTests.GraphTest

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Far.Scales
open CategoryTheory RamanujanBound RamanujanBound.Axes Filter Topology Transport
open Grand.Limit (Divisors IsConvex units)
open FormsAsCovers.Tests (Cox Sheaves Filtration)
open FormsAsCovers.Tests.Space (mem_div polar)
open FormsAsCovers.Near.Copy (whole)
open Fibres (polars)
open Layers (limit)

variable {P ι : Type} [Divisors P] {d l : ℕ} [NeZero d] {b : Band P} {β : ℂ} {w a : ℝ} {C G U u : P → ℝ}

variable (d) in
def Normed (U : P → ℝ) (s : Set (P → ℝ)) (t : ∀ H : (convex P).Convex, Test H) (a : ℝ) : Prop := ∀ᶠ H in polars P, Always d H U s fun _ χ m => |t H χ| ≤ a * m

theorem Normed.flat {s t Z} {N : ℕ} (k : Normed d (U + (N : ℝ) • Z) s t a) (a0 : 0 ≤ a) (cZ : IsConvex Z) (div : G ∈ (whole P).Div) (unit : u ∈ units P)
    (flat : ∀ p, 0 < G p → Z p = u p) : Normed d U (insert G s) t (a * cost d 1) := by
  have dZ := mem_div (Y := whole P) cZ; have du := mem_div (Y := whole P) (IsConvex.of_unit unit)
  filter_upwards [k, eventually_stage (d := d)
    (eventually_countable_forall.2 fun n : ℕ => Tests.Space.eventually_twist div (nsmul_mem dZ n) (nsmul_mem du n) fun p q => congrArg (n • ·) (flat p q)),
    Fibres.polars_mem dZ, Fibres.polars_mem du] with H k all mZ mu A _ F R _ _ _ h E am big thick on
  obtain ⟨onG, on⟩ := Set.forall_mem_insert.1 on
  obtain ⟨S, same⟩ := all R am
  obtain ⟨M, e, -⟩ := S.exists_out thick
  rw [mul_assoc]
  refine (k (h := h + N • ⟨_, mZ⟩) (am.imp fun _ => .imp_right fun k => (IsConvex.add k (cZ.const_mul N.cast_nonneg)).congr fun _ => by simp; ring)
    (big.congr fun _ => by simp) thick on).trans (mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ (size_le (A := F.rich H) (a := h + N • ⟨_, mu⟩) am.nef ?_ E)) a0)
  · rw [size_eq_sum, size_eq_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have eq := congrArg S.out (same (n * N) M (S.lies.2 (e ▸ onG)))
    have twist (g : Deg H) : (plain F R H).twist g (Cox.ob E) = Cox.ob ((Tests.Mods.tw g).obj E) := Cox.twist_isoClass.trans (by rw [show (F.cox H).deg g = g from (F.cox H).deg_ord g])
    rw [S.twist, S.twist, e] at eq
    simpa only [Tests.Mods.row_tw, smul_add, mul_smul] using
      (isSize_row (n • h)).iso (Cox.ob_eq_ob_iff_nonempty_iso.1 ((twist ((n * N) • ⟨_, mZ⟩)).symm.trans (eq.trans (twist ((n * N) • ⟨_, mu⟩))))).some
  exact ⟨((IsConvex.add am.nef am.nef).add (.of_unit (nsmul_mem unit N))).congr fun _ => by simp [add_assoc],
    (IsConvex.of_unit (neg_mem (nsmul_mem unit N))).congr fun _ => by simp⟩

theorem Normed.mono {s t a'} (k : Normed d U s t a) (l : a ≤ a') : Normed d U s t a' :=
  Eventually.mono k fun _ k _ _ _ _ _ _ _ _ _ am u thick on => (k am u thick on).trans (mul_le_mul_of_nonneg_right l (size_nonneg ..))

theorem eventually_null {k : List ι} {s} {θ : ι → _} {Z : ι → P → ℝ} (cU : IsConvex U) (a0 : 0 ≤ a) (slim : ∀ i ∈ k, IsConvex (Z i) ∧ HasLimitingNorm d U (Z i) s (θ i) a 0)
    (low : ∀ i ∈ k, IsConvex (U - Z i)) {i} (mem : i ∈ k) (div : G ∈ (whole P).Div) (unit : u ∈ units P) (flat : ∀ p, 0 < G p → Z i p = u p) :
    ∀ᶠ H in polars P, Always d H U (insert G s) fun _ χ _ => product d H k θ χ = 0 := by
  have each (N : ℕ) : Normed d (U + ((N + 1 : ℕ) : ℝ) • Z i) s (product d · k θ) (|1 / (N + 1 : ℝ)| * a ^ k.length) := by
    filter_upwards [eventually_stage (d := d) (k.finite_toSet.eventually_all.2 fun i m => (slim i m).2.mild cU (slim i m).1 a0 le_rfl)] with H all A _ F R _ _ _ h E am big thick on
    have more : IsConvex (h.1 - U) := (big.add ((slim i mem).1.const_mul (N + 1).cast_nonneg)).congr fun _ => by dsimp; ring
    obtain ⟨S, all⟩ := all R am
    obtain ⟨M, e, mass, chi⟩ := S.exists_out thick
    rw [← mass, ← chi]
    exact S.le (.factor (f := (limit H (Cox.const d 0) <| θ ·)) (Q := fun M => ∀ C ∈ s, S.T.LiesOn C M)
      (fun i m => by simpa using all i m S rfl more 1 le_rfl ((more.add (low i m)).congr fun _ => by simp)) mem (by
        simpa only [inv_smul_smul₀ (show (N + 1 : ℝ) ≠ 0 by positivity), mul_zero, add_zero, one_div] using
          (all i mem S rfl more (N + 1) (by simp) ((big.add cU).congr fun _ => by simp; ring)).smul (N + 1)⁻¹)) fun C m => S.lies.2 (e ▸ on C m)
  filter_upwards [eventually_countable_forall.2 fun N => (each N).flat (by positivity) (slim i mem).1 div unit flat] with H all A _ F R _ _ _ h E am big thick on
  simpa using ge_of_tendsto' (((tendsto_one_div_add_atTop_nhds_zero_nat.abs.mul_const _).mul_const _).mul_const _) (all · am big thick on)

variable {A : Type} [Ring A] {F : Filtration (convex P) d A} {R : Type} [Ring R] [Algebra ℚ R] [BigLength R] {H : (convex P).Convex} (k : List (LinePolynomialData d b))

variable (o C I : P → ℝ) (τ : Test H) in
structure IsGlued (t : (F.axes H).Mod R → ℝ) : Prop where
  add : AddsOn o C t
  inner ⦃E⦄ : Sits o C E → Lies I E → t E = τ E.obj.chi
  outer ⦃E⦄ : Sits o C E → Lies (top k) E → t E = 0

variable {k} in
theorem IsGlued.mono {o C' I I' τ} {t : (F.axes H).Mod R → ℝ} (g : IsGlued k o C I τ t) (x : ∀ p, 0 < C' p → C' p ≤ C p) (y : ∀ p, 0 < I' p → I' p ≤ I p) : IsGlued k o C' I' τ t :=
  ⟨g.1.mono x, fun _ s on => g.2 ⟨s.1, s.2, s.3.mono x⟩ (on.mono y), fun _ s => g.3 ⟨s.1, s.2, s.3.mono x⟩⟩

section
variable {o I : P → ℝ} (co : IsConvex o) (o0 : 0 ≤ o) (concavity : IsConvex (-C)) (div : I ∈ (whole P).Div) (le : ∀ p, 0 < C p → C p ≤ I p + top k p)
include co o0 concavity div le

theorem exists_isGlued : ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] (F : Filtration (convex P) d A) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R] (τ : Test H),
    (∀ x ∈ k, ∀ E : (F.axes H).Mod R, Sits o C E → Lies I E → Lies x.υ E → τ E.obj.chi = 0) → ∃ t : (F.axes H).Mod R → ℝ, IsGlued k o C I τ t :=
  have := k.finite_toSet.to_subtype
  (exists_glue d co o0 concavity (G := fun x : {x | x ∈ k} => x.1.υ) (fun x => mem_div (Y := whole P) (IsConvex.of_unit x.1.unit)) div (mem_div (Y := whole P) (convex_top k))
    (fun p q => (le p q).trans (add_le_add le_sup_left le_sup_left)) fun p q => (exists_top k q).imp fun _ l => by linarith).mono fun _ h _ _ F R _ _ _ τ zero =>
      (h F R τ fun x => zero x x.2).imp fun _ h => ⟨h.1, fun _ s => (h.2 _ s).1, fun _ s => (h.2 _ s).2⟩

theorem eventually_compare : ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃h : Deg H⦄
    ⦃t : (F.axes H).Mod R → ℝ⦄ ⦃τ⦄ (ν : Test H), IsAmple (F.rich H) h → IsConvex (h.1 - o) → IsGlued k o C I τ t → ∀ a ≥ 0,
      (∀ E : (F.axes H).Mod R, Sits o C E → Lies I E → |τ E.obj.chi - ν E.obj.chi| ≤ a * size h E) →
      (∀ x ∈ k, ∀ E : (F.axes H).Mod R, Sits o C E → Lies x.υ E → |ν E.obj.chi| ≤ a * size h E) → ∀ E, Sits o C E → |t E - ν E.obj.chi| ≤ 4 ^ Cox.const d 0 * a * size h E := by
  have := k.finite_toSet.to_subtype
  filter_upwards [eventually_pieces d co o0 concavity (G := fun j : Option {x | x ∈ k} => j.elim I (·.1.υ)) (·.rec div fun x => mem_div (Y := whole P) (IsConvex.of_unit x.1.unit))
    fun p q => (le_or_gt (C p) (2 * I p)).elim (⟨none, ·⟩) fun lt => let ⟨x, l⟩ := exists_top k (p := p) (by linarith [le p q]); ⟨some x, by dsimp; linarith [le p q]⟩]
    with H pieces A _ F R _ _ _ h t τ ν am small glued a a0 first second
  refine pieces am small (glued.add.sub ν) a a0 ?_
  rintro (_ | ⟨x, m⟩) E sits on <;> replace on := on.mono fun _ _ => min_le_right ..
  · exact glued.inner sits on ▸ first E sits on
  rw [glued.outer sits (on.mono fun p _ => (le_top k p).2 x m), zero_sub, abs_neg]
  exact second x m E sits on

end

variable {k} in
theorem Band.Holds.cover {Ω} (h : b.Holds Ω C) (p) (q : 0 < C p) : C p ≤ Scales.inner k C p + top k p := by
  have := (le_top k p).1; have low := (h.2 q).1; have e := b.z_eq p
  dsimp [Scales.inner]; clear * - this low e q; grind

variable (good : b.Good β w l) (holds : b.Holds (b.sector β w l) C) (low : IsConvex (b.U - b.Z))
include good holds

include low in
theorem eventually_fibre {x} (m : x ∈ k) (e : Bool) : ∀ᶠ H in polars P, Always d H b.U {bif e then x.υ else -x.υ, inner k C} fun _ χ _ => single k H β χ = 0 :=
  eventually_null (Z := fun x : LinePolynomialData d b => x.υ ⊔ 0) (u := bif e then x.υ else 0) b.convex.1 (zero_le_one.trans b.one_le) (fun x m => ⟨x.convex, (x.inner good holds m).1⟩)
    (fun x _ => (low.add x.long).congr fun _ => by simp) m (mem_div (Y := whole P) (IsConvex.of_unit (e.rec (neg_mem x.unit) x.unit))) (e.rec (zero_mem _) x.unit)
    (e.rec (fun _ q => max_eq_right (neg_pos.1 q).le) fun _ q => max_eq_left q.le)

include low in
theorem exists_glued : ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] (F : Filtration (convex P) d A) (R : Type) [Ring R] [Algebra ℚ R] [BigLength R],
    ∃ t : (F.axes H).Mod R → ℝ, IsGlued k 0 C (inner k C) (single k H β) t := by
  filter_upwards [Fibres.polars_mem (mem_div (Y := whole P) b.convex.1), k.finite_toSet.eventually_all.2 fun _ m => eventually_fibre k good holds low m true,
    exists_isGlued k .zero le_rfl holds.1 (Exact.div_of_concave (holds.inner k).1) holds.cover] with H mU zero glue A _ F R _ _ _
  obtain ⟨h, am, u⟩ := exists_above F b.convex.1 mU
  exact glue F R _ fun x m E s i o => zero x m am u s.1 (by simpa using ⟨o, i⟩)

theorem eventually_glued : ∀ᶠ H in polars P, ∀ ⦃A : Type⦄ [Ring A] ⦃F : Filtration (convex P) d A⦄ ⦃R : Type⦄ [Ring R] [Algebra ℚ R] [BigLength R] ⦃h : Deg H⦄
    ⦃t : (F.axes H).Mod R → ℝ⦄, IsAmple (F.rich H) h → IsConvex (h.1 - b.U) → IsGlued k 0 C (inner k C) (single k H β) t → ∀ K ≥ (1 : ℝ),
      (∀ x ∈ k, IsConvex (h.1 - K • (x.υ ⊔ 0))) → ∀ E, Sits 0 C E → |t E| ≤ 4 ^ Cox.const d 0 * (b.B / K) ^ k.length * size h E := by
  have := b.one_le
  filter_upwards [eventually_single k good holds, eventually_compare k .zero le_rfl holds.1 (Exact.div_of_concave (holds.inner k).1) holds.cover]
    with H norm compare A _ F R _ _ _ h t am u glued K one long
  simpa [Pi.zero_def] using compare 0 am (IsConvex.congr am.nef (by simp)) glued ((b.B / K) ^ k.length) (by positivity) (fun E s on => by
    rw [div_pow, div_mul_eq_mul_div, le_div_iff₀' (by positivity)]; simpa using norm am u s.1 (by simpa) K one long) fun _ _ E _ _ => by
      have := size_nonneg h E; rw [LinearMap.zero_apply, abs_zero]; positivity

end FormsAsCovers.Summit.Far.Scales
