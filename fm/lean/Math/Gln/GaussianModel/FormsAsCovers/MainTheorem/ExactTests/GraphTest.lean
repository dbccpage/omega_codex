import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Statement
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Homogeneity

noncomputable section
namespace FormsAsCovers.Summit.Exact
open Filter Topology FormsAsCovers.Near FormsAsCovers.Tests FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex units)
open MvPolynomial (X rename)
open Real (exp exp_pos)
variable {P Y : Type} {T : Sheaves Y} {z Q C V u υ υ' : Y → ℝ} {f g : ℕ → T.Ob → ℝ} {χ : T.Ob → ℝ} {ζ ξ ζ' ξ' : ℕ → Tests.Poly Y} {a a' e : ℝ}

variable (T z Q u g) in
structure IsGraph (t : T.Ob → ℝ) : Prop where
  additive : T.Additive (T.LiesOn Q) t
  inner {M} : T.LiesOn (Q ⊓ ((3 : ℝ) • z - u)) M → Tendsto (g · M) (hyperfilter ℕ) (𝓝 (t M))
  outer {M} : T.LiesOn (Q ⊓ (u - z)) M → t M = 0

variable (T z Q C V υ ζ ξ a e) in
structure Corrects : Prop where
  nonneg : 0 ≤ a ∧ 0 ≤ e
  norms : ∀ᶠ j in atTop, NormOn T (fun _ => True) (ζ j) a ∧ NormNear T Q Q (ξ j) a ∧ NormNear T Q C (ξ j) (a * e) ∧ NormNear T Q (C ⊓ (V - z - υ) ⊓ (υ - z)) (ζ j) (a * e)
  zero : ∀ ε > 0, ∀ᶠ j in atTop, NormNear T Q (Q ⊓ ((3 : ℝ) • z - υ) ⊓ (υ - z)) (ζ j + ξ j) ε

variable (T z Q C V f g a e) in
structure Glues (U : Set (Y → ℝ)) : Prop where
  norms : ∀ᶠ j in atTop, T.IsTest (fun _ => True) a (f j) ∧ T.IsTest (T.LiesOn Q) a (g j) ∧ T.IsTest (T.LiesOn C) (a * e) (g j - f j) ∧
    ∀ υ ∈ U, T.IsTest (T.LiesOn (C ⊓ (V - z - υ) ⊓ (υ - z))) (a * e) (f j)
  zero : ∀ υ ∈ U, ∀ M, T.LiesOn (Q ⊓ ((3 : ℝ) • z - υ) ⊓ (υ - z)) M → Tendsto (g · M) atTop (𝓝 0)

theorem isTest_of_normOn {θ c} (h : NormOn T (fun _ => True) θ a) (p : 0 ≤ a) (t : T.IsTest (fun _ => True) c χ) : T.IsTest (fun _ => True) (a * c) (T.op θ χ) :=
  ⟨thick_top.additive_op t.1 θ, mul_nonneg p t.2, fun m => h t m⟩

namespace Corrects
variable (h : Corrects T z Q C V υ ζ ξ a e)
include h

theorem tendsto {c} (k : ∀ᶠ j in atTop, (∃ c, T.IsTest (fun _ => True) c (f j)) ∧ T.IsTest (T.LiesOn Q) c (f j)) (M) (on : T.LiesOn (Q ⊓ ((3 : ℝ) • z - υ) ⊓ (υ - z)) M) :
    Tendsto (fun j => T.op (ζ j + ξ j) (f j) M) atTop (𝓝 0) := Metric.tendsto_nhds.2 fun ε p =>
  let ⟨δ, q, lt⟩ := exists_pos_mul_lt p (c * T.mass M)
  ((h.zero δ q).and k).mono fun _ h => by rw [Real.dist_0_eq_abs]; linarith [(h.1 h.2.1.choose_spec h.2.2).le on]

theorem single (t : T.IsTest (fun _ => True) 1 χ) : Glues T z Q C V (fun j => T.op (ζ j) χ) (fun j => T.op (ζ j + ξ j) χ) (2 * a) e {υ} := by
  obtain ⟨pa, pe⟩ := h.nonneg
  have n : T.IsTest (T.LiesOn Q) 1 χ := t.mono (by simp)
  refine ⟨h.norms.mono fun j ⟨w, x, y, z⟩ => ?_, by rintro _ rfl; exact h.tendsto (.of_forall fun _ => ⟨⟨_, t⟩, n⟩)⟩
  replace w := isTest_of_normOn w pa t
  simp only [map_add, LinearMap.add_apply, add_sub_cancel_left, Set.mem_singleton_iff, forall_eq]
  exact ⟨w.of_le (by linarith), ((w.mono (by simp)).add (x t n)).of_le (by linarith), (y t n).of_le (by nlinarith), (z t n).of_le (by nlinarith)⟩

theorem square (k : Corrects T z Q C V υ' ζ' ξ' a' e) (t : T.IsTest (fun _ => True) 1 χ) :
    Glues T z Q C V (fun j => T.op (ζ j * ζ' j) χ) (fun j => T.op ((ζ j + ξ j) * (ζ' j + ξ' j)) χ) (4 * (a * a')) e {υ, υ'} := by
  obtain ⟨pa, pe⟩ := h.nonneg
  have p := mul_nonneg pa k.nonneg.1; have := mul_nonneg p pe
  refine ⟨?_, ?_⟩
  · filter_upwards [h.norms, k.norms, (k.single t).norms] with j ⟨w, x, y, z⟩ ⟨w', x', y', z'⟩ ⟨_, n, _⟩
    obtain ⟨_, s⟩ := thick_top.exists_op t (ζ' j + ξ' j)
    have one := isTest_of_normOn w pa t; have two := isTest_of_normOn w' k.nonneg.1 t; have both := isTest_of_normOn w pa two
    have n₁ : T.IsTest (T.LiesOn Q) _ _ := one.mono (by simp)
    have mul a b : T.op (a * b) χ = T.op a (T.op b χ) := by rw [map_mul]; rfl
    rw [show (ζ j + ξ j) * (ζ' j + ξ' j) = ζ j * ζ' j + (ξ j * (ζ' j + ξ' j) + ξ' j * ζ j) by ring, map_add, LinearMap.add_apply, add_sub_cancel_left, map_add _ (_ * _),
      LinearMap.add_apply, mul, mul, mul]
    refine ⟨both.of_le (by linarith), ((both.mono (by simp)).add ((x s n).add (x' one n₁))).of_le (by linarith), ((y s n).add (y' one n₁)).of_le (by linarith), ?_⟩
    rintro _ (rfl | rfl)
    · exact (z two (two.mono (by simp))).of_le (by linarith)
    rw [← mul, mul_comm (ζ j), mul]; exact (z' one n₁).of_le (by linarith)
  rintro _ (rfl | rfl)
  · simp only [map_mul]; exact h.tendsto ((k.single t).norms.mono fun _ h => ⟨thick_top.exists_op t _, h.2.1⟩)
  simp only [mul_comm (ζ _ + _), map_mul]; exact k.tendsto ((h.single t).norms.mono fun _ h => ⟨thick_top.exists_op t _, h.2.1⟩)

end Corrects

theorem isTest_limit {S} (h : ∀ᶠ j in atTop, T.IsTest S a (f j)) :
    (∀ {M}, S M → Tendsto (f · M) (hyperfilter ℕ) (𝓝 (limUnder (hyperfilter ℕ) (f · M)))) ∧ T.IsTest S a fun M => limUnder (hyperfilter ℕ) (f · M) := by
  replace h := h.filter_mono Nat.hyperfilter_le_atTop
  have lim {M} (m : S M) : Tendsto (f · M) (hyperfilter ℕ) (𝓝 (limUnder (hyperfilter ℕ) (f · M))) := tendsto_nhds_limUnder <|
    (isCompact_Icc.ultrafilter_le_nhds' ((hyperfilter ℕ).map (f · M)) (h.mono fun _ h => abs_le.1 (h.le m))).imp fun _ => And.right
  exact ⟨lim, fun _ _ _ e x y z => tendsto_nhds_unique (lim y) (((lim x).add (lim z)).congr' (h.mono fun _ h => (h.1 e x y z).symm)), h.exists.choose_spec.2,
    fun m => le_of_tendsto (lim m).abs (h.mono fun _ h => h.le m)⟩

variable [Divisors P] [Divisors Y]

section
variable (cQ : IsConvex (-Q)) (cz : IsConvex z) (cu : IsConvex u) (low : Q ≤ z)
include cQ cz cu low

theorem eventually_halves : ∀ᶠ T in (whole Y).rich, ∀ {t a}, 0 ≤ a → T.Additive (T.LiesOn Q) t → (∀ M, T.LiesOn (Q ⊓ ((3 : ℝ) • z - u)) M → |t M| ≤ a * T.mass M) →
    (∀ M, T.LiesOn (Q ⊓ (u - z)) M → |t M| ≤ a * T.mass M) → T.IsTest (T.LiesOn Q) (a * T.cost 1 ^ 2) t := by
  have dz : z ∈ (whole Y).Div := Space.mem_div (Y := whole Y) cz; have du : u ∈ (whole Y).Div := Space.mem_div (Y := whole Y) cu
  refine (Space.eventually_isTest (Y := whole Y) (Z := Q ⊔ 0) ![(3 : ℝ) • z - u, u - z] (Fin.forall_fin_two.2 (by constructor <;> dsimp <;> divisor)) (sup_div (div_of_concave cQ) (zero_mem _))
    le_sup_right ⟨-Q, cQ, fun p => by dsimp; clear * - p; grind⟩ 1 (fun p => by have := low p; rw [Fin.exists_fin_two]; dsimp; grind) le_rfl).mono fun T h t a p add x y => ?_
  rw [liesOn_sup_zero] at h
  exact h t a p add (Fin.forall_fin_two.2 ⟨fun M on => x M (on.mono fun p => by dsimp; grind), fun M on => y M (on.mono fun p => by dsimp; grind)⟩)

theorem eventually_unique : ∀ᶠ T in (whole Y).rich, ∀ {g s t}, IsGraph T z Q u g s → IsGraph T z Q u g t → ∀ M, T.LiesOn Q M → s M = t M :=
  (eventually_halves cQ cz cu low).mono fun T h g s t x y M on => by
    simpa [sub_eq_zero] using (h (t := s - t) le_rfl (fun _ _ _ e a b c => by simp only [Pi.sub_apply, x.1 e a b c, y.1 e a b c]; ring)
      (fun M on => by simp [tendsto_nhds_unique (x.2 on) (y.2 on)]) fun M on => by simp [x.3 on, y.3 on]).le on

theorem eventually_isGraph (cC : IsConvex (-C)) (cV : IsConvex (-V)) (sub : C ≤ Q) {U : Set (Y → ℝ)} [Fintype U] (lines : ∀ υ ∈ U, IsConvex υ ∧ υ ≤ u) (top : ∀ y, ∃ υ ∈ U, υ y = u y) :
    ∀ᶠ T in (whole Y).rich, ∀ {f g a e}, Glues T z Q C V f g a e U → ∃ t, IsGraph T z Q u g t ∧ T.IsTest (T.LiesOn Q) (a * T.cost 1 ^ 2) t ∧
      T.IsTest (T.LiesOn (C ⊓ (V - z - u))) (a * e * T.cost 1 ^ 2) fun M => t M - limUnder (hyperfilter ℕ) (f · M) := by
  have dz : z ∈ (whole Y).Div := Space.mem_div (Y := whole Y) cz; have du : u ∈ (whole Y).Div := Space.mem_div (Y := whole Y) cu; have dQ := div_of_concave cQ
  have concavity : IsConvex (-(C ⊓ (V - z - u))) := (cC.max ((cV.add cz).add cu)).congr fun _ => by dsimp; grind
  have dυ (υ : U) : υ.1 - z ∈ (whole Y).Div := sub_mem (Space.mem_div (Y := whole Y) (lines _ υ.2).1) dz
  filter_upwards [eventually_halves cQ cz cu low, eventually_eff (Y := whole Y) (D := Q ⊓ ((3 : ℝ) • z - u)) (by divisor), eventually_eff (Y := whole Y) (D := Q ⊓ (u - z)) (by divisor),
    Space.eventually_inf (Y := whole Y) (D := Q ⊓ ((3 : ℝ) • z - u)) (D' := u - z) (by divisor) (by divisor),
    eventually_cover (D := Q ⊓ ((3 : ℝ) • z - u) ⊓ (u - z)) _ (by divisor) dυ 1 fun y _ => let ⟨υ, m, e⟩ := top y; ⟨⟨υ, m⟩, by simp [e]⟩,
    Space.eventually_isTest (Y := whole Y) (Z := C ⊓ (V - z - u) ⊔ 0) (fun i : Option U => i.elim ((3 : ℝ) • z - u) (·.1 - z)) (by rintro (_ | i); exacts [by dsimp; divisor, dυ i])
      (sup_div (div_of_concave concavity) (zero_mem _)) le_sup_right ⟨_, concavity, fun p => by dsimp; clear * - p; grind⟩ 1 (fun y => by
        obtain ⟨υ, m, e⟩ := top y
        have := (sub y).trans (low y)
        exact fun p => (le_total (u y) (2 * z y)).elim (fun l => ⟨none, by dsimp at p ⊢; clear * - this p l; grind⟩) fun l => ⟨some ⟨υ, m⟩, by dsimp at p ⊢; clear * - this p l e; grind⟩) le_rfl]
    with T halves e₁ e₂ both cover parts f g a e h
  obtain ⟨lim, test⟩ := isTest_limit (h.norms.mono fun _ h => h.2.1)
  obtain ⟨lim', test'⟩ := isTest_limit (h.norms.mono fun _ => And.left)
  have left {A B M} (on : T.LiesOn (A ⊓ B) M) : T.LiesOn A M := on.mono fun _ _ => min_le_left ..
  obtain ⟨t, add, inner, outer⟩ := T.glue (t' := 0) e₁ e₂ (test.1.mono fun _ on => left (liesOn_sup_zero ▸ on)) (fun _ => by simp) fun M x y =>
    cover _ (test.1.mono fun _ on => left (left on)) (fun υ N on => tendsto_nhds_unique (lim (left (left (left on)))) ((h.zero _ υ.2 N (on.mono fun p _ => by
      have := (lines _ υ.2).2 p; dsimp; clear * - this; grind)).mono_left Nat.hyperfilter_le_atTop)) M
      (both M (liesOn_sup_zero ▸ x) ((liesOn_sup_zero ▸ y).mono fun _ _ => min_le_right ..))
  rw [liesOn_sup_zero] at inner outer
  replace add : T.Additive (T.LiesOn Q) t := add.mono fun _ on => on.mono fun p _ => by have := low p; dsimp; clear * - this; grind
  refine ⟨t, ⟨add, fun on => inner _ on ▸ lim (left on), outer _⟩, halves test.2 add (fun M on => inner M on ▸ test.le (left on)) fun M on => by
    simpa [outer M on] using mul_nonneg test.2 (T.mass_nonneg M), ?_⟩
  rw [liesOn_sup_zero] at parts
  have inQ {M} (on : T.LiesOn (C ⊓ (V - z - u)) M) : T.LiesOn Q M := (left on).mono fun p _ => sub p
  refine parts _ _ h.norms.exists.choose_spec.2.2.1.2 (fun _ _ _ e x y z => by simp only [add e (inQ x) (inQ y) (inQ z), test'.1 e trivial trivial trivial]; ring) ?_
  rintro (_ | ⟨υ, m⟩) M on
  · have inC := liesOn_sup_zero ▸ left on
    rw [inner M (on.mono fun p => by have := sub p; dsimp; clear * - this; grind)]
    exact le_of_tendsto ((lim (inQ inC)).sub (lim' trivial)).abs (Nat.hyperfilter_le_atTop (h.norms.mono fun _ h => h.2.2.1.le (left inC)))
  rw [outer M (on.mono fun p => by have := And.intro (sub p) ((lines _ m).2 p); dsimp; clear * - this; grind), Pi.zero_apply, zero_sub, abs_neg]
  exact le_of_tendsto (lim' trivial).abs (Nat.hyperfilter_le_atTop (h.norms.mono fun _ h => (h.2.2.2 υ m).le (on.mono fun p => by have := (lines _ m).2 p; dsimp; clear * - this; grind)))

end

structure IsStrip (z V : Y → ℝ) (graph : Y → ℂ) (β : ℂ) (w : ℝ) (l : ℕ) (Q : Y → ℝ) : Prop where
  nonneg : 0 ≤ w
  concave : IsConvex (-Q)
  le : Q ≤ z
  on {y} : 0 < Q y → ‖graph y - β‖ ≤ w ∧ l * z y < V y

theorem Class.HasGraphs.corrects {ζ : Class P} {n} [Grand.HasField n] {pr : P → Graph.Pair n} {z V graph H Z κ m t B₀}
    (h : ζ.HasGraphs pr z V graph H Z κ m) (deep : ζ.IsDeep z V t H Z κ m) (exact : ζ.IsExact V H Z κ m B₀)
    (unit : ∃ a ∈ units P, a ⊔ 0 = z) (cV : IsConvex (-V)) :
    ∃ B > 0, ∀ β : ℂ, ‖β‖ ∈ Set.Icc 4⁻¹ 4 → ∃ ξ : ℕ → Tests.Poly (P × ℝ), ∀ {w l Q}, IsStrip z V graph β w l Q → B * (w + exp (-l / 4)) ≤ 1 →
      IsSteady pr Q ({x | ‖graph x.1 - β‖ ≤ w ∧ l * z x.1 < V x.1} ∩ {x | x.2 < 3 * z x.1}) (ζ.line V + ξ) (H + Z) κ (m + 1) ∧
      ∀ (Y : Type) [Divisors Y] (σ : Y → P × ℝ), Pulls σ → letI ρ y := (σ y).1; ∀ {w' l' C}, IsStrip (z ∘ ρ) (V ∘ ρ) (graph ∘ ρ) β w' l' C → C ≤ Q ∘ ρ → w' ≤ w → l ≤ l' →
        ∀ᶠ T in (whole Y).rich, Fit κ T → ∀ R ≥ (1 : ℝ), R • T.H - H ∘ σ ∈ T.Nef → ∀ N ≥ (1 : ℝ), T.H - N • Z ∘ σ ∈ T.Nef →
          Corrects T (z ∘ ρ) (Q ∘ ρ) C (V ∘ ρ) (σ · |>.2) (fun j => rename (· ∘ σ) (ζ.line V j)) (fun j => rename (· ∘ σ) (ξ j)) (B * R ^ (m + 1) / N) (w' + exp (-l' / 4)) := by
  obtain ⟨⟨B₁, p₁, h⟩, B₂, flat⟩ := And.intro h deep.flat
  obtain ⟨B, l₀, l₁, l₂, one⟩ := ((eventually_ge_atTop B₀).and ((eventually_gt_atTop B₁).and ((eventually_gt_atTop B₂).and (eventually_gt_atTop 1)))).exists
  obtain ⟨a, unit, rfl⟩ := unit
  refine ⟨B, by positivity, fun β i => (h β i).imp fun ξ h w l Q wide small => ?_⟩
  have pw := wide.nonneg
  have low : IsLow (a ⊔ 0) V Q := ⟨div_of_concave wide.concave, fun p q => ⟨wide.le p, (mul_nonneg l.cast_nonneg (le_max_right ..)).trans_lt (wide.on q).2⟩⟩
  replace small : B₁ * (w + exp (-l / 4)) ≤ 1 := by grw [l₁, small]
  refine ⟨(h Q low w pw l small).2.2.2.1, fun Y _ σ s w' l' C strip sub lw ll => ?_⟩
  have pw' := strip.nonneg
  have f := Pulls.fst.comp s; have cz := f ((IsConvex.of_unit unit).max .zero)
  have up := s (.of_unit Infinity.True.unit_snd); have dn := s (.of_unit (neg_mem Infinity.True.unit_snd))
  filter_upwards [exact Y σ s, (h Q low w pw l small).1 Y σ s (fun y => Q (σ y).1) (f wide.concave) fun _ p => ⟨le_rfl, wide.on p⟩,
    (h Q low w' pw' l' (le_trans (by gcongr) small)).1 Y σ s C strip.concave fun y p => ⟨sub y, strip.on p⟩,
    flat Q low l' Y σ s (fun y => min (min (C y) (V (σ y).1 - max (a (σ y).1) 0 - (σ y).2)) ((σ y).2 - max (a (σ y).1) 0))
      (((strip.concave.max (((f cV).add cz).add up)).max (cz.add dn)).congr fun _ => by dsimp; simp only [← max_neg_neg]; ring_nf) fun y p => by
        simp only [lt_min_iff] at p; exact ⟨min_le_of_left_le (min_le_of_left_le (sub y)), lt_min (lt_min p.2 p.1.2) (sub_pos.2 (strip.on p.1.1).2)⟩,
    (h Q low w pw l small).2.1 Y σ s (fun y => min (min (Q (σ y).1) (3 * a (σ y).1 - (σ y).2)) ((σ y).2 - max (a (σ y).1) 0))
      ((((f wide.concave).max (((f (.of_unit (neg_mem unit))).const_mul zero_le_three).add up)).max (cz.add dn)).congr fun _ => by dsimp; simp only [← max_neg_neg]; ring_nf)
      fun y p => by
        simp only [lt_min_iff, sub_pos] at p; exact ⟨min_le_of_left_le (min_le_left ..), wide.on p.1.1, p.2, p.1.2.trans_le (by gcongr; exact le_max_left ..)⟩]
    with T exact near close flat zero fit R big x N large y
  have slack {C a b} {θ : ℕ → Tests.Poly Y} (h : ∀ ε > 0, ∀ᶠ j : ℕ in atTop, NormNear T C C (θ j) (R ^ (m + 1) * (a / N + 0) + ε)) (lt : a * R ^ (m + 1) / N < b)
      (le : ∀ y, C y ≤ Q (σ y).1) :
      ∀ᶠ j in atTop, NormNear T (fun y => Q (σ y).1) C (θ j) b :=
    (h _ (sub_pos.2 lt)).mono fun _ h _ _ _ t n => (h t (n.mono fun _ on => Objects.LiesOn.mono on fun y _ => le y)).of_le (le_of_eq (by ring))
  refine ⟨⟨by positivity, by positivity⟩, ?_, fun ε p => (slack (zero fit R big x N large y) (b := ε) (by simpa) fun _ => min_le_of_left_le (min_le_left ..)).mono fun _ h _ _ _ t n => by
      rw [← map_add]
      refine (h t n).mono fun M on => Objects.LiesOn.mono on fun y p => ?_
      have : 0 < max (a (σ y).1) 0 := (lt_min_iff.1 (lt_min_iff.1 p).1).1.trans_le (wide.le _)
      dsimp; rw [max_eq_left (show 0 < a (σ y).1 by simpa using this).le]⟩
  refine (Eventually.mono (exact fit R big x N large y) fun j h => ?_).and ((slack (near fit R big x N large y) (by gcongr; linarith) fun _ => le_rfl).and
    ((slack (close fit R big x N large y) ?_ sub).and (slack (flat fit R big x N large y) ?_ fun y => min_le_of_left_le (min_le_of_left_le (sub y)))))
  · rw [line, ← pull_poly, pull_pull]; exact h.mono (by gcongr)
  · rw [mul_right_comm, mul_div_right_comm]; gcongr
  grw [← pw', zero_add, mul_right_comm, mul_div_right_comm]; gcongr

end FormsAsCovers.Summit.Exact
