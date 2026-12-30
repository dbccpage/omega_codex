import Gln.GaussianModel.FormsAsCovers.FormsAtInfinity.CuspFormClass.Defs

namespace FormsAsCovers.Infinity.True

open Tests Sheaves Filter Topology FormsAsCovers.Infinity.Norm Setup Near.Arch
open MvPolynomial (X)
open Thom (dyCovector)

noncomputable section

variable {P : Type} {Y : Space P} {n m N : ℕ} {F : Setup Y} {Z : Y.Convex} {l : Filter P} {u v : P → ℝ} {ζ ξ : Tests.Poly P} {c R σ ε : ℝ}

variable (F Z N) in
abbrev long : Setup Y := { F with H := F.H + (N + 1 : ℝ) • Z.1, dom := F.dom.mono (by rw [add_sub_cancel_left]; exact Y.Convex.smul_mem (by positivity) Z.2) }

theorem dom_long (h : F.Dom R u) (p : 0 ≤ R) : (long N F Z).Dom R u :=
  Space.Dominates.mono h (by rw [← smul_sub]; exact Y.Convex.smul_mem p (by simpa using Y.Convex.smul_mem (by positivity : (0 : ℝ) ≤ N + 1) Z.2))

theorem tame_long (h : u ∈ F.Tame) : u ∈ (long N F Z).Tame := h.imp fun _ h => ⟨h.1, dom_long h.2 h.1⟩

theorem polys_long (h : ζ ∈ F.polys) : ζ ∈ (long N F Z).polys := MvPolynomial.supported_mono (fun _ => tame_long) h

theorem theories_long : (long N F Z).theories ≤ F.theories := le_inf inf_le_left <| le_principal_iff.2 <| by
  filter_upwards [(long N F Z).fits, (long N F Z).rich (Space.eventually_nef (Y.Convex.smul_mem (by positivity : (0 : ℝ) ≤ N + 1) Z.2))] with T f nef
  exact ⟨f.dim, by convert add_mem f.nef nef using 1; dsimp; abel, f.thick⟩

theorem norm_long (h : ζ ∈ F.polys) : ‖(long N F Z).cls l ζ‖ ≤ ‖F.cls l ζ‖ := le_of_forall_gt_imp_ge_of_dense fun _ lt =>
  let ⟨_, m, b⟩ := exists_of_norm h lt; norm_cls_le (polys_long h) m ⟨b.1, fun D d le => theories_long (b.2 D d le)⟩

theorem cls_long (h : ζ ∈ F.polys) (k : ξ ∈ F.polys) (e : F.cls l ζ = F.cls l ξ) : (long N F Z).cls l ζ = (long N F Z).cls l ξ := by
  simpa [e, sub_eq_zero] using norm_long (N := N) (Z := Z) (l := l) (sub_mem h k)

theorem bounded_long (h : Bounded F ζ c) : Bounded (long N F Z) ζ c := ⟨polys_long h.1, h.2, theories_long h.3⟩

variable (F Z) in
theorem exists_scale_free_class_norm_bound : ∃ K > 0, ∀ N l, ∀ u ∈ F.Tame, ∀ c > (0 : ℝ), F.Semi l (c • Z.1 + u) → F.Semi l (c • Z.1 - u) →
    ‖(long N F Z).cls l (X u)‖ ≤ c * K / (N + 1) := by
  have r := F.one_le
  obtain ⟨K, k, h⟩ := exists_aeval_le (P := P) ((1 - .X) * (exists_logPoly (2 * F.C)).choose.comp (1 - .X)) (a := (2 * F.R) ^ F.C) (by positivity)
  refine ⟨K + 1, by positivity, fun N l u tame c pc a b => ?_⟩
  have key {S} : ∀ u ∈ Y.Div, Y.ConvexOn S ((long N F Z).H + u) → Y.ConvexOn S ((long N F Z).H - u) → (long N F Z).Bound S (X u) K := by
    refine fun u d ⟨v, mv, ev⟩ ⟨w, mw, ew⟩ => ⟨k, fun D e l => ?_⟩
    have dH := Space.mem_div (long N F Z).convex
    filter_upwards [fits _, rich _ (Space.eventually_div d), rich _ (Space.eventually_nef mv), rich _ (Space.eventually_nef mw),
      rich _ (Space.eventually_twist e (neg_mem d) (sub_mem (Space.mem_div mw) dH) fun p m => by simp [← ew (l p m).2]),
      rich _ (Space.eventually_twist e (neg_mem d) (sub_mem dH (Space.mem_div mv)) fun p m => by simp [← ev (l p m).2])]
      with T f d nv nw p q b χ t
    have dim : T.C = F.C := f.dim
    have := h T (T.LiesOn D) (T.shift (-u)) (fun b χ t => ⟨(thick_liesOn D).additive_act t.1 _, by have := t.2; positivity, fun {M} m => by
      rw [act_shift (neg_mem d), mul_comm _ b, mul_assoc, ← dim, p M m]
      exact (t.le ((thick_liesOn D).twist _ m)).trans (mul_le_mul_of_nonneg_left (T.mass_twist r
        (by convert add_mem f.nef nw using 1; dsimp; abel) (by convert add_mem f.nef nv using 1; dsimp; abel) ((p M m).symm.trans (q M m))) t.2)⟩) b χ t
    rw [op_X, log, todd, congrArg (fun C => (exists_logPoly (2 * C)).choose) dim]
    simpa only [map_mul, map_sub, map_one, Polynomial.aeval_X, Polynomial.aeval_comp] using this
  have pos : 0 < (N + 1) / c := by positivity
  obtain ⟨S, s, a⟩ := a.smul pos.le 1 one_pos
  obtain ⟨S', s', b⟩ := b.smul pos.le 1 one_pos
  have t := tame_long (N := N) (Z := Z) (F.Tame.smul_mem ((N + 1) / c) tame)
  have := norm_cls_le (X_mem t) (inter_mem s s') (key _ (tame_div t) (on_congr (a.mono Set.inter_subset_left) fun _ _ => by simp; field_simp; ring)
    (on_congr (b.mono Set.inter_subset_right) fun _ _ => by simp; field_simp; ring))
  rw [Setup.cls_smul (tame_long tame), norm_smul, Real.norm_of_nonneg pos.le] at this
  grw [← this, ← le_add_of_nonneg_right (a := _ * ‖(long N F Z).cls l (X u)‖) zero_le_one]; apply le_of_eq; field_simp

variable (F Z) in
def largeScaleNormConstant : ℝ := (exists_scale_free_class_norm_bound F Z).choose

theorem large_scale_norm_const_pos : 0 < largeScaleNormConstant F Z := (exists_scale_free_class_norm_bound F Z).choose_spec.1

theorem semi_add (h : F.Semi l u) (k : F.Semi l v) : F.Semi l (u + v) := fun ε p => add_halves ε ▸ (h _ (half_pos p)).add (k _ (half_pos p))

theorem semi_of_convex (h : u ∈ Y.Convex) : F.Semi l u := fun _ p => ⟨_, univ_mem, on_of_mem (add_mem (Y.Convex.smul_mem p.le F.convex) h)⟩

variable (N F Z l) in
def coLong : F.coords →ₗ[ℝ] (long N F Z).Local l where
  toFun f := (long N F Z).cls l (X (F.z * f.1))
  map_add' f g := by rw [← Setup.cls_add (tame_long f.2.one) (tame_long g.2.one), ← mul_add]; rfl
  map_smul' c f := by rw [← Setup.cls_smul (tame_long f.2.one), ← mul_smul_comm]; rfl

variable {a b g : F.coords}

theorem tendsto_centre (h : Tendsto a.1 l (𝓝 c)) : Tendsto (a - c • 1).1 l (𝓝 0) := (tendsto_sub_nhds_zero_iff.2 h).congr (by simp)

theorem coLong_apply : (long N F Z).cls l (X (F.z * a.1)) = coLong N F Z l a := rfl

theorem coLong_zero (h : F.co l a = 0) : coLong N F Z l a = 0 := (cls_long (X_mem a.2.one) (zero_mem _) (h.trans (map_zero _).symm)).trans (map_zero _)

theorem norm_coLong_mul (ta : Tendsto a.1 l (𝓝 0)) (tb : Tendsto b.1 l (𝓝 0)) (pR : 0 < R) (pσ : 0 < σ) (sa : F.Semi l (R ^ 2 • Z.1 - F.z * a.1 ^ 2))
    (sb : F.Semi l (σ ^ 2 • Z.1 - F.z * b.1 ^ 2)) : ‖coLong N F Z l (a * b)‖ ≤ R * σ * largeScaleNormConstant F Z / (N + 1) := by
  have key (e : ℝ) := (semi_add (semi_sq (l := l) (f := σ • a + (e * R) • b) (by simpa using! (ta.const_mul σ).add (tb.const_mul (e * R))))
    (semi_add (sa.smul (sq_nonneg σ)) (sb.smul (sq_nonneg R)))).smul (c := (2 * R * σ)⁻¹) (by positivity)
  exact (exists_scale_free_class_norm_bound F Z).choose_spec.2 N l _ (a * b).2.one _ (mul_pos pR pσ) ((key 1).congr (.of_forall fun _ => by simp; field_simp; ring))
    ((key (-1)).congr (.of_forall fun _ => by simp; field_simp; ring))

theorem co_cubic (ta : Tendsto a.1 l (𝓝 0)) (tb : Tendsto b.1 l (𝓝 0)) : F.co l (a * (b * b)) = 0 := by
  have cube {f : F.coords} (t : Tendsto f.1 l (𝓝 0)) : F.co l (f * f * f) = 0 := by
    simpa using co_comp (g := f * f * f) t ((twice_id.mul twice_id).mul twice_id) fun _ => rfl
  rw [show a * (b * b) = (6⁻¹ : ℝ) • ((a + b) * (a + b) * (a + b) + (a - b) * (a - b) * (a - b) - (2 : ℝ) • (a * a * a)) by ext; simp; ring,
    map_smul, map_sub, map_add, map_smul, cube ta, cube (f := a + b) (by simpa using! ta.add tb), cube (f := a - b) (by simpa using! ta.sub tb)]
  simp

variable (Z) in
structure OnBase (g : F.coords) (R : ℝ) : Prop extends Sized g R where
  fibre : Y.Dominates Z.1 F.z
  first : Y.Dominates (R • Z.1) (F.z * g.1)
  second : Y.Dominates (R ^ 2 • Z.1) (F.z * g.1 ^ 2)

variable {A : Norm.Atlas n F.toFibre} {x : Point n} {U : Ultrafilter P} {G : List (Term F m)}

def frozen (U : Ultrafilter P) (G : List (Term F m)) : Tests.Poly P := (G.map fun a => value U a.f • ∏ i, X (a.u i).1).sum

theorem frozen_mem : frozen U G ∈ F.polys :=
  list_sum_mem (List.forall_mem_map.2 fun _ _ => F.polys.smul_mem (prod_mem fun _ _ => X_mem (Subtype.prop _)) _)

theorem hasForm_smul {Θ w} (h : HasForm A x m Θ w) (r : ℝ) : HasForm A x m (r • Θ) ((r : ℂ) • w) := by
  induction h with
  | zero => simpa using .zero
  | term c u k reads => simpa only [Complex.re_ofReal_mul, mul_smul] using HasForm.term (r * c) u k reads
  | add _ _ a b => simpa only [smul_add] using a.add b

theorem hasForm_sub {Θ Θ' w w'} (h : HasForm A x m Θ w) (k : HasForm A x m Θ' w') : HasForm A x m (Θ - Θ') (w - w') := by
  simpa [sub_eq_add_neg] using h.add (hasForm_smul k (-1))

variable (conv : A.Converges U x) (mem : x ∈ A.Ω) (on : ∀ᶠ p in U, 0 < F.z p)
include conv mem

theorem tendsto_of_around (h : Fn n) (e : Around A x fun p y => u p = h.1 y) : Tendsto u (F.near F.z U) (𝓝 (h.1 x)) :=
  let ⟨_, leaf, _, _, equal⟩ := exists_leaf conv mem; (leaf.tendsto h).congr' (equal h e).symm

theorem above_of_over {f : P → Point n → ℝ} (o : F.Over A.At x c f) (e : Around A x fun p y => u p = f p y) : F.Above (F.near F.z U) c u := by
  obtain ⟨N, o, s, cov, k⟩ := o
  obtain ⟨E, i, le⟩ := (U.eventually_exists_mem_iff s.finite_toSet).1 ((conv N o).mono fun p ⟨y, a, b⟩ => cov p y a b)
  obtain ⟨d, v, cv, eq⟩ := k E i
  exact ⟨_, (Around.near (A := A) (Q := fun p => 0 < E p → c * F.H p + u p = v p)
    ((Eventually.and e o).mono fun y h p a q => by rw [eq p y h.2 a q, h.1 p a]) conv mem).and (q := (0 < E ·)) ⟨E, d, le, fun _ _ _ => id⟩, v, cv, fun p h => h.1 h.2⟩

include on

theorem hasForm_frozen {w} (h : A.Presents x G w) : HasForm A x m (frozen U G) (w x) := by
  have val {f : F.coords} (h : Fn n) (e : Around A x fun p y => f.1 p = h.1 y) : value U f = h.1 x :=
    tendsto_nhds_unique ((tendsto_value U f).mono_left (le_near on)) ((tendsto_of_around conv mem h e).mono_left (le_near on))
  unfold frozen
  induction h with
  | zero h => rw [List.sum_eq_zero (List.forall_mem_map.2 fun a m => by simp [val 0 (h a m)])]; exact .zero
  | @term a c h k e r => simpa [val (c.re • h) e, monomial, cx, ← smul_smul] using HasForm.term (c * h.1 x) a.u k r
  | add _ _ a b => simpa using a.add b
  | congr _ e a => exact e.self_of_nhds ▸ a

theorem OnBase.exists_part (h : OnBase Z g R) (pσ : 0 < σ) (one : σ ≤ 1) {β : Fn n} (flat : hessianLinearMap x β = 0)
    (narrow : ∀ ε > 0, F.Over A.At x ε fun p y => σ ^ 2 * Z.1 p - F.z p * (β.1 y - β.1 x) ^ 2) :
    ∃ b : F.coords, (Around A x fun p y => b.1 p = β.1 y - β.1 x) ∧ ‖coLong N F Z (F.near F.z U) (g * b)‖ ≤ 2 * R * σ * largeScaleNormConstant F Z / (N + 1) ∧
      ‖coLong N F Z (F.near F.z U) (g * (b * b))‖ ≤ 2 * R * σ * largeScaleNormConstant F Z / (N + 1) := by
  obtain ⟨b₀, e₀⟩ := exists_coord mem β
  have tb : Tendsto (b₀ - β.1 x • 1).1 (F.near F.z U) (𝓝 0) := tendsto_centre (tendsto_of_around conv mem β e₀)
  have e : Around A x fun p y => (b₀ - β.1 x • 1).1 p = β.1 y - β.1 x := e₀.mono fun y e p a => by simp [e p a]
  have null : F.co (F.near F.z U) (b₀ - β.1 x • 1) = 0 := by
    obtain ⟨pt, leaf, -, -, equal⟩ := exists_leaf conv mem
    simpa using! ((leaf.flat_of flat).congr (EventuallyEq.rfl.mul (equal β e₀))).cls b₀.2.one
  generalize b₀ - β.1 x • 1 = b at *
  have sb : F.Semi (F.near F.z U) (σ ^ 2 • Z.1 - F.z * b.1 ^ 2) := fun ε p => above_of_over conv mem (narrow ε p) (e.mono fun y e p a => by simp [e p a])
  have le : |value U g| ≤ R := le_of_tendsto' ((tendsto_value U g).mono_left (le_near on)).abs h.le
  have ta : Tendsto (g - value U g • 1).1 (F.near F.z U) (𝓝 0) := tendsto_centre (tendsto_value U g)
  have pR := h.pos; have := large_scale_norm_const_pos (F := F) (Z := Z)
  have split (f : F.coords) : g * f = (g - value U g • 1) * f + value U g • f := by simp [sub_mul]
  refine ⟨b, e, ?_, ?_⟩ <;> rw [split, map_add, map_smul]
  · rw [coLong_zero null, smul_zero, add_zero]
    refine norm_coLong_mul ta tb (by positivity) pσ (semi_of_convex ?_) sb
    convert add_mem (add_mem h.second.2 (h.first.smul (c := 2 * value U g) (a := 2 * R) (by simpa)).1)
      (h.fibre.smul (c := value U g ^ 2) (a := R ^ 2) (by grw [abs_pow, le])).2 using 1
    ext; simp; ring
  · grw [coLong_zero (co_cubic ta tb), zero_add, norm_smul, norm_coLong_mul tb tb pσ pσ sb sb, Real.norm_eq_abs, le, ← mul_div_assoc, ← mul_assoc]
    gcongr ?_ * _ / _; nlinarith [mul_pos pR pσ]

omit conv mem on in
variable (m F Z) in
theorem exists_rest : ∃ C > 0, ∀ {A : Norm.Atlas n F.toFibre} {U : Ultrafilter P} {x}, A.Converges U x → x ∈ A.Ω → (∀ᶠ p in U, 0 < F.z p) →
    ∀ {g R σ}, OnBase Z g R → 0 < σ → σ ≤ 1 → ‖detAt x‖ ≤ 3 → ‖detAt x‖⁻¹ ≤ 3 →
    (∀ β ∈ ({reDet, imDet} : Set (Fn n)), ∀ ε > 0, F.Over A.At x ε fun p y => σ ^ 2 * Z.1 p - F.z p * (β.1 y - β.1 x) ^ 2) →
    ∀ {G : List (Term F (m + 1))} {w} {ω : Jet n} {ε c} {a : Fin 3 → _}, A.Presents x G w → A.JetLE x (m + 1) (ω - jet w x) ε →
    ω.2 = (by₁ (dyCovector true x) (a 0), by₁ (dyCovector false x) (a 1), by₁ (dyCovector true x) (by₁ (dyCovector false x) (a 2))) → (∀ i, Size (A.short x) (2 * (m + 1)) (a i) c) →
    ∀ N, ‖(long N F Z).cls (F.near F.z U) (poly g G - X (F.z * g.1) * frozen U G)‖ ≤ C * R * (σ * c / (N + 1) + ε) := by
  have := large_scale_norm_const_pos (F := F) (Z := Z); have := rate_pos (F := F); have := F.K_pos
  refine ⟨672 * largeScaleNormConstant F Z * rate F ^ (m + 1) + (F.K * rate F ^ (m + 1) + 3 * rate F ^ (m + 2)), by positivity, ?_⟩
  intro A U x conv mem on g R σ h pσ one up low narrow G w ω ε c a present close factor size N
  have ne := (A.ne mem).2.2; have := h.pos; have := (size 0).nonneg; have := close.1.nonneg
  obtain ⟨b₀, e₀, l₀, s₀⟩ := h.exists_part (N := N) conv mem on pσ one (β := reDet)
    (linear_det ne 2⁻¹ 2⁻¹ (funext fun y => by simp [cx, reDet, Complex.re_eq_add_conj]; ring)).2.2 (narrow _ (.inl rfl))
  obtain ⟨b₁, e₁, l₁, s₁⟩ := h.exists_part (N := N) conv mem on pσ one (β := imDet)
    (linear_det ne (2 * Complex.I)⁻¹ (-(2 * Complex.I)⁻¹) (funext fun y => by simp only [cx, imDet, Complex.im_eq_sub_conj]; ring)).2.2 (narrow _ (.inr rfl))
  obtain ⟨v, sv, sum⟩ := exists_base ne low size
  choose Q form using fun k => exists_form mem (sv k)
  obtain ⟨Λ, norm, prod, eq⟩ := h.exists_linear conv mem on m
  have flat {Θ v} (h : HasForm A x (m + 1) Θ v) := prod (f := 1) (h := 1) h (.of_forall fun _ _ _ => rfl)
  simp only [one_times, mul_one] at flat
  let f : Fin 3 → F.coords := ![b₀, b₁, (2 * reDet.1 x) • b₀ + (2 * imDet.1 x) • b₁ + b₀ * b₀ + b₁ * b₁]
  have term (k) : Λ (0, (times x (baseFn k) (v k)).2) = F.co (F.near F.z U) (g * f k) * F.cls (F.near F.z U) (Q k) := by
    have := prod (f := f k + (baseFn k).1 x • 1) (h := baseFn k) (form k) ((Eventually.and e₀ e₁).mono fun y e p a => by
      fin_cases k <;> simp [f, baseFn, e.1 p a, e.2 p a]; ring)
    rw [mul_add, map_add, add_mul, mul_smul_comm, mul_one, map_smul, smul_mul_assoc, ← flat (form k), ← Λ.map_smul, ← sub_eq_iff_eq_add, ← Λ.map_sub] at this
    exact (congrArg Λ (Prod.ext (sub_self _).symm (by simp))).trans this
  have small (k) : ‖coLong N F Z (F.near F.z U) (g * f k)‖ ≤ ![1, 1, 14] k * (2 * R * σ * largeScaleNormConstant F Z / (N + 1)) := by
    fin_cases k
    · simpa [f] using l₀
    · simpa [f] using l₁
    change ‖coLong N F Z _ (g * (_ + _ + _ + _))‖ ≤ 14 * _
    simp only [mul_add, mul_smul_comm, map_add, map_smul]
    grw [norm_add_le, norm_add_le, norm_add_le, norm_smul, norm_smul, l₀, l₁, s₀, s₁, norm_mul, norm_mul,
      show ‖reDet.1 x‖ ≤ 3 from (Complex.abs_re_le_norm _).trans up, show ‖imDet.1 x‖ ≤ 3 from (Complex.abs_im_le_norm _).trans up]
    simp only [Real.norm_ofNat]; linarith
  have mQ : ∑ k, X (F.z * (g * f k).1) * Q k ∈ F.polys := sum_mem fun k _ => mul_mem (X_mem (g * f k).2.one) (form k).mem
  have error := (norm_long (N := N) (Z := Z) (l := F.near F.z U) (sub_mem (sub_mem (poly_mem g G) (mul_mem (X_mem g.2.one) (frozen_mem (U := U) (G := G)))) mQ)).trans <|
    (norm_neg _).symm.trans_le <| (congrArg _ (by
      simp only [map_sub (F.cls _), map_sum, map_mul (F.cls _), co_apply, ← term, eq present, ← flat (hasForm_frozen conv mem on present)]
      rw [← map_sum, ← Λ.map_sub, ← Λ.map_sub, ← Λ.map_neg]
      exact congrArg Λ (Prod.ext (by simp [Prod.fst_sum, jet]) (by simp [Prod.snd_sum, sum, factor])))).trans_le
    (norm (0, (ω - jet w x).2) ε ⟨Size.zero.of_le ‹_›, close.2, close.3, close.4⟩)
  have main := norm_sum_le_of_le Finset.univ fun k _ => norm_mul_le_of_le (small k) ((norm_long (form k).mem).trans ((form k).norm_le conv mem on (sv k)))
  simp only [← coLong_apply, ← map_mul, ← map_sum] at main
  have := norm_add_le_of_le error main
  rw [← map_add, sub_add_cancel, Fin.sum_univ_three] at this
  refine this.trans (le_of_sub_nonneg (le_of_le_of_eq (b := 672 * largeScaleNormConstant F Z * rate F ^ (m + 1) * R * ε +
    (F.K * rate F ^ (m + 1) + 3 * rate F ^ (m + 2)) * R * (σ * c / (N + 1))) (by positivity) ?_))
  simp; ring

end

end FormsAsCovers.Infinity.True
