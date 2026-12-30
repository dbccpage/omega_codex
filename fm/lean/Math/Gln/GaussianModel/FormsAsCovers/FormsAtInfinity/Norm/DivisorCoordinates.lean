import Gln.GaussianModel.FormsAsCovers.SheafTests.Defs
import Mathlib.Analysis.Calculus.MeanValue

noncomputable section

namespace FormsAsCovers.Infinity.Norm

open Tests Filter Topology Set

variable {P : Type}

structure Fibre (Y : Space P) where
  z : P → ℝ
  H : P → ℝ
  nonneg : 0 ≤ z
  dom : Y.Dominates H z
  unit : ∃ A, A ∈ Y.Convex ∧ -A ∈ Y.Convex ∧ A ⊔ 0 = z
  closed {u : P → ℝ} : (∀ δ > 0, ∃ v ∈ Y.Convex, ∀ p, |u p - v p| ≤ δ * z p) → u ∈ Y.Convex

section
variable {Y : Space P} {S S' : Set P} {u v : P → ℝ} {c : ℝ}

theorem on_of_mem (h : u ∈ Y.Convex) : Y.ConvexOn S u := ⟨u, h, fun _ _ => rfl⟩
theorem on_congr (h : Y.ConvexOn S u) (e : ∀ p ∈ S, v p = u p) : Y.ConvexOn S v :=
  let ⟨w, m, k⟩ := h; ⟨w, m, fun p s => (e p s).trans (k s)⟩
theorem on_mono (h : Y.ConvexOn S u) (l : S' ⊆ S) : Y.ConvexOn S' u := let ⟨w, m, k⟩ := h; ⟨w, m, k.mono l⟩
theorem on_add (h : Y.ConvexOn S u) (k : Y.ConvexOn S v) : Y.ConvexOn S (u + v) :=
  let ⟨a, m, e⟩ := h; let ⟨b, n, f⟩ := k; ⟨a + b, add_mem m n, fun _ s => congrArg₂ (· + ·) (e s) (f s)⟩
theorem on_smul (h : Y.ConvexOn S u) (p : 0 ≤ c) : Y.ConvexOn S (c • u) :=
  let ⟨a, m, e⟩ := h; ⟨c • a, Y.Convex.smul_mem p m, fun _ s => congrArg (c * ·) (e s)⟩
theorem mem_of_on (h : Y.ConvexOn univ u) : u ∈ Y.Convex := let ⟨_, m, e⟩ := h; (eqOn_univ _ _).1 e ▸ m
theorem mem_congr (h : u ∈ Y.Convex) (e : ∀ p, v p = u p) : v ∈ Y.Convex := funext e ▸ h

end

structure Twice (φ φ' φ'' : ℝ → ℝ) : Prop where
  first (x) : HasDerivAt φ (φ' x) x
  second (x) : HasDerivAt φ' (φ'' x) x
  cont : Continuous φ''

namespace Twice

variable {φ φ' φ'' ψ ψ' ψ'' : ℝ → ℝ} (h : Twice φ φ' φ'')
include h

theorem size : Continuous fun x => max |φ x| (max |φ' x| |φ'' x|) :=
  (continuous_iff_continuousAt.2 fun x => (h.first x).continuousAt).abs.max
    ((continuous_iff_continuousAt.2 fun x => (h.second x).continuousAt).abs.max h.cont.abs)

theorem taylor {a b c : ℝ} (l : ∀ x ∈ uIcc a b, |φ'' x| ≤ c) : |φ b - φ a - φ' a * (b - a)| ≤ c * (b - a) ^ 2 := by
  have p : 0 ≤ c := (abs_nonneg _).trans (l a left_mem_uIcc)
  have k (x) (m : x ∈ uIcc a b) : ‖φ' x - φ' a * 1‖ ≤ c * |b - a| := by
    rw [mul_one]
    exact ((convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le (fun x _ => (h.second x).hasDerivWithinAt) l
      left_mem_uIcc m).trans (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc m) p)
  have := (convex_uIcc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => ((h.first x).sub ((hasDerivAt_id x).const_mul (φ' a))).hasDerivWithinAt) k left_mem_uIcc right_mem_uIcc
  simp only [Real.norm_eq_abs, Pi.sub_apply, id, mul_assoc, abs_mul_abs_self] at this
  rw [sq]; refine le_of_eq_of_le (congrArg _ ?_) this; ring

theorem mul (k : Twice ψ ψ' ψ'') : Twice (fun x => φ x * ψ x) (fun x => φ' x * ψ x + φ x * ψ' x)
    fun x => φ'' x * ψ x + φ' x * ψ' x + (φ' x * ψ' x + φ x * ψ'' x) := by
  have c {f g : ℝ → ℝ} (h : ∀ x, HasDerivAt f (g x) x) := continuous_iff_continuousAt.2 fun x => (h x).continuousAt
  exact ⟨fun x => (h.first x).mul (k.first x), fun x => ((h.second x).mul (k.first x)).add ((h.first x).mul (k.second x)),
    ((h.cont.mul (c k.first)).add ((c h.second).mul (c k.second))).add (((c h.second).mul (c k.second)).add ((c h.first).mul k.cont))⟩

theorem sub (k : Twice ψ ψ' ψ'') : Twice (fun x => φ x - ψ x) (fun x => φ' x - ψ' x) fun x => φ'' x - ψ'' x :=
  ⟨fun x => (h.first x).sub (k.first x), fun x => (h.second x).sub (k.second x), h.cont.sub k.cont⟩

theorem neg : Twice (fun x => -φ x) (fun x => -φ' x) fun x => -φ'' x :=
  ⟨fun x => (h.first x).neg, fun x => (h.second x).neg, h.cont.neg⟩

end Twice

theorem twice_id : Twice (fun x => x) (fun _ => 1) fun _ => 0 := ⟨hasDerivAt_id, fun _ => hasDerivAt_const .., continuous_const⟩
theorem twice_const (c : ℝ) : Twice (fun _ => c) (fun _ => 0) fun _ => 0 :=
  ⟨fun _ => hasDerivAt_const .., fun _ => hasDerivAt_const .., continuous_const⟩

namespace Fibre

variable {Y : Space P} (F : Fibre Y) {f g u v : P → ℝ} {a b : ℝ} {S : Set P}

theorem convex : F.H ∈ Y.Convex :=
  mem_congr (Y.Convex.smul_mem (r := 2⁻¹) (by norm_num) (add_mem F.dom.1 F.dom.2)) fun p => by simp; ring

def Dom (R : ℝ) (u : P → ℝ) : Prop := Y.Dominates (R • F.H) u

variable {F}

theorem Dom.mono (h : F.Dom a u) (l : a ≤ b) : F.Dom b u :=
  have k := Y.Convex.smul_mem (sub_nonneg.2 l) F.convex
  ⟨mem_congr (add_mem h.1 k) fun p => by simp; ring, mem_congr (add_mem h.2 k) fun p => by simp; ring⟩

theorem Dom.add (h : F.Dom a u) (k : F.Dom b v) : F.Dom (a + b) (u + v) :=
  ⟨mem_congr (add_mem h.1 k.1) fun p => by simp; ring, mem_congr (add_mem h.2 k.2) fun p => by simp; ring⟩

theorem Dom.smul (h : F.Dom a u) (c : ℝ) : F.Dom (|c| * a) (c • u) := by
  have p := Y.Convex.smul_mem (abs_nonneg c) h.1
  have q := Y.Convex.smul_mem (abs_nonneg c) h.2
  rcases abs_choice c with e | e <;> rw [e] at p q ⊢
  · exact ⟨mem_congr p fun p => by simp; ring, mem_congr q fun p => by simp; ring⟩
  · exact ⟨mem_congr q fun p => by simp; ring, mem_congr p fun p => by simp; ring⟩

theorem Dom.div (h : F.Dom a u) : u ∈ Y.Div := by
  simpa using Y.Div.sub_mem (Submodule.subset_span h.1) (Y.Div.smul_mem a (Submodule.subset_span F.convex))

variable (F)

theorem dom_z : F.Dom 1 F.z := by simpa [Dom] using F.dom

def Tame : Submodule ℝ (P → ℝ) where
  carrier := {u | ∃ R ≥ 0, F.Dom R u}
  zero_mem' := ⟨0, le_rfl, by simpa using F.dom_z.smul 0⟩
  add_mem' := fun ⟨_, p, h⟩ ⟨_, q, k⟩ => ⟨_, add_nonneg p q, h.add k⟩
  smul_mem' := fun c _ ⟨_, p, h⟩ => ⟨_, mul_nonneg (abs_nonneg c) p, h.smul c⟩

structure Coord (f : P → ℝ) : Prop where
  bdd : ∃ B ≥ 0, ∀ p, |f p| ≤ B
  one : F.z * f ∈ F.Tame
  two : F.z * f ^ 2 ∈ F.Tame

theorem on_of_lines {G : P → ℝ} {A B : ℝ} (p : 0 ≤ B) (bd : ∀ p, |f p| ≤ B)
    (h : ∀ l : ℝ × ℝ, ‖l‖ ≤ A → (fun p => G p + F.z p * (l.1 + l.2 * f p)) ∈ Y.Convex)
    (k : ∀ p ∈ S, ∃ l : ℝ × ℝ, ‖l‖ ≤ A ∧ l.1 + l.2 * f p = u p ∧ ∀ q ∈ S, l.1 + l.2 * f q ≤ u q) : Y.ConvexOn S (G + F.z * u) := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p₀, m₀⟩
  · exact ⟨0, zero_mem _, eqOn_empty _ _⟩
  let L : Set (ℝ × ℝ) := {l | ‖l‖ ≤ A ∧ ∀ q ∈ S, l.1 + l.2 * f q ≤ u q}
  have cpt : IsCompact L := (isCompact_closedBall 0 A).of_isClosed_subset ((isClosed_le continuous_norm continuous_const).inter <| by
    show IsClosed {l : ℝ × ℝ | _}
    simp only [ofPred_forall]
    exact isClosed_biInter fun q _ => isClosed_le (by fun_prop) continuous_const) fun l m => mem_closedBall_zero_iff.2 m.1
  have ne : L.Nonempty := let ⟨l, a, _, c⟩ := k p₀ m₀; ⟨l, a, c⟩
  choose l m top using fun p => cpt.exists_isMaxOn ne (f := fun l => l.1 + l.2 * f p) (by fun_prop)
  refine ⟨fun p => G p + F.z p * ((l p).1 + (l p).2 * f p), F.closed fun δ d => ?_, fun p s => ?_⟩
  · obtain ⟨t, sub, cov⟩ := cpt.elim_nhds_subcover (Metric.ball · (δ / (1 + B))) fun _ _ => Metric.ball_mem_nhds _ (by positivity)
    have n : t.Nonempty := let ⟨x, a, _⟩ := mem_iUnion₂.1 (cov ne.some_mem); ⟨x, a⟩
    refine ⟨t.sup' n fun l p => G p + F.z p * (l.1 + l.2 * f p),
      t.sup'_induction n _ (fun _ a _ b => Y.sup_mem a b) fun l m => h l (sub l m).1, fun q => ?_⟩
    obtain ⟨x, a, b⟩ := mem_iUnion₂.1 (cov (m q))
    have z : 0 ≤ F.z q := F.nonneg q
    rw [Finset.sup'_apply, abs_of_nonneg (sub_nonneg.2 (Finset.sup'_le _ _ fun y m => by
      have : y.1 + y.2 * f q ≤ _ := top q (sub y m)
      gcongr G q + F.z q * ?_)), sub_le_comm]
    refine Finset.le_sup'_of_le _ a ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at b
    have r := (le_abs_self _).trans ((abs_mul _ _).trans_le (mul_le_mul b.2.le (bd q) (abs_nonneg _) (by positivity)))
    have e : δ / (1 + B) * (1 + B) = δ := div_mul_cancel₀ _ (by positivity)
    have : (l q).1 + (l q).2 * f q - δ ≤ x.1 + x.2 * f q := by linarith [(abs_lt.1 b.1).2]
    nlinarith
  · obtain ⟨x, a, b, c⟩ := k p s
    have : (l p).1 + (l p).2 * f p = u p := ((m p).2 p s).antisymm (b ▸ top p ⟨a, c⟩)
    simp [this]

variable {F}

theorem exists_on {B R : ℝ} (p : 0 ≤ B) (bd : ∀ p, |f p| ≤ B) (r : 0 ≤ R) (d : F.Dom R (F.z * f)) :
    ∃ K ≥ 0, ∀ (S : Set P) (u : P → ℝ) (c : ℝ), 0 ≤ c →
      (∀ p ∈ S, |u p| ≤ c ∧ ∃ s, |s| ≤ c ∧ ∀ q ∈ S, u p + s * (f q - f p) ≤ u q) → Y.ConvexOn S ((K * c) • F.H + F.z * u) := by
  refine ⟨(1 + B) * (1 + R), by positivity, fun S u c hc h => F.on_of_lines (A := (1 + B) * c) p bd (fun l m => ?_) fun p s => ?_⟩
  · rw [norm_prod_le_iff, Real.norm_eq_abs, Real.norm_eq_abs] at m
    exact mem_congr (((F.dom_z.smul l.1).add (d.smul l.2)).mono (b := (1 + B) * (1 + R) * c) (by nlinarith)).1 fun p => by simp; ring
  · obtain ⟨a, t, b, k⟩ := h p s
    refine ⟨(u p - t * f p, t), norm_prod_le_iff.2 ⟨(abs_sub _ _).trans ?_, b.trans (by nlinarith)⟩, by ring, fun q m => by
      linarith [k q m]⟩
    rw [abs_mul]; nlinarith [mul_le_mul b (bd p) (abs_nonneg _) hc]

theorem exists_sq {B : ℝ} (p : 0 ≤ B) (bd : ∀ p, |f p| ≤ B) (d : F.z * f ∈ F.Tame) :
    ∃ K ≥ 0, ∀ c ≥ 0, Y.ConvexOn {p | |f p| ≤ c} ((K * c) • F.H + F.z * f ^ 2) := by
  obtain ⟨R, r, d⟩ := d
  obtain ⟨K, k, h⟩ := exists_on p bd r d
  refine ⟨K * (B + 2), by positivity, fun c hc => mul_assoc K _ c ▸ h _ _ _ (by positivity) fun x (m : _ ≤ c) => ⟨?_, 2 * f x, ?_, fun q _ => ?_⟩⟩
  · rw [Pi.pow_apply, abs_pow]; nlinarith [bd x, abs_nonneg (f x)]
  · rw [abs_mul, abs_two]; nlinarith
  · simp only [Pi.pow_apply]; nlinarith [sq_nonneg (f q - f x)]

theorem Coord.add (h : F.Coord f) (k : F.Coord g) : F.Coord (f + g) := by
  obtain ⟨A, a, ha⟩ := h.bdd
  obtain ⟨B, b, hb⟩ := k.bdd
  have s {u : P → ℝ} (bd : ∀ p, |u p| ≤ A + B) (d : F.z * u ∈ F.Tame) : ∃ K ≥ (0 : ℝ), K • F.H + F.z * u ^ 2 ∈ Y.Convex :=
    let ⟨K, _, h⟩ := exists_sq (add_nonneg a b) bd d
    ⟨_, by positivity, mem_of_on (on_mono (h _ (add_nonneg a b)) fun p _ => bd p)⟩
  have bd (p) : |(f + g) p| ≤ A + B := (abs_add_le _ _).trans (add_le_add (ha p) (hb p))
  have o : F.z * (f + g) ∈ F.Tame := mul_add F.z f g ▸ add_mem h.one k.one
  obtain ⟨K, p, x⟩ := s bd o
  obtain ⟨L, q, y⟩ := s (u := f - g) (fun p => (abs_sub _ _).trans (add_le_add (ha p) (hb p))) (mul_sub F.z f g ▸ sub_mem h.one k.one)
  obtain ⟨R, r, d⟩ := F.Tame.smul_mem 2 (add_mem h.two k.two)
  exact ⟨⟨_, add_nonneg a b, bd⟩, o, K + L + R, by positivity,
    mem_congr (add_mem x (Y.Convex.smul_mem (add_nonneg q r) F.convex)) fun p => by simp; ring,
    mem_congr (add_mem (add_mem y d.2) (Y.Convex.smul_mem p F.convex)) fun p => by simp; ring⟩

variable (F) in
theorem coord_const (c : ℝ) : F.Coord fun _ => c :=
  have k (c : ℝ) : (F.z * fun _ => c) ∈ F.Tame := mul_comm (fun _ => c) F.z ▸ F.Tame.smul_mem c ⟨1, zero_le_one, F.dom_z⟩
  ⟨⟨|c|, abs_nonneg c, fun _ => le_rfl⟩, k c, k (c ^ 2)⟩

theorem Coord.exists_on (h : F.Coord f) : ∃ K ≥ 0, ∀ {φ φ' φ''}, Twice φ φ' φ'' → ∀ I : Set ℝ, I.OrdConnected → ∀ c ≥ 0,
    (∀ x ∈ I, max |φ x| (max |φ' x| |φ'' x|) ≤ c) → Y.ConvexOn (f ⁻¹' I) ((K * c) • F.H + F.z * fun p => φ (f p)) := by
  obtain ⟨⟨B, b, bd⟩, ⟨R, r, d⟩, L, l, e⟩ := h
  obtain ⟨K, k, h⟩ := Fibre.exists_on b bd r d
  refine ⟨K * (1 + B) ^ 2 + L, by positivity, fun {φ φ' φ''} t I o c hc le => ?_⟩
  simp only [max_le_iff] at le
  refine on_congr (on_add (h _ (fun p => φ (f p) + c * f p ^ 2) ((1 + B) ^ 2 * c) (by positivity) fun p m =>
    ⟨(abs_add_le _ _).trans ?_, φ' (f p) + 2 * c * f p, (abs_add_le _ _).trans ?_, fun q n => ?_⟩) (on_of_mem (e.smul c).2)) fun p _ => by
      simp [abs_of_nonneg hc]; ring
  · rw [abs_mul, abs_pow, abs_of_nonneg hc]
    nlinarith [(le _ m).1, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (bd p) 2) hc, mul_nonneg b hc]
  · rw [abs_mul, abs_of_nonneg (a := 2 * c) (by positivity)]
    nlinarith [(le _ m).2.1, mul_le_mul_of_nonneg_left (bd p) hc, mul_nonneg (sq_nonneg B) hc]
  · linarith [(abs_le.1 (t.taylor fun x i => (le x (o.uIcc_subset m n i)).2.2)).1]

theorem Coord.exists_dom (h : F.Coord f) : ∃ B, (∀ p, f p ∈ Icc (-B) B) ∧ ∃ K ≥ 0, ∀ {φ φ' φ''}, Twice φ φ' φ'' → ∀ c ≥ 0,
    (∀ x ∈ Icc (-B) B, max |φ x| (max |φ' x| |φ'' x|) ≤ c) → F.Dom (K * c) (F.z * fun p => φ (f p)) := by
  obtain ⟨K, k, o⟩ := h.exists_on
  obtain ⟨B, -, bd⟩ := h.bdd
  have m (p) : f p ∈ Icc (-B) B := abs_le.1 (bd p)
  refine ⟨B, m, K, k, fun t c hc l => ⟨mem_of_on (on_mono (o t _ ordConnected_Icc c hc l) fun p _ => m p), ?_⟩⟩
  exact mem_congr (mem_of_on (on_mono (o t.neg (Icc (-B) B) ordConnected_Icc c hc (by simpa only [abs_neg] using l)) fun p _ => m p))
    fun p => by simp; ring

theorem Coord.comp (h : F.Coord f) {φ φ' φ''} (t : Twice φ φ' φ'') : F.Coord fun p => φ (f p) := by
  obtain ⟨B, m, K, k, d⟩ := h.exists_dom
  have s {φ φ' φ''} (t : Twice φ φ' φ'') : ∃ c ≥ 0, ∀ x ∈ Icc (-B) B, max |φ x| (max |φ' x| |φ'' x|) ≤ c :=
    let ⟨c, p, l⟩ := (isCompact_Icc.bddAbove_image t.size.continuousOn).exists_ge 0; ⟨c, p, forall_mem_image.1 l⟩
  obtain ⟨c, p, l⟩ := s t
  obtain ⟨c', p', l'⟩ := s (t.mul t)
  exact ⟨⟨c, p, fun p => (le_max_left _ _).trans (l _ (m p))⟩, ⟨_, mul_nonneg k p, d t c p l⟩,
    _, mul_nonneg k p', by rw [sq]; exact d (t.mul t) c' p' l'⟩

theorem Coord.smul (h : F.Coord f) (c : ℝ) : F.Coord (c • f) := h.comp ((twice_const c).mul twice_id)

variable (F) in
def coords : Subalgebra ℝ (P → ℝ) where
  carrier := {f | F.Coord f}
  add_mem' := Coord.add
  algebraMap_mem' := F.coord_const
  mul_mem' {f g} (h : F.Coord f) (k : F.Coord g) := by
    have s {f} (h : F.Coord f) := h.comp (twice_id.mul twice_id)
    show F.Coord _
    convert ((s (h.add k)).add (((s h).add (s k)).smul (-1))).smul 2⁻¹ using 1
    ext p; simp; ring

end Fibre

end FormsAsCovers.Infinity.Norm
