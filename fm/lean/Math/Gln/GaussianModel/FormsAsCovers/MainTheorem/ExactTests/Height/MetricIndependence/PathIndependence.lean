import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.MetricIndependence.EdgeFunctions
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.MetricIndependence.RayDerivatives
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.MetricIndependence.ThomPolynomial
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Flags.HeightRing
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Induction.SmoothPaths

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace FormsAsCovers.Summit.Height.Metric

open Filter Matrix Scope
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors)

variable {P I : Type} [Divisors P] {k j : ℕ} {Ω : Set P} (S : Scope P I) (w : Ω → Fin k → ℂ)

def seen (u : I → Mat k) (o : Option (Fin k × Fin k)) (i : I) (q : Ω) : ℂ := o.elim (Real.log (gain (u i) (w q))) fun p => ray (u i *ᵥ w q) p.1 p.2

abbrev rays (u : I → Mat k) : Matrix (Fin k) (Fin k) S.C := of fun a b => val S (seen w u (some (a, b)))

abbrev logs (x : P → ℝ) (u : I → Mat k) : S.A := S.cl (fun _ => x) + S.greens.a (val S (seen w u none))

def IsSide : Prop := (∀ q, w q ≠ 0) ∧ ∀ a b, ∃ f, IsCoord S.z f ∧ ∀ q : Ω, f q = ray (w q) a b

variable (Ω) in
abbrev consts (K : I → Mat k) : Matrix (Fin k) (Fin k) S.C := of fun a b => val S (Ω := Ω) fun i _ => K i a b

variable {S w} {g g' g₀ : I → Matrix (Fin k) (Fin k) ℂ}

theorem good_const {c : I → ℂ} : (∃ B, ∀ i, ‖c i‖ ≤ B) → (fun i _ => c i) ∈ good S Ω | ⟨_, h⟩ => mem_good (coords_const h) fun _ _ => rfl

theorem total_flows {z ξ η ν σ : S.A × S.A × DualNumber S.timed.A} (a : z ∈ S.flows) (b : ξ ∈ S.flows) (c : η ∈ S.flows) (d : ν ∈ S.flows) (e : σ ∈ S.flows) (h : (total j z.2.2 ξ.2.2 η.2.2 ν.2.2 σ.2.2).snd = 0) :
    total j z.1 ξ.1 η.1 ν.1 σ.1 = total j z.2.1 ξ.2.1 η.2.1 ν.2.1 σ.2.1 := by
  have x := map_total (j := j) (AlgHom.fst ℂ S.A (S.A × DualNumber S.timed.A)) z ξ η ν σ
  have y := map_total (j := j) (AlgHom.snd ℂ S.A (S.A × DualNumber S.timed.A)) z ξ η ν σ
  have p := map_total (j := j) (AlgHom.fst ℂ S.A (DualNumber S.timed.A)) z.2 ξ.2 η.2 ν.2 σ.2
  have q := map_total (j := j) (AlgHom.snd ℂ S.A (DualNumber S.timed.A)) z.2 ξ.2 η.2 ν.2 σ.2
  simp only [AlgHom.fst_apply, AlgHom.snd_apply] at x y p q
  have mem := total_mem (j := j) a b c d e
  have := eq_of_flows mem
  rw [x, y, p, q] at this; exact this h

theorem total_speed {C A : Type} [CommRing C] [CommRing A] [Algebra ℂ C] [Algebra ℂ A] {G : GreenClassMap C A} {M N K L : Matrix (Fin k) (Fin k) C} {x y f g v w}
    (h : G.IsFlag M N (x + G.a f) (y + G.a g)) (left : ∀ a b, IsConst G (K a b)) (right : ∀ a b, IsConst G (L a b)) (const : IsConst G v) (le : k ≤ j + 1) (e : w = (K + L).trace) :
    (total j (dual (G.a 1) (G.a 0)) (.inl x + dual (G.a f) (G.a (speed (-L) (-K) M none))) (.inl y + dual (G.a g) (G.a (speed K L N none))) (-dual (G.a v) (G.a w))
      (∑ a, ∑ b, dual (G.a (M a b)) (G.a (speed (-L) (-K) M (some (a, b)))) * dual (G.a (N b a)) (G.a (speed K L N (some (b, a)))))).snd = 0 := by
  obtain ⟨t, scalar⟩ := const
  refine .trans (congrArg _ ?_) (total_steady (j := j) h left right (-t) (by simpa))
  have fore (M) : (K * M + M * L).trace = (M * (K + L)).trace ∧ (-L * M + M * -K).trace = -((K + L) * M).trace := by simp [Matrix.mul_add, Matrix.add_mul, trace_mul_comm M]
  simp only [speed, Option.elim, fore]
  congr 1
  · simp
  · ext <;> simp
  · ext <;> simp
  · exact TrivSqZeroExt.ext (by simpa [mul_comm] using scalar 1) (by simp [e])
  · congr! 5; simp; ring

namespace IsSide
variable (h : IsSide S w) {u : ℝ → I → Matrix (Fin k) (Fin k) ℂ}
include h

theorem path (path : ∀ a b, (fun t i _ => u t i a b) ∈ smooth S Ω) (firm : IsRelativelyCompactInGL fun x : I × unitInterval => u x.2 x.1) (o) : (fun t => seen w (u t) o) ∈ smooth S Ω := by
  have each (a b) : (fun t i q => (u t i * of (ray (w q)) * (u t i)ᴴ) a b) ∈ smooth S Ω := by
    convert sum_mem (t := .univ) fun y _ => mul_mem (sum_mem (t := .univ) fun x _ => mul_mem (path a x)
      (smooth_const (f := fun _ q => ray (w q) x y) (let ⟨_, c, e⟩ := h.2 x y; mem_good c.mem fun _ => e))) (star_mem (path b y)) using 1
    ext; simp [mul_apply]
  obtain ⟨x, pos, y, mem⟩ := firm.gains
  have sum := sum_mem (t := .univ) fun a _ => each a a
  simp only [conj_ray, Finset.sum_fn, ← Finset.sum_div, ← coe_len, ← Complex.ofReal_div] at sum each
  have comp {φ} (d) := smooth_comp (φ := φ) sum d (isCompact_Icc (a := x) (b := y)) (pos.not_ge ·.1) fun t i q => mem (i, t) _ (h.1 q)
  obtain _ | ⟨a, b⟩ := o
  · exact comp Real.contDiffOn_log
  convert mul_mem (comp (contDiffOn_inv ℝ)) (each a b) using 1
  ext t i q; have := Complex.ofReal_ne_zero.2 (len_pos (h.1 q)).ne'
  simp [seen, ray]; field_simp

theorem mem (firm : IsRelativelyCompactInGL g) (o) : seen w g o ∈ good S Ω := good_at (h.path (u := fun _ => g) (fun a b => smooth_const (good_const (firm.entry a b))) (firm.comp _) o) 0

theorem flows (on : Holds S Ω) (path : ∀ a b, (fun t i _ => u t i a b) ∈ smooth S Ω) (firm : IsRelativelyCompactInGL fun x : I × unitInterval => u x.2 x.1) {K : I × unitInterval → Mat k}
    (bound : ∀ a b, ∃ B, ∀ x, ‖K x a b‖ ≤ B) (d : ∀ x a b, HasDerivAt (u · x.1 a b) ((K x * u x.2 x.1) a b) x.2) (o) :
    (S.greens.a (val S (seen w (u 0) o)), S.greens.a (val S (seen w (u 1) o)), dual (S.timed.greens.a (val S.timed (seen w (fun x => u x.2 x.1) o)))
      (S.timed.greens.a (speed (consts Ω _ K) (consts Ω _ fun x => (K x)ᴴ) (rays S.timed w fun x => u x.2 x.1) o))) ∈ S.flows := by
  have same {R} [CommRing R] (φ : good S.timed Ω →+* R) := map_speed φ (of fun a b => ⟨_, good_const (bound a b)⟩) (of fun a b => star ⟨_, good_const (bound b a)⟩)
    (of fun a b => ⟨_, mem (S := S.timed) h firm (some (a, b))⟩) o
  refine same (Holds.hom (S := S.timed) on) ▸ on.flows (h.path path firm o) fun x q => (hasDerivAt_ray (m := K x) (v := (u · x.1 *ᵥ w q)) (fun a => ?_) (moved_ne (firm.unit x) (h.1 q))
    (len_pos (h.1 q)) o).congr_deriv (same ((Pi.evalRingHom _ q).comp ((Pi.evalRingHom _ x).comp (good S.timed Ω).val.toRingHom))).symm
  rw [mulVec_mulVec]; exact HasDerivAt.fun_sum (u := .univ) fun b _ => (d x a b).mul_const (w q b)

end IsSide

variable {c : ℝ} {G : P → ℝ} {γ : P → Matrix (Fin k) (Fin k) ℂ} {Θ : Tests.Poly P} (F : Flags c S.z S.W {q | 0 < G q} γ Θ)

variable (S G) in
abbrev positiveLocus : Set P := {q | 0 < G q ∧ 0 < S.z q}

abbrev left (q : positiveLocus S G) := star (F.α q)

abbrev right (q : positiveLocus S G) := F.p q

variable (j) in
def value (g₀ g : I → Mat k) : S.A := total j (S.greens.a 1) (logs S (left F) (F.x .univ) fun i => (g i)⁻¹ᴴ) (logs S (right F) F.η fun i => g i * (g₀ i)⁻¹)
  (-S.greens.a (val S (Ω := positiveLocus S G) fun i _ => volume (g i))) (mixed S.greens.a (rays S (left F) fun i => (g i)⁻¹ᴴ) (rays S (right F) fun i => g i * (g₀ i)⁻¹))

structure Suits (g₀ : I → Mat k) : Prop where
  div : G ∈ (whole P).Div
  le (n q) : 0 < S.Δ n q → S.z q ≤ G q
  firm : IsRelativelyCompactInGL g₀
  near : ∃ C, ∀ᶠ x in S.filter, x.2 ∈ positiveLocus S G → pairing (g₀ x.1)⁻¹ (F.α x.2) (F.p x.2) ≤ C * Real.exp (-S.l x.1)

theorem IsRelativelyCompactInGL.volumes (h : IsRelativelyCompactInGL g) : ∃ B, ∀ i, ‖(volume (g i) : ℂ)‖ ≤ B := h.bounded (f := fun m => (volume m : ℝ)) fun m u =>
  Complex.continuous_ofReal.continuousAt.comp ((continuous_id.matrix_det.norm.pow 2).continuousAt.log (by simpa [isUnit_iff_isUnit_det] using u))

variable [NeZero k]

theorem isSide_left : IsSide S (left F) := ⟨fun q => star_ne_zero.2 (Function.ne_iff.2 ⟨0, ((F.ne q.2.1 q.2.2).2 0).1⟩), fun a b =>
  ⟨_, F.coord_A .univ a b, fun q => by rw [F.A_eq q.2.1 q.2.2 Finset.univ_nonempty, ray_star]; unfold part; simp⟩⟩

theorem isSide_right : IsSide S (right F) := ⟨fun q (e : F.p q = 0) => ((F.ne q.2.1 q.2.2).2 0).2 (by simp [e]), fun a b => ⟨_, F.coord_B a b, fun q => F.B_eq q.2.1 q.2.2 a b⟩⟩

namespace Suits
variable {F} (h : Suits F g₀)
include h

omit [NeZero k] in
theorem on : Holds S (positiveLocus S G) := fun n q p z => ⟨z.trans_le (h.le n q p), z⟩

theorem shows (firm : IsRelativelyCompactInGL g) : ∃ (N : _) (f : I → P → ℝ), F.Shows N ((fun _ => F.η) + (S.z * f ·)) ∧ rays S (right F) g = of (S.co <| N · ·) ∧ logs S (right F) F.η g = S.cl ((fun _ => F.η) + (S.z * f ·)) ∧
    ∀ i (q : positiveLocus S G), f i q = Real.log (gain (g i) (F.p q)) ∧ ∀ a b, N a b i q = ray (g i *ᵥ F.p q) a b := by
  obtain ⟨f, real, e, cl⟩ := h.on.exists_real ((isSide_right F).mem firm none)
  choose N mem eq using fun a b => (isSide_right F).mem firm (some (a, b))
  replace eq (a b) := congrFun₂ (eq a b)
  refine ⟨N, f, ⟨mem, add_mem (moderate_const F.div_η) real.2.1, fun i => ⟨_, .right (firm.unit i), c, fun q p z => ⟨?_, (eq · · i ⟨q, p, z⟩)⟩⟩⟩,
    Matrix.ext fun a b => h.on.val_eq (mem a b) (eq a b), by rw [map_add, ← cl]; rfl, fun i q => ⟨e i q, (eq · · i q)⟩⟩
  dsimp; rw [e i ⟨q, p, z⟩, log_gain (firm.unit i) ((isSide_right F).1 _), F.η_eq p z]; ring

theorem isFlag (firm : IsRelativelyCompactInGL g) : S.greens.IsFlag (rays S (left F) fun i => (g i)⁻¹ᴴ) (rays S (right F) fun i => g i * (g₀ i)⁻¹)
    (logs S (left F) (F.x .univ) fun i => (g i)⁻¹ᴴ) (logs S (right F) F.η fun i => g i * (g₀ i)⁻¹) := by
  have x := (isSide_left F).mem firm.inv.star; have y := (isSide_right F).mem (firm.mul h.firm.inv)
  obtain ⟨⟨f, real, e, cl⟩, N, _, second, eN, eη, -⟩ := And.intro (h.on.exists_real (x none)) (h.shows (firm.mul h.firm.inv))
  choose M mem eq using fun a b => x (some (b, a))
  replace eq (a b) := congrFun₂ (eq a b)
  have bar (i q) : (g i)⁻¹ᴴ *ᵥ star (F.α q) = star ((g i)⁻¹ᵀ *ᵥ part .univ (F.α q)) := by unfold part; simp [mulVec_transpose, star_vecMul]
  have first : F.Shows M ((fun _ => F.x .univ) + (S.z * f ·)) := ⟨mem, add_mem (moderate_const (F.div_x _)) real.2.1, fun i =>
    ⟨_, .left ((isUnit_transpose _).2 (firm.inv.unit i)) Finset.univ_nonempty, c, fun q p z => ⟨by
      dsimp; rw [e i ⟨q, p, z⟩, log_gain (firm.inv.star.unit i) ((isSide_left F).1 _), F.x_eq p z Finset.univ_nonempty, bar, len_star, len_star]; unfold part; simp; ring,
    fun a b => (eq a b i ⟨q, p, z⟩).trans ((congrArg (ray · b a) (bar i q)).trans (ray_star ..))⟩⟩⟩
  have eM : (rays S (left F) fun i => (g i)⁻¹ᴴ) = of fun a b => S.co (M b a) := Matrix.ext fun a b => h.on.val_eq (mem b a) (eq b a)
  obtain ⟨p, q, agree⟩ := And.intro (first.isRay h.div h.le).2 (And.intro (second.isRay h.div h.le).1 (first.agree h.div h.le second))
  rw [map_add, ← cl] at p; simp only [← eM, ← eN, ← eη] at p q agree
  have both {w u} (side : IsSide (Ω := positiveLocus S G) (k := k) S w) (firm : IsRelativelyCompactInGL u) : (rays S w u).trace = 1 ∧ (rays S w u).IsHermitian := by
    let e (a : Fin k) : good S (positiveLocus S G) := ⟨_, side.mem firm (some (a, a))⟩
    refine ⟨(map_sum h.on.hom e .univ).symm.trans (.trans (congrArg h.on.hom ?_) h.on.hom.map_one), Matrix.ext fun a b => ?_⟩
    · ext i q; simp [e, seen, ray, ← Finset.sum_div, ← coe_len, (len_pos (moved_ne (firm.unit i) (side.1 q))).ne']
    · exact (h.on.val_star (side.mem firm (some (b, a)))).trans (congrArg _ (by ext; simp [seen, ray, mul_comm]))
  obtain ⟨a, b⟩ := And.intro (both (isSide_left F) firm.inv.star) (both (isSide_right F) (firm.mul h.firm.inv))
  refine ⟨p, q, agree, ⟨a.1, b.1⟩, Step.mul_eq_zero_of_trace Step.real p q a.2 b.2 ?_⟩
  obtain ⟨⟨C, near⟩, ⟨s, ps, _, low⟩, t, pt, _, high⟩ := And.intro h.near (And.intro firm.inv.star.gains (firm.mul h.firm.inv).gains)
  let τ : good S (positiveLocus S G) := ∑ a, ∑ b, ⟨_, x (some (a, b))⟩ * ⟨_, y (some (b, a))⟩
  refine .trans (b := h.on.hom τ) (by simp only [τ, map_sum, _root_.map_mul]; rfl) ((h.on.val_near τ.2 (zero_mem _) (C / (s * t)) (near.mono fun ⟨i, q⟩ near o => ?_)).trans (map_zero _))
  have u := (isSide_left F).1 ⟨q, o⟩; have v := (isSide_right F).1 ⟨q, o⟩
  have trace (v w : Fin k → ℂ) : ∑ a, ∑ b, ray v a b * ray w b a = (‖star v ⬝ᵥ w‖ ^ 2 / (sqLen v * sqLen w) : ℝ) := by
    push_cast; rw [← Complex.conj_mul', dotProduct, map_sum, Finset.sum_mul_sum]; simp only [Finset.sum_div]; congr! 2; simp [ray]; ring
  have same : τ.1 i ⟨q, o⟩ = (pairing (g₀ i)⁻¹ (F.α q) (F.p q) / (gain (g i)⁻¹ᴴ (star (F.α q)) * gain (g i * (g₀ i)⁻¹) (F.p q)) : ℝ) := by
    refine .trans (by simp [τ, seen]) ((trace ((g i)⁻¹ᴴ *ᵥ star (F.α q)) ((g i * (g₀ i)⁻¹) *ᵥ F.p q)).trans (congrArg _ ?_))
    have : 0 < sqLen (F.α q) := len_pos (star_ne_zero.1 u); have : 0 < sqLen (F.p q) := len_pos v
    rw [star_mulVec, star_star, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec, nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 (firm.unit i))]
    simp only [pairing, gain, len_star]; field_simp
  have z : 0 ≤ pairing (g₀ i)⁻¹ (F.α q) (F.p q) := div_nonneg (sq_nonneg _) (mul_nonneg (len_nonneg _) (len_nonneg _))
  have le := mul_le_mul (low i _ u).1 (high i _ v).1 pt.le (ps.le.trans (low i _ u).1)
  rw [same, Pi.zero_apply, Pi.zero_apply, sub_zero, Complex.norm_of_nonneg (div_nonneg z ((mul_pos ps pt).le.trans le)), div_mul_eq_mul_div]
  exact div_le_div₀ (z.trans (near o)) (near o) (mul_pos ps pt) le

attribute [local irreducible] total in
set_option maxHeartbeats 800000 in
theorem value_eq (firm : IsRelativelyCompactInGL fun x : I × unitInterval => g x.1 + x.2.1 • (g' x.1 - g x.1)) (le : k ≤ j + 1) : value j F g₀ g = value j F g₀ g' := by
  have first : IsRelativelyCompactInGL g := by simpa using firm.comp (·, 0)
  have last : IsRelativelyCompactInGL g' := by simpa using firm.comp (·, 1)
  let u (t : ℝ) (i) := g i + t • (g' i - g i)
  let K (x : I × unitInterval) := (g' x.1 - g x.1) * (u x.2 x.1)⁻¹
  have const {g : I → Mat k} (firm : IsRelativelyCompactInGL g) (a b) := smooth_const (S := S) (Ω := positiveLocus S G) (good_const (firm.entry a b))
  have line (a b) : (fun t i _ => u t i a b) ∈ smooth S (positiveLocus S G) := by simpa [u] using! add_mem (const first a b) (mul_mem smooth_time (sub_mem (const last a b) (const first a b)))
  let U : Matrix (Fin k) (Fin k) (smooth S (positiveLocus S G)) := of fun a b => ⟨_, line a b⟩
  let at' (t i q) : smooth S (positiveLocus S G) →+* ℂ := ⟨⟨⟨(·.1 t i q), rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  have det : (fun t i _ => (u t i).det) ∈ smooth S (positiveLocus S G) := Set.mem_of_eq_of_mem (funext₃ fun t i q => ((at' t i q).map_det U).symm) U.det.2
  have adj (a b) : (fun t i _ => (u t i).adjugate a b) ∈ smooth S (positiveLocus S G) := Set.mem_of_eq_of_mem (funext₃ fun t i q => congrFun₂ ((at' t i q).map_adjugate U).symm a b) (U.adjugate a b).2
  have comp {φ : ℝ → ℝ} (d : ContDiffOn ℝ (⊤ : ℕ∞) φ {0}ᶜ) : (fun t i _ => (φ (‖(u t i).det‖ ^ 2) : ℂ)) ∈ smooth S (positiveLocus S G) := let ⟨_, c, unit, mem⟩ := firm
    smooth_comp (f := fun t i _ => (‖(u t i).det‖ ^ 2 : ℝ)) (by simpa [← Complex.mul_conj'] using! mul_mem det (star_mem det)) d (c.image (f := (‖·.det‖ ^ 2)) (by fun_prop))
      (fun ⟨m, x, e⟩ => ((isUnit_iff_isUnit_det _).1 (unit m x)).ne_zero (by simpa using e)) fun t i _ => ⟨_, mem (i, t), rfl⟩
  have bound (a b) : ∃ B, ∀ x, ‖K x a b‖ ≤ B := let ⟨_, p⟩ := ((last.comp Prod.fst).mul firm.inv).entry a b; let ⟨_, q⟩ := ((first.comp Prod.fst).mul firm.inv).entry a b
    ⟨_, fun x => le_of_eq_of_le (by simp only [K, Matrix.sub_mul]; rfl) (norm_sub_le_of_le (p x) (q x))⟩
  have x := (isSide_left F).flows h.on (u := fun t i => (u t i)⁻¹ᴴ) (K := fun x => -(K x)ᴴ) (fun a b => by
      convert mul_mem (mul_mem det (comp (contDiffOn_inv ℝ))) (star_mem (adj b a)) using 1
      ext t i; simp [Matrix.inv_def, Complex.inv_def (u t i).det, Complex.normSq_eq_norm_sq]) firm.inv.star (fun a b => by simpa using bound b a) fun x a b =>
    (hasDerivAt_inverse (firm.unit x) b a).star.congr_deriv (by rw [← conjTranspose_apply]; simp only [K, u, conjTranspose_neg, conjTranspose_mul, Matrix.neg_mul, Matrix.mul_assoc])
  have y := (isSide_right F).flows h.on (u := fun t i => u t i * (g₀ i)⁻¹) (fun a b => by
      simpa only [Finset.sum_fn] using! sum_mem (t := .univ) fun n _ => mul_mem (line a n) (const h.firm.inv n b)) (firm.mul (h.firm.inv.comp _)) bound fun x a b => by
    simp only [K, Matrix.mul_assoc, nonsing_inv_mul_cancel_left (u x.2 x.1) _ ((isUnit_iff_isUnit_det _).1 (firm.unit x))]
    simpa [u, Matrix.add_mul] using (hasDerivAt_id x.2.1).ofReal_comp.mul_const (((g' x.1 - g x.1) * (g₀ x.1)⁻¹) a b)
  have timed : Suits (S := S.timed) F (g₀ ·.1) := ⟨h.div, h.le, h.firm.comp _, h.near.imp fun _ k => Scope.eventually_iff.2 ((Scope.eventually_iff.1 k).mono fun _ k i => k i.1)⟩
  have fixed {c : I × unitInterval → ℂ} : (∃ B, ∀ i, ‖c i‖ ≤ B) → IsConst S.timed.greens (val S.timed (Ω := positiveLocus S G) fun i _ => c i) := fun ⟨_, l⟩ => ⟨_, timed.on.a_const l⟩
  have ν := h.on.flows (comp Real.contDiffOn_log) (f' := (∑ a, (⟨_, good_const (bound a a)⟩ + star ⟨_, good_const (bound a a)⟩) : good S.timed (positiveLocus S G)).1) fun x q =>
    (hasDerivAt_volume (firm.unit x)).congr_deriv (by simp [trace, K, u, -conjTranspose_mul])
  have base {d} (m : d ∈ (whole P).Div) := (S.lift Prod.fst).cl (moderate_const m) ▸ flows_const (S.cl fun _ => d)
  have one := flows_a (one_mem S.paths)
  refine .trans (by simp [value, u, mixed, volume, Prod.fst_sum]) ((total_flows (j := j) one (add_mem (base (F.div_x .univ)) (x none)) (add_mem (base F.div_η) (y none)) (neg_mem ν)
    (sum_mem (t := .univ) fun a _ => sum_mem (t := .univ) fun b _ => mul_mem (x (some (a, b))) (y (some (b, a)))) ?_).trans (by simp [value, u, mixed, volume, Prod.fst_sum, Prod.snd_sum]))
  have neg {c : I × unitInterval → ℂ} (b) : val S.timed (Ω := positiveLocus S G) (fun i _ => -c i) = -val S.timed (Ω := positiveLocus S G) fun i _ => c i := timed.on.hom.map_neg ⟨_, good_const b⟩
  have star (a b) : ∃ B, ∀ x, ‖(K x)ᴴ a b‖ ≤ B := by simpa using bound b a
  have flip : (consts (positiveLocus S G) S.timed fun x => -(K x)ᴴ) = -consts (positiveLocus S G) _ (fun x => (K x)ᴴ) ∧ (consts (positiveLocus S G) S.timed fun x => (-(K x)ᴴ)ᴴ) = -consts (positiveLocus S G) _ K :=
    ⟨Matrix.ext fun a b => neg (star a b), Matrix.ext fun a b => by simpa using neg (bound a b)⟩
  simp only [Prod.snd_sum, Prod.snd_mul, Prod.snd_add, Prod.snd_neg, flip]
  let e (a) : good S.timed (positiveLocus S G) := ⟨_, good_const (bound a a)⟩
  exact total_speed (K := consts (positiveLocus S G) _ K) (L := consts (positiveLocus S G) _ fun x => (K x)ᴴ) (timed.isFlag firm) (fixed <| bound · ·) (fixed <| star · ·) (fixed firm.volumes) le
    ((map_sum timed.on.hom (fun a => e a + Star.star (e a)) .univ).trans (Finset.sum_congr rfl fun _ _ => map_add ..))

theorem value_const {m : Mat k} (u : IsUnit m) (le : k ≤ j + 1) : value j F g₀ (fun _ => m) = value j F g₀ fun _ => 1 :=
  let ⟨r, a, b⟩ := ((eventually_segment u).and (eventually_segment (k := k) isUnit_one)).exists
  (h.value_eq (g := fun _ => (⟨r, 1⟩ : ℂ) • 1) (a.comp Prod.snd) le).symm.trans (h.value_eq (b.comp Prod.snd) le)

end Suits

end FormsAsCovers.Summit.Height.Metric
