import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.NegligibleClasses.Reindexing

noncomputable section
namespace FormsAsCovers.Summit.Height
open Filter Topology TensorProduct FormsAsCovers.Infinity FormsAsCovers.Tests
open FormsAsCovers.Summit.Exact (TheoryConstantsCost Fit)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors IsConvex)
open MvPolynomial (X aeval)
namespace Scope
open FormsAsCovers.Tests.Space
variable {P I : Type} [Divisors P] (S : Scope P I) {φ : ℝ → ℝ}

abbrev timed : Scope P (I × unitInterval) := S.comap Prod.fst

structure IsPath (f f' : I × unitInterval → P → ℂ) : Prop where
  left : f ∈ S.timed.coords
  right : f' ∈ S.timed.coords
  taylor : ∃ k : ℕ, ∀ i s t p, ‖f (i, t) p - f (i, s) p - (t - s : ℝ) * f' (i, s) p‖ ≤ (S.l i + 2) ^ k * (t - s : ℝ) ^ 2

def Moves (θ ξ : S.timed.normed) : Prop := ∀ᶠ H in Polar.large P, ∀ R, ∃ c, Slow S.l c ∧ ∀ i s t,
  S.Holds (theories S.κ H R) i (θ.1 (i, t) - θ.1 (i, s) - .C (t - s : ℝ) * ξ.1 (i, s)) (c i * (t - s : ℝ) ^ 2)

variable {S}
theorem abs_times (s t : unitInterval) : |(t - s : ℝ)| ≤ 1 := abs_sub_le_of_nonneg_of_le t.2.1 t.2.2 s.2.1 s.2.2

theorem exists_cap {f} (h : f ∈ S.coords) : ∃ k : ℕ, ∀ i p, ‖f i p‖ ≤ (S.l i + 2) ^ k :=
  (h.1.1.abs.add h.2.1.abs).imp fun _ le i p => (Complex.norm_le_abs_re_add_abs_im _).trans (le_of_abs_le (le (i, p)))

theorem isPath_of {f f' c} (a : f ∈ S.timed.coords) (b : f' ∈ S.timed.coords) (slow : Slow S.l c)
    (h : ∀ i s t p, ‖f (i, t) p - f (i, s) p - (t - s : ℝ) * f' (i, s) p‖ ≤ c i * (t - s : ℝ) ^ 2) : S.IsPath f f' :=
  ⟨a, b, slow.imp fun _ le i _ _ _ => by grw [h, le_of_abs_le (le i)]⟩

theorem isPath_const {f} (h : f ∈ S.coords) : S.IsPath (fun x => f x.1) 0 := isPath_of ⟨reals_comap h.1 _, reals_comap h.2 _⟩ (zero_mem _) (.const 0) (by simp)
theorem isPath_time : S.IsPath (fun x _ => (x.2 : ℝ)) 1 :=
  isPath_of (coords_real (reals_slow ((Slow.const 1).of_le fun x => by simpa using abs_times 0 x.2))) (one_mem _) (.const 0) (by simp)

theorem IsPath.add {f f' g g'} (h : S.IsPath f f') (k : S.IsPath g g') : S.IsPath (f + g) (f' + g') := by
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro h.3 k.3
  exact isPath_of (add_mem h.1 k.1) (add_mem h.2 k.2) ((Slow.power a).add (.power b)) fun i s t p => by
    convert norm_add_le_of_le (x i s t p) (y i s t p) using 1; exacts [congrArg _ (by dsimp; ring), add_mul ..]

theorem IsPath.smul {f f'} (h : S.IsPath f f') (c : ℂ) : S.IsPath (c • f) (c • f') := h.3.elim fun a x =>
  isPath_of (S.timed.coords.smul_mem h.1 c) (S.timed.coords.smul_mem h.2 c) ((Slow.const ‖c‖).mul (.power a)) fun i s t p => by
    convert norm_mul_le_of_le (le_refl ‖c‖) (x i s t p) using 1; exacts [congrArg _ (by dsimp; ring), mul_assoc ..]

theorem IsPath.mul {f f' g g'} (h : S.IsPath f f') (k : S.IsPath g g') : S.IsPath (f * g) (f * g' + f' * g) := by
  obtain ⟨⟨a, x⟩, b, y⟩ := And.intro h.3 k.3
  obtain ⟨⟨c, u⟩, d, u'⟩ := And.intro (exists_cap h.1) (exists_cap h.2)
  obtain ⟨⟨m, v⟩, n, v'⟩ := And.intro (exists_cap k.1) (exists_cap k.2)
  refine isPath_of (mul_mem h.1 k.1) (add_mem (mul_mem h.1 k.2) (mul_mem h.2 k.1)) (((Slow.power (a + m)).add (.power (b + c))).add ((Slow.power (b + d)).add (.power (d + n)))) fun i s t p => ?_
  have time := Complex.norm_real (t - s : ℝ)
  convert norm_add_le_of_le (norm_add_le_of_le (norm_mul_le_of_le (x i s t p) (v (i, t) p)) (norm_mul_le_of_le (y i s t p)
    (norm_add_le_of_le (u (i, s) p) (norm_mul_le_of_le (time.trans_le (abs_times s t)) (u' (i, s) p)))))
    (norm_mul_le_of_le (norm_mul_le_of_le time.le time.le) (norm_mul_le_of_le (u' (i, s) p) (v' (i, s) p))) using 1
  exacts [congrArg _ (by dsimp; ring), by simp only [Real.norm_eq_abs, abs_mul_abs_self]; ring]

theorem IsPath.comp {f f' : _ → P → ℝ} (h : S.IsPath (fun x p => f x p) fun x p => f' x p) (t : φ.HasTemperateGrowth) :
    S.IsPath (fun x p => φ (f x p)) fun x p => (deriv φ (f x p) * f' x p : ℝ) := by
  have a : f ∈ S.timed.reals := h.1.1; have b : f' ∈ S.timed.reals := h.2.1; have d := reals_comp a (temperate_deriv t)
  obtain ⟨⟨⟨k, x⟩, j, u⟩, ⟨m, u'⟩, n, v⟩ := And.intro (And.intro h.3 a.1) (And.intro b.1 d.1)
  obtain ⟨c, slow, near⟩ := exists_taylor t (.power (l := S.l) j)
  refine isPath_of (coords_real (reals_comp a t)) (coords_real (mul_mem d b)) ((slow.abs.mul (((Slow.power k).add (.power m)).pow 2)).add (.power (n + k))) fun i s t p => ?_
  replace x := x i s t p; replace u' := u' ((i, s), p); replace v := v ((i, s), p)
  replace near := near i _ _ (u ((i, s), p)) (u ((i, t), p))
  have one := abs_times s t
  simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at x u' v near ⊢
  generalize (t - s : ℝ) = δ, f (i, t) p - f (i, s) p = y at x near one ⊢
  have step : |y| ≤ ((S.l i + 2) ^ k + (S.l i + 2) ^ m) * |δ| := by
    grw [← sub_add_cancel y (δ * f' (i, s) p), abs_add_le, x, abs_mul, u', ← sq_abs, pow_le_of_le_one (abs_nonneg δ) one two_ne_zero]; exact le_of_eq (by ring)
  grw [abs_sub_le _ (deriv φ (f (i, s) p) * y), near, mul_left_comm δ, ← mul_sub, abs_mul, x, v, le_abs_self (c i), ← sq_abs y, step, mul_pow, sq_abs]
  exact le_of_eq (by ring)

theorem moves_const (θ : S.normed) : S.Moves (S.pull _ θ) 0 := .of_forall fun _ _ => ⟨_, .const 0, fun i _ _ =>
  show S.Holds _ _ (θ.1 i - θ.1 i - _ * 0) _ by simpa using holds_zero le_rfl⟩

theorem exists_norm (θ : S.normed) : ∀ᶠ H in Polar.large P, ∀ R, ∃ k : ℕ, ∀ i, ∀ᶠ T in theories S.κ H R, T.NormLE (aeval T.log (θ.1 i)) ((S.l i + 2) ^ k) :=
  θ.2.2.mono fun _ h R => let ⟨_, s, h⟩ := h R; s.imp fun _ le i => (h i).mono fun _ h => h.mono (le_of_abs_le (le i))

variable (S) in
def moving : Subalgebra ℝ (DualNumber S.timed.normed) where
  carrier := {x | S.Moves x.fst x.snd}
  algebraMap_mem' c := moves_const (algebraMap ℝ _ c)
  add_mem' (h : S.Moves _ _) (k : S.Moves _ _) := (Eventually.and h k).mono fun _ x R => (x.1 R).elim fun _ h => (x.2 R).elim fun _ k =>
    ⟨_, h.1.add k.1, fun i s t => by convert (h.2 i s t).add (k.2 i s t) using 1 <;> simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, Subalgebra.coe_add, Pi.add_apply, add_mul]; ring⟩
  mul_mem' {θ ξ} h k := by
    filter_upwards [h, k, exists_norm θ.fst, exists_norm θ.snd, exists_norm ξ.fst, exists_norm (θ.snd * ξ.snd)] with H h k u u' v w R
    obtain ⟨⟨a, sa, h⟩, b, sb, k⟩ := And.intro (h R) (k R)
    obtain ⟨⟨⟨c, u⟩, d, u'⟩, ⟨m, v⟩, n, w⟩ := And.intro (And.intro (u R) (u' R)) (And.intro (v R) (w R))
    refine ⟨_, ((sa.mul (.power m)).add (sb.abs.mul ((Slow.power c).add (.power d)))).add (.power n), fun i s t => ?_⟩
    replace k := (k i s t).mono (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    have last : S.Holds (theories S.κ H R) i _ _ := (w (i, s)).mono fun _ h => (Near.Tame.of_normLE h).mono le_rfl (by positivity)
    convert ((((h i s t).mul (v (i, t))).add (k.mul (u (i, s)))).add (((k.mul (u' (i, s))).smul (t - s)).mono (mul_le_of_le_one_left (by positivity) (abs_times s t)))).add
      (last.smul ((t - s : ℝ) ^ 2)) using 1 <;> simp only [TrivSqZeroExt.fst_mul, DualNumber.snd_mul, Subalgebra.coe_add, Subalgebra.coe_mul, Pi.add_apply, Pi.mul_apply, map_pow, abs_sq] <;> ring

theorem holds_X {H R i u a} (p : 0 ≤ a) (h : ∀ᶠ T in (whole P).rich, Fit S.κ T → Near.Tame T S.z S.W (S.piece i) (T.log u) 0 a) : S.Holds (theories S.κ H R) i (X u) a :=
  (theories_of h).mono fun _ h => by simpa using h.mono p le_rfl

theorem moves_var {f g : S.timed.reals} {k : ℕ} (h : ∀ i s t p, |f.1 (i, t) p - f.1 (i, s) p - (t - s) * g.1 (i, s) p| ≤ (S.l i + 2) ^ k * (t - s : ℝ) ^ 2) :
    S.Moves (var (moderate_reals f.2)) (var (moderate_reals g.2)) := by
  obtain ⟨B, pB, tame⟩ := exists_within (P := P) S.κ
  refine .of_forall fun H R => ⟨_, (Slow.const B).mul (.power k), fun i s t => ?_⟩
  obtain rfl | ne := eq_or_ne t s
  · simpa using holds_zero le_rfl
  have : (t - s : ℝ) ≠ 0 := sub_ne_zero.2 (Subtype.coe_ne_coe.2 ne)
  have a := moderate_div (moderate_reals f.2) (i, s); have b := moderate_div (moderate_reals f.2) (i, t); have c := moderate_div (moderate_reals g.2) (i, s)
  have d := sub_mem (sub_mem b a) (Submodule.smul_mem _ (t - s : ℝ) c)
  have first : S.Holds (theories S.κ H R) i (X _) (B * ((S.l i + 2) ^ k * (t - s : ℝ) ^ 2)) := holds_X (by positivity) <|
    (tame (a := (S.l i + 2) ^ k * (t - s : ℝ) ^ 2) S.isBand_whole (S.div i) d (by positivity) (.of_forall fun _ p _ _ => by
    have pos := S.z_nonneg p
    grw [← h i s t p, ← abs_of_nonneg pos, ← abs_mul]; exact le_of_eq (congrArg _ (by dsimp; ring))))
  convert first.add (b := 0) ((Near.eventually_tame_null S.isBand_whole (S.div i) (.of_forall fun _ => toChow_eq.1 ?_)).filter_mono inf_le_left) using 1
  exacts [(add_sub_cancel ..).symm, by ring, by
    have sub {D u v} (a : u ∈ (whole P).Div) (b : v ∈ (whole P).Div) : (whole P).cls D (u - v) = (whole P).cls D u - (whole P).cls D v := by
      rw [eq_sub_iff_add_eq, ← cls_add (sub_mem a b) b, sub_add_cancel]
    rw [← Space.cls, sub (sub_mem b a) (Submodule.smul_mem _ _ c), sub b a, Space.cls_smul _ c]; simp [var]]

variable (S) in
def moment (t : unitInterval) : S.timed.normed →ₐ[ℝ] S.normed := S.timed.pull (·, t)

theorem Moves.eq {θ ξ} (h : S.Moves θ ξ) (zero : ξ ∈ S.timed.null) : ComplexifiedQuotient.of S.null (S.moment 1 θ) = ComplexifiedQuotient.of _ (S.moment 0 θ) := ComplexifiedQuotient.of_eq_of.2 fun Δ g pos le => nil_of_slow <| by
  filter_upwards [h, zero Δ g pos le, exists_norm (S := S) (var (moderate_comp g S.l))] with H h zero norm R
  obtain ⟨⟨c, slow, h⟩, j, norm⟩ := And.intro (h R) (norm R)
  refine ⟨_, ((Slow.power j).mul slow).add (.const 1), fun k => eventually_comap.2 ((eventually_comap.1 (zero R k)).mono fun _ zero i e => ?_)⟩
  set δ := 1 / (S.l i + 2 : ℝ) ^ k with eδ
  have pδ : 0 < δ := by positivity
  have steps (n : ℕ) : ∀ t : unitInterval, (t : ℝ) = n * δ → S.Holds (theories S.κ H R) i (X (Δ (S.l i)) * (θ.1 (i, t) - θ.1 (i, 0))) (t * (((S.l i + 2) ^ j * c i + 1) * δ)) := by
    induction n with
    | zero => simpa using holds_zero le_rfl
    | succ n ih =>
      intro t eq
      push_cast at eq
      let s : unitInterval := ⟨n * δ, by positivity, by linarith [t.2.2]⟩
      have gap : (t - s : ℝ) = δ := by dsimp only [s]; linarith
      convert ((ih s rfl).add ((h i s t).mul (norm i))).add (Holds.smul (S := S) (i := i) (zero (i, s) e) δ) using 1 <;> simp only [gap, var]
      exacts [by ring, by simp only [eq, s, ← eδ, abs_of_pos pδ]; ring]
  exact (steps ((S.l i + 2) ^ k) 1 (by push_cast [eδ]; field_simp)).mono (one_mul _).le

theorem coords_at {f} (h : f ∈ S.timed.coords) (t) : (fun i => f (i, t)) ∈ S.coords := ⟨reals_comap h.1 (·, t), reals_comap h.2 (·, t)⟩

@[simps] def triple {N A B : Type} [CommRing N] [CommRing A] [CommRing B] (f g : N →+* A) (h : N →+* B) : DualNumber N →+* A × A × DualNumber B where
  toFun x := (f x.fst, g x.fst, .inl (h x.fst) + .inr (h x.snd))
  map_one' := by simp
  map_zero' := by simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp [mul_comm]

section
variable {N A B : Type} [CommRing N] [Algebra ℝ N] [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]

theorem triple_const (f g : N →ₐ[ℝ] A) (h : N →ₐ[ℝ] B) (c : ℝ) : triple f.toRingHom g.toRingHom h.toRingHom (algebraMap ℝ _ c) = algebraMap ℂ _ c := by
  ext <;> simp [TrivSqZeroExt.algebraMap_eq_inl'] <;> rfl

omit [Algebra ℝ N] in
theorem triple_parts (f g : N →+* A) (h : N →+* B) (x y : DualNumber N) : (f x.fst + Complex.I • f y.fst, g x.fst + Complex.I • g y.fst,
    .inl (h x.fst + Complex.I • h y.fst) + .inr (h x.snd + Complex.I • h y.snd)) = triple f g h x + Complex.I • triple f g h y := by ext <;> simp

def spread (f : N →+* A) (s : Subalgebra ℝ N) (h : ∀ c : ℝ, f (algebraMap ℝ _ c) = algebraMap ℂ _ c) : Subalgebra ℂ A where
  carrier := {x | ∃ a ∈ s, ∃ b ∈ s, x = f a + Complex.I • f b}
  algebraMap_mem' c := ⟨_, s.algebraMap_mem c.re, _, s.algebraMap_mem c.im, by rw [h, h, ← algebraMap_parts]⟩
  add_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, c, _, d, f⟩ => ⟨_, add_mem a c, _, add_mem b d, by rw [e, f, map_add, map_add, smul_add, add_add_add_comm]⟩
  mul_mem' := fun ⟨_, a, _, b, e⟩ ⟨_, c, _, d, f⟩ => ⟨_, sub_mem (mul_mem a c) (mul_mem b d), _, add_mem (mul_mem a d) (mul_mem b c), by simp only [e, f, mul_parts, map_add, map_sub, map_mul]⟩
end

variable (S)
def paths : Subalgebra ℂ (S.C × S.C × DualNumber S.timed.C) where
  carrier := {x | ∃ f f', S.IsPath f f' ∧ (x.1 = S.co fun i => f (i, 0)) ∧ (x.2.1 = S.co fun i => f (i, 1)) ∧ x.2.2.fst = S.timed.co f ∧ x.2.2.snd = S.timed.co f'}
  algebraMap_mem' c := ⟨_, _, (isPath_const (one_mem _)).smul c, by
    have e {I} (S : Scope P I) : algebraMap ℂ _ c = S.co (c • 1) := by rw [map_smul, co_one, Algebra.algebraMap_eq_smul_one]
    exact ⟨e S, e S, e _, by rw [smul_zero, map_zero]; rfl⟩⟩
  add_mem' := fun ⟨_, _, h, a⟩ ⟨_, _, k, b⟩ => ⟨_, _, h.add k, by
    simp only [Prod.fst_add, Prod.snd_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, a, b, ← map_add, and_true]; exact ⟨rfl, rfl⟩⟩
  mul_mem' := by
    rintro x y ⟨f, _, h, a⟩ ⟨g, _, k, b⟩
    refine ⟨_, _, h.mul k, (congrArg₂ (· * ·) a.1 b.1).trans (co_mul (coords_at h.1 0) (coords_at k.1 0)).symm,
      (congrArg₂ (· * ·) a.2.1 b.2.1).trans (co_mul (coords_at h.1 1) (coords_at k.1 1)).symm, (congrArg₂ (· * ·) a.2.2.1 b.2.2.1).trans (co_mul h.1 k.1).symm, ?_⟩
    rw [map_add, co_mul h.1 k.2, co_mul h.2 k.1, ← a.2.2.1, ← a.2.2.2, ← b.2.2.1, ← b.2.2.2]; exact DualNumber.snd_mul ..

def ends : DualNumber S.timed.normed →+* S.A × S.A × DualNumber S.timed.A :=
  triple ((ComplexifiedQuotient.of S.null).comp (S.moment 0)).toRingHom ((ComplexifiedQuotient.of S.null).comp (S.moment 1)).toRingHom (ComplexifiedQuotient.of _).toRingHom

def flows : Subalgebra ℂ (S.A × S.A × DualNumber S.timed.A) := spread S.ends S.moving (triple_const ((ComplexifiedQuotient.of S.null).comp (S.moment 0)) ((ComplexifiedQuotient.of S.null).comp (S.moment 1)) (ComplexifiedQuotient.of _))

variable {S}
theorem IsPath.mem {f f'} (h : S.IsPath f f') : (S.co fun i => f (i, 0), S.co fun i => f (i, 1), .inl (S.timed.co f) + .inr (S.timed.co f')) ∈ S.paths := ⟨_, _, h, by simp⟩

theorem flows_const (x : S.A) : (x, x, .inl ((S.lift Prod.fst).A x)) ∈ S.flows := by
  obtain ⟨a, b, rfl⟩ := ComplexifiedQuotient.exists_eq x
  have e t a : S.moment t (S.pull _ a) = a := rfl
  exact ⟨.inl (S.pull _ a), moves_const a, .inl (S.pull _ b), moves_const b, by ext <;> simp [ends, lift_of, e]⟩

theorem a_parts {f} (h : f ∈ S.coords) : S.greens.a (S.co f) = ComplexifiedQuotient.of S.null (var (moderate_reals h.1)) + Complex.I • ComplexifiedQuotient.of S.null (var (moderate_reals h.2)) := by
  simp only [greens, co_eq h, map_add, map_smul, green_of, ← cl_eq]

theorem flows_a {x} (h : x ∈ S.paths) : (S.greens.a x.1, S.greens.a x.2.1, .inl (S.timed.greens.a x.2.2.fst) + .inr (S.timed.greens.a x.2.2.snd)) ∈ S.flows := by
  obtain ⟨f, g, ⟨a, b, k, h⟩, e⟩ := h
  refine ⟨(var (moderate_reals a.1), var (moderate_reals b.1)), moves_var (f := ⟨_, a.1⟩) (g := ⟨_, b.1⟩) fun i s t p => le_trans (by simpa using le_rfl) ((Complex.abs_re_le_norm _).trans (h i s t p)),
    (var (moderate_reals a.2), var (moderate_reals b.2)), moves_var (f := ⟨_, a.2⟩) (g := ⟨_, b.2⟩) fun i s t p => le_trans (by simpa using le_rfl) ((Complex.abs_im_le_norm _).trans (h i s t p)), ?_⟩
  rw [e.1, e.2.1, e.2.2.1, e.2.2.2, a_parts a, a_parts b, a_parts (coords_at a 0), a_parts (coords_at a 1)]
  refine .trans ?_ (triple_parts ((ComplexifiedQuotient.of S.null).comp (S.moment 0)).toRingHom ((ComplexifiedQuotient.of S.null).comp (S.moment 1)).toRingHom (ComplexifiedQuotient.of S.timed.null).toRingHom _ _)
  rfl

theorem eq_of_flows {x} (h : x ∈ S.flows) (zero : x.2.2.snd = 0) : x.1 = x.2.1 := by
  obtain ⟨a, h, b, k, rfl⟩ := h
  obtain ⟨x, y⟩ : a.snd ∈ S.timed.null ∧ b.snd ∈ S.timed.null := ComplexifiedQuotient.eq_zero_iff.1 (by simpa [ends] using zero)
  exact (congrArg₂ (· + Complex.I • ·) (Moves.eq (θ := a.fst) h x) (Moves.eq (θ := b.fst) k y)).symm

end Scope
end FormsAsCovers.Summit.Height
