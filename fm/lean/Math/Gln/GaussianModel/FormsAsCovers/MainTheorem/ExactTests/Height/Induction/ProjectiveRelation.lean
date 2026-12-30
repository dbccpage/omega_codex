import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Induction.SplitCoordinate
import Gln.GaussianModel.FormsAsCovers.MainTheorem.ExactTests.Height.Induction.Defs

noncomputable section
namespace FormsAsCovers.Summit.Height.Step
open Filter Finset Scope
open Real (exp log exp_pos)
open FormsAsCovers.Near.Copy (whole)
open Grand.Limit (Divisors)
open PowerSeries (coeff)
open scoped Matrix ComplexConjugate
variable {P I ι : Type} [Divisors P] [Fintype ι] {k : ℕ} {S : Scope P I} {c : ℝ} {G y : P → ℝ} {g : P → Matrix (Fin k) (Fin k) ℂ} {Θ : Tests.Poly P}
  {s t : Finset (Fin k)} {n : Fin k} {v w : Fin k → ℂ}

theorem sqLen_part : sqLen (part s v) = ∑ j ∈ s, ‖v j‖ ^ 2 := by simp [sqLen, part, apply_ite norm]
theorem part_univ : part univ v = v := by ext; simp [part]
theorem part_pos (ne : s.Nonempty) (h : ∀ j, v j ≠ 0) : 0 < sqLen (part s v) := sqLen_part.symm ▸ sum_pos (by simp [h]) ne
theorem zero_le_sqLen : 0 ≤ sqLen v := sum_nonneg (by simp)
theorem le_sqLen (j) : ‖v j‖ ^ 2 ≤ sqLen v := single_le_sum (f := (‖v ·‖ ^ 2)) (by simp) (mem_univ j)
theorem ray_diag (j) : ray v j j = (‖v j‖ ^ 2 / sqLen v : ℝ) := by simp [ray, Complex.mul_conj']
theorem ray_le (i j) : ‖ray v i j‖ ≤ 1 := by
  simpa [ray, abs_of_nonneg zero_le_sqLen] using div_le_one_of_le₀ (a := ‖v i‖ * ‖v j‖) (by linarith [le_sqLen (v := v) i, le_sqLen (v := v) j, sq_nonneg (‖v i‖ - ‖v j‖)]) (zero_le_sqLen (v := v))

def gap (v w : Fin k → ℂ) : ℝ := ‖v ⬝ᵥ w‖ ^ 2 / (sqLen v * sqLen w)

theorem gap_eq : ∑ i, ∑ j, ray v j i * ray w j i = gap v w := by
  simp only [gap, ray, Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_mul, ← Complex.mul_conj', dotProduct, map_sum, map_mul, mul_sum, sum_mul, sum_div]; congr! 2; ring

theorem gap_le : gap v w ≤ 1 := div_le_one_of_le₀ (by grw [dotProduct, norm_sum_le]; simpa using! sum_mul_sq_le_sq_mul_sq univ (‖v ·‖) (‖w ·‖)) (mul_nonneg zero_le_sqLen zero_le_sqLen)

def HasNearValues (x : S.C) (f : I → P → ℂ) : Prop := ∃ a ∈ S.coords, S.co a = x ∧ S.Tiny fun i p => a i p - f i p

theorem tiny_zero {f : I → P → ℂ} (h : ∀ᶠ x in S.filter, 0 < S.z x.2 → f x.1 x.2 = 0) : S.Tiny f := tiny_of_exp one_pos 0 0 (by simpa using h)

namespace HasNearValues
variable {x y : S.C} {f g : I → P → ℂ}

theorem self (m : f ∈ S.coords) : HasNearValues (S.co f) f := ⟨f, m, rfl, tiny_zero (by simp)⟩
theorem zero : HasNearValues (0 : S.C) 0 := map_zero S.co ▸ self (zero_mem _)
theorem one : HasNearValues (1 : S.C) 1 := co_one (S := S) ▸ self (one_mem _)
theorem add : HasNearValues x f → HasNearValues y g → HasNearValues (x + y) (f + g) | ⟨_, m, e, t⟩, ⟨_, m', e', t'⟩ => ⟨_, add_mem m m', by rw [map_add, e, e'], by convert tiny_add t t'; dsimp; ring⟩
theorem near (h : HasNearValues x f) (t : S.Tiny (f - g)) : HasNearValues x g := h.imp fun _ => .imp_right <| .imp_right fun k => by convert tiny_add k t; simp
theorem congr (h : HasNearValues x f) (e : ∀ᶠ x in S.filter, 0 < S.z x.2 → f x.1 x.2 = g x.1 x.2) : HasNearValues x g := h.near (tiny_zero (by simpa [sub_eq_zero] using e))
theorem eq : HasNearValues x f → HasNearValues y f → x = y := fun ⟨_, m, e, t⟩ ⟨b, m', e', t'⟩ => e ▸ e' ▸ (co_eq m m').2 <| by
  convert tiny_add t (tiny_mono (f := f - b) t' (.of_forall fun _ _ => (norm_sub_rev ..).le)); ext; simp
theorem sum {κ} {s : Finset κ} {x : κ → S.C} {f : κ → _} (h : ∀ j, HasNearValues (x j) (f j)) : HasNearValues (∑ j ∈ s, x j) fun i p => ∑ j ∈ s, f j i p := by
  simpa [sum_fn] using sum_hom_rel (s := s) (r := HasNearValues) zero fun j _ _ => (h j).add

theorem log {φ d : I → P → ℝ} (h : HasNearValues x fun i p => φ i p) (m : d ∈ S.reals) (C : ℝ) (le : ∀ᶠ x in S.filter, 0 < S.z x.2 →
    |φ x.1 x.2| ≤ C * exp (d x.1 x.2) ∧ exp (d x.1 x.2) ≤ 2 * (|φ x.1 x.2| + exp (-S.l x.1))) : ∃ f ∈ S.coords, S.HasLog f ∧ S.co f = x := by
  obtain ⟨a, ma, e, t⟩ := h
  refine ⟨a, ma, ⟨d, m, 1, fun j => ?_⟩, e⟩
  filter_upwards [le, t (j + 1), tiny_of_exp (S := S) (f := fun i _ => exp (-S.l i)) one_pos 1 0 (by simp [-Complex.ofReal_exp]) (j + 1), late C, late 2] with ⟨i, p⟩ le t small big two z
  replace t := abs_le.1 ((abs_norm_sub_norm_le _ _).trans (t z)); replace small := small z
  have : 4 * (1 / (S.l i + 2 : ℝ) ^ (j + 1)) ≤ 1 / (S.l i + 2) ^ j := by rw [pow_succ]; field_simp; linarith
  simp only [Complex.norm_real, Real.norm_eq_abs, Real.abs_exp] at t small
  exact ⟨by nlinarith [le z, exp_pos (d i p)], by nlinarith [le z, norm_nonneg (a i p)]⟩

end HasNearValues

theorem Holo.sub {κ : Type} [Fintype κ] {M N : Matrix ι ι S.C} {x η} (h : Holo M N x η) (f : κ → ι) : Holo (M.submatrix f f) (N.submatrix f f) x η :=
  ⟨⟨ray_sub h.1.1 f, ray_sub h.1.2 f, fun _ _ _ _ _ _ => h.1.3 .., h.1.4.imp (·.submatrix f) (·.submatrix f)⟩,
    ray_sub h.2.1 f, ray_sub h.2.2 f, fun _ _ _ _ _ _ => h.2.3 .., h.2.4.imp (·.submatrix f) (·.submatrix f)⟩

theorem deep {q : I → P → Prop} (h : ∀ i, ∀ᶠ L : ℕ in atTop, ∀ p, 0 < S.Δ (S.l i) p → L * S.z p < S.W p → q i p) : ∀ᶠ x in S.filter, q x.1 x.2 :=
  Scope.eventually_iff.2 (.of_forall fun _ i _ => (h i).mono fun _ h p _ => h p)

theorem inside : ∀ᶠ x in S.filter, 0 < S.Δ (S.l x.1) x.2 := deep (q := fun i p => 0 < S.Δ (S.l i) p) fun _ => .of_forall fun _ _ h _ => h

theorem beyond (f : I → ℝ) : ∀ᶠ x in S.filter, f x.1 * S.z x.2 < S.W x.2 :=
  deep (q := fun i p => f i * S.z p < S.W p) fun i => (tendsto_natCast_atTop_atTop.eventually_ge_atTop (f i)).mono fun _ le p _ => (mul_le_mul_of_nonneg_right le (z_nonneg p)).trans_lt

variable (F : Flags c S.z S.W {q | 0 < G q} g Θ)

def rows (s : Finset (Fin k)) : Matrix (Fin k) (Fin k) S.C := .of fun a b => S.co fun _ => F.A s a b
abbrev plane (s : Finset (Fin k)) := S.cl fun _ => F.x s

variable {F} (d : G ∈ (whole P).Div) (on : ∀ n q, 0 < S.Δ n q → S.z q < G q)
include on

theorem edge : ∀ᶠ x in S.filter, 0 < G x.2 := inside.mono fun _ p => (z_nonneg _).trans_lt (on _ _ p)

theorem is_rows (ne : s.Nonempty) (a b) : HasNearValues (rows F s a b) fun _ q => ray (part s (F.α q)) b a := (HasNearValues.self (F.coord_A s a b).mem).congr ((edge on).mono fun _ p z => F.A_eq p z ne a b)

theorem rows_zero (ne : s.Nonempty) {a b} (off : a ∉ s ∨ b ∉ s) : rows F s a b = 0 :=
  ((is_rows on ne a b).congr (.of_forall fun _ _ => by obtain h | h := off <;> simp [ray, part, h])).eq .zero

theorem rows_trace (ne : s.Nonempty) (sub : s ⊆ t) : ∑ j ∈ t, rows F s j j = 1 := ((HasNearValues.sum fun j => is_rows on ne j j).congr ((edge on).mono fun _ p z => by
  simp only [ray_diag, ← Complex.ofReal_sum, ← sum_div]
  rw [sum_subset (subset_univ t) fun j _ o => by simp [part, mt (@sub j) o], ← sqLen, div_self (part_pos ne fun j => ((F.ne p z).2 j).1).ne']; rfl)).eq .one

theorem sum_rows {β} [AddCommMonoid β] (ne : s.Nonempty) (sub : s ⊆ t) (φ : S.C → Fin k → Fin k → β) (z : ∀ a b, φ 0 a b = 0) :
    ∑ a ∈ t, ∑ b ∈ t, φ (rows F s a b) a b = ∑ a, ∑ b, φ (rows F s a b) a b := by
  rw [← sum_product', ← sum_product']; exact sum_subset (subset_univ _) fun x _ o => by rw [rows_zero on ne (by grind), z]

theorem mixed_rows (ne : s.Nonempty) (sub : s ⊆ t) {f : ι → Fin k} (e : ∀ φ : _ → S.A, ∑ i, φ (f i) = ∑ j ∈ t, φ j) (N) :
    mixed S.greens.a ((rows F s).submatrix f f) (N.submatrix f f) = mixed S.greens.a (rows F s) N :=
  .trans (by simp only [← e]; rfl) (sum_rows on ne sub (fun x a b => S.greens.a x * S.greens.a (N b a)) (by simp))

include d in
theorem holo {N η} (h : F.Shows N η) (ne : s.Nonempty) : Holo (rows F s) (.of fun a b => S.co (N a b)) (plane F s) (S.cl η) := by
  have key {I} {S : Scope P I} {F : Flags c S.z S.W {q | 0 < G q} g Θ} {N η} (on : ∀ n q, 0 < S.Δ n q → S.z q < G q) (h : F.Shows N η) :
      Rays (rows F s) (.of fun a b => S.co (N a b)) (plane F s) (S.cl η) :=
    have star {N η} (h : F.Shows N η) (a b) : star (S.co (N a b)) = S.co (N b a) := (co_star (h.1 a b)).symm.trans <| ((HasNearValues.self (star_mem (h.1 a b))).congr <| (edge on).mono fun x p z => by
      obtain ⟨v, -, _, e⟩ := h.eq x.1; simp [(e _ p z).2, ray, mul_comm]).eq (.self (h.1 b a))
    have on n q p := (on n q p).le
    ⟨((F.shows_A ne).isRay d on).2, (h.isRay d on).1, (F.shows_A ne).agree d on h, .ext (star (F.shows_A ne)), .ext fun _ _ => star h ..⟩
  refine ⟨key on h, ?_⟩
  convert key (S := S.timed) (F := F) (N := fun a b x => N a b x.1) on ⟨fun a b => ⟨reals_comap (h.1 a b).1 _, reals_comap (h.1 a b).2 _⟩, moderate_comp h.2 _, (h.3 ·.1)⟩
  exacts [Matrix.ext fun a b => (up S).co (F.coord_A s a b).mem, Matrix.ext fun a b => (up S).co (h.1 a b), (up S).cl (moderate_const (F.div_x s)), (up S).cl h.2]

theorem plane_single (n) : plane F {n} = 0 := cl_flat (F.div_x _) (fun _ _ p => (z_nonneg _).trans_lt (on _ _ p)) (F.flat_x n).1 (F.flat_x n).2

omit on in
theorem exp_plane {q} (p : 0 < G q) (z : 0 < S.z q) (a : s.Nonempty) (b : t.Nonempty) : exp ((F.x s q - F.x t q) / S.z q) = sqLen (part s (F.α q)) / sqLen (part t (F.α q)) := by
  have ne j := ((F.ne p z).2 j).1
  rw [F.x_eq p z a, F.x_eq p z b, ← mul_sub, mul_div_cancel_left₀ _ z.ne', add_sub_add_right_eq_sub, Real.exp_sub, Real.exp_log (part_pos a ne), Real.exp_log (part_pos b ne)]

omit on in
theorem plane_insert {q} (p : 0 < G q) (z : S.z q = 0) (ne : s.Nonempty) : F.x (insert n s) q = max (F.x {n} q) (F.x s q) := by
  rw [F.x_max p z (insert_nonempty ..), sup'_insert ne, F.x_max p z ne]

def last (t : Finset (Fin k)) (n : Fin k) (o : Option t) : Fin k := o.elim n Subtype.val

omit on in
theorem sum_last {β} [AddCommMonoid β] (off : n ∉ t) (φ : _ → β) : ∑ i, φ (last t n i) = ∑ j ∈ insert n t, φ j := by simp [last, off, sum_attach]

theorem split {N η} (ne : s.Nonempty) (sub : s ⊆ t) (off : n ∉ t) (h : ∀ {s}, s.Nonempty → Holo (rows F s) N (plane F s) η) (trace : ∑ j ∈ insert n t, N j j = 1)
    (shell : (rows F (insert n s) * N).trace = 0) (log : ∃ f ∈ S.coords, S.HasLog f ∧ S.co f = ∑ j ∈ t, N j j) :
    Split ((rows F (insert n s)).submatrix (last t n) (last t n)) (N.submatrix (last t n) (last t n)) ((rows F s).submatrix (↑) (↑)) (plane F (insert n s)) (plane F s) η (F.x {n} - F.x s) := by
  have all := insert_nonempty n s; have sub' := insert_subset_insert n sub; have out := mt (@sub n) off
  have ratio {q} (p : 0 < G q) (z : 0 < S.z q) : soft ((F.x {n} q - F.x s q) / S.z q) = (F.x (insert n s) q - F.x s q) / S.z q := Real.exp_injective <| by
    rw [exp_soft, exp_plane p z all ne, exp_plane p z (singleton_nonempty n) ne, one_add_div (part_pos ne fun j => ((F.ne p z).2 j).1).ne']; simp [sqLen_part, out, add_comm]
  refine ⟨((h all).sub _).1, (h ne).sub _, ⟨(sum_last off fun j => rows F _ j j).trans (rows_trace on all sub'), (sum_last off fun j => N j j).trans trace,
      (sum_coe_sort t fun j => rows F s j j).trans (rows_trace on ne sub)⟩, .trans (by simp only [← sum_last off]; rfl) ((sum_rows on all sub' (fun x a b => x * N b a) (by simp)).trans shell),
    sub_mem (F.div_x _) (F.div_x _), by rw [show (S.cl fun _ => F.x {n} - F.x s) = plane F {n} - plane F s from map_sub S.cl _ _, plane_single on, zero_sub, neg_neg], ?_,
    ⟨_, sub_mem (F.div_x (insert n s)) (F.div_x s), eq_add_of_sub_eq' (map_sub S.cl _ _).symm, (edge on).mono fun x p => ?_⟩, by rwa [← sum_coe_sort] at log⟩
  · obtain ⟨a, m, e, tiny⟩ : HasNearValues (∑ j ∈ s, rows F (insert n s) j j) fun _ q => exp (-soft ((F.x {n} q - F.x s q) / S.z q)) := (HasNearValues.sum fun j => is_rows on all j j).congr <| (edge on).mono fun _ p z => by
      simp only [ray_diag, ← Complex.ofReal_sum, ← sum_div, Real.exp_neg, ratio p z, exp_plane p z all ne, inv_div, sqLen_part (s := s)]; simp +contextual [part]
    refine ⟨a, m, tiny, Matrix.ext fun i j => (is_rows on all i j).eq ⟨_, mul_mem m (F.coord_A s i j).mem, co_mul m (F.coord_A s i j).mem, tiny_mono tiny ((edge on).mono fun x p z => ?_)⟩⟩
    refine .trans (le_of_eq ?_) (mul_le_of_le_one_right (norm_nonneg _) (ray_le (v := part s (F.α x.2)) j i))
    have pos := Complex.ofReal_ne_zero.2 (part_pos ne fun j => ((F.ne p z).2 j).1).ne'
    have same (i : t) : part (insert n s) (F.α x.2) i = part s (F.α x.2) i := by simp [part, ne_of_mem_of_not_mem i.2 off]
    simp only [← norm_mul, Pi.mul_apply, F.A_eq p z ne, Real.exp_neg, ratio p z, exp_plane p z all ne, ray, same]; congr 1; push_cast; field_simp
  split_ifs with z
  · simp [plane_insert p z ne, ← max_sub_sub_right]
  dsimp; rw [ratio p ((z_nonneg _).lt_of_ne' z), mul_div_cancel₀ _ z]

include d in
theorem projective {o} (ne : s.Nonempty) (off : o ∉ s) : ∀ j ≥ #s, coeff j (chern (S.greens.a 1) (plane F s) 0 0) = 0 := by
  induction ne using Nonempty.cons_induction with
  | singleton n =>
    have : logLin (0 : S.A) = 0 := by ext (_ | j) <;> simp [logLin]
    simp +contextual [plane_single on, chern, harmonic, lin, this, Nat.one_le_iff_ne_zero]
  | cons n s out ne ih =>
    rw [card_cons]; rw [cons_eq_insert] at off ⊢
    rintro (_ | j) le
    · omega
    have off' := mt mem_insert_of_mem off
    have last' : n ∉ insert o s := by grind
    let N : Matrix _ _ S.C := (Matrix.vecMulVec (Pi.single o (1 : ℂ)) (Pi.single o 1)).map (· • 1)
    have val a b : N a b = if b = o then if a = o then 1 else 0 else 0 := by simp [N, Matrix.vecMulVec, Pi.single_apply]
    have h {s} (ne : Finset.Nonempty s) : Holo (rows F s) N (plane F s) 0 := by
      have one {I} {S : Scope P I} {M N : Matrix _ _ S.C} {x η} (h : Rays M N x η) : Rays M ((Matrix.vecMulVec (Pi.single o (1 : ℂ)) (Pi.single o 1)).map (· • 1)) x 0 :=
        ⟨h.1, ray_const _, agree_const _ _, h.4.1, .ext fun a b => by simp [Matrix.vecMulVec, Pi.single_apply]; split_ifs <;> simp⟩
      refine (holo d on F.shows_B ne).imp one fun h => ?_
      convert one h using 1; exacts [by ext; simp [N], map_zero _]
    have zero (M) : mixed S.greens.a M N = 0 := sum_eq_zero fun _ _ => sum_eq_zero fun _ _ => by simp [N, mul_comm _ (S.greens.a 1), S.greens.one]
    have := (split on ne (subset_insert o s) last' h (by simp [val]) (by simpa [Matrix.trace, Matrix.mul_apply, val] using rows_zero on (insert_nonempty ..) (.inl off))
      ⟨1, one_mem _, ⟨0, zero_mem _, 0, fun _ => .of_forall fun _ _ => by simp; positivity⟩, by simp [val, co_one]⟩).far (j := j) (zero_mem _) (map_zero _) (by simp [last, val]; grind)
      (sum_eq_zero fun a _ => sum_eq_zero fun b _ => by dsimp [last]; rw [val]; split_ifs with e <;> simp [*, rows_zero on ne (.inl off')]) (by rwa [Fintype.card_coe, card_insert_of_notMem off']) fun i big => by
        rw [Matrix.submatrix_submatrix, show last _ n ∘ some = Subtype.val from rfl, mixed_rows on ne (subset_insert o s) (sum_coe_sort _), zero]; exact ih off' i (by omega)
    rwa [mixed_rows on (insert_nonempty ..) (insert_subset_insert n (subset_insert o s)) (sum_last last'), zero] at this

end FormsAsCovers.Summit.Height.Step
