import Gln.GaussianModel.AllRanks.Complexes.NullClasses
import Gln.GaussianModel.AllRanks.Complexes.CurveCohomology

noncomputable section
namespace Grand
open RamanujanBound RamanujanBound.Axes Toric Filter GradedComplexes Function Finset
open Chow (of)

variable {E : Type} [AddCommGroup E] {H P Δ : Val E → ℝ} {ι : Type} [Fintype ι] {L : ι → Val E → ℝ}

namespace ToricAlg
variable (𝒜 : ToricAlg E)

def Vanishes (H : Val E → ℝ) (Z : Set ((Val E → ℝ) × 𝒜.A)) (P : Val E → ℝ) (a : 𝒜.A) : Prop :=
  ∃ (Q : _) (n : ℕ), IsPolytope Q ∧ IsPolytope (n • H - Q) ∧
    ∀ φ, lin φ ≤ Q → 𝒜.unit φ * a ∈ AddSubgroup.closure {z | ∃ s ∈ Z, ∃ b ∈ full 𝒜.sec (Q + P - s.1), s.2 * b = z}

def cen (P : Val E → ℝ) : Set 𝒜.A := {a | a ∈ 𝒜.sec P ∧ ∀ b, Commute a b}

def Divides (H : Val E → ℝ) (Z : Set ((Val E → ℝ) × 𝒜.A)) (P Q : Val E → ℝ) : Prop :=
  ∃ x ∈ 𝒜.cen P, ∃ y ∈ 𝒜.cen P, ∃ w ∈ 𝒜.cen Q, ∃ q ∈ 𝒜.sec Q,
    𝒜.Vanishes H (insert (Q, w) (insert (P, x) Z)) 0 1 ∧ 𝒜.Vanishes H (insert (Q, w) (insert (P, y) Z)) 0 1 ∧
    𝒜.Vanishes H (insert (P, x) Z) Q q ∧ 𝒜.Vanishes H (insert (Q, q) (insert (P, y) Z)) 0 1

end ToricAlg

namespace GradedComplexes
variable {𝒜 : ToricAlg E} {X : Fan E} {Z : Set ((Val E → ℝ) × 𝒜.A)} {W : Set (Form (graded 𝒜 X.G))}

theorem exists_pow_mem_of_ample (h : ExactFrom 𝒜.sec Δ) (m : Δ ∈ X.G) {I : Ideal (Rees (filt 𝒜 X.G))} (i : ∀ i, ∃ n : ℕ, (axes 𝒜 X).x i ^ n ∈ I)
    (w : Form (graded 𝒜 X.G)) (p : IsPolytope (w.g - X.h).1) : ∃ n : ℕ, w.x ^ n ∈ I := by
  obtain ⟨n, i⟩ := (eventually_all.2 fun j => (i j).elim fun n m => (eventually_ge_atTop n).mono fun _ => I.pow_mem_of_pow_mem m).exists
  obtain ⟨k, -, d⟩ := X.mem_iff.1 (add_mem m (∑ _ : Fin (X.r + 1 + 1), n • X.h).2)
  let u : AddChar E (Subring.center 𝒜.A) := ⟨fun φ => ⟨𝒜.unit φ, Subring.mem_center_iff.2 fun a => (𝒜.central φ a).symm⟩,
    Subtype.ext 𝒜.unit.map_zero_eq_one, fun _ _ => Subtype.ext (𝒜.unit.map_add_eq_mul ..)⟩
  replace p := d.add (p.nsmul k)
  have big (T : Finset (Fin (X.r + 1 + 1))) := (h.polytope.add p).add (.sum (s := T) fun _ _ => X.polytope.nsmul n)
  obtain ⟨b, mem, e⟩ := h.koszul u (fun φ P p x m => (add_comm (lin φ) P ▸ 𝒜.mul_mem (isPolytope_lin φ) p (𝒜.unit_mem φ) m :))
    (φ := fun j => n • X.x j) (fun _ => X.polytope.nsmul n) (fun j v => (map_nsmul v ..).trans_le (nsmul_le_nsmul_right (X.le j v) n))
    (fun v => (X.exists_eq v).imp fun _ e => by simp [e]) p (c := Pi.single univ (Rees.val _ (w.x ^ k)))
    (fun T => by
      obtain rfl | ne := eq_or_ne T univ
      · rw [Pi.single_eq_same, ← full_eq (N := 𝒜.sec) (big _) fun _ q => h.mono q (big _)]
        exact full_mono (N := 𝒜.sec) (D := (k • w.g).1) (le_of_eq (by push_cast; module)) (Rees.val_mem (w.pow_mem k rfl))
      · simp [ne])
    (funext fun T => sum_eq_zero fun j _ => by simp [show T.erase j ≠ univ from fun e => T.notMem_erase j (e ▸ mem_univ j)])
  have mem j : b (univ.erase j) ∈ filt 𝒜 X.G (k • w.g - n • X.h) :=
    le_full (N := 𝒜.sec) (big _) (le_of_eq (by rw [sum_erase_eq_sub (mem_univ j)]; push_cast; module)) (mem _)
  refine ⟨k, (congrArg (· ∈ I) ?_).mp (I.sum_mem (t := univ) fun j _ => zsmul_mem (I.mul_mem_left (Rees.of _ _ _ (mem j)) (i j)) (Koszul.sign j univ))⟩
  refine Rees.ext (sum_mem fun j _ => zsmul_mem ?_ _) (w.pow_mem k (sub_add_cancel _ (n • X.h)).symm) (.trans ?_ ((congrFun e univ).trans (Pi.single_eq_same ..)))
  · exact SetLike.mul_mem_graded (Rees.of_mem ..) (SetLike.pow_mem_graded _ (Rees.of_mem ..))
  · simp only [map_sum, map_zsmul, map_mul, map_pow, Rees.val_of, ← AddChar.map_nsmul_eq_pow, ← (𝒜.central _ _).eq]; rfl

theorem pow_mem_of_vanishes {D : X.G} {q} (mq : q ∈ graded 𝒜 X.G D) (h : 𝒜.Vanishes H Z D (Rees.val _ q)) (m : H ∈ X.G) (I : AddSubgroup (Rees (filt 𝒜 X.G)))
    (right : ∀ a ∈ I, ∀ b, a * b ∈ I) (l : ∀ s ∈ Z, ∃ g, ∃ x ∈ graded 𝒜 X.G g, x ∈ I ∧ s = (g.1, Rees.val _ x)) :
    ∃ J : Ideal _, (∀ a ∈ J, q * a ∈ I) ∧ ∀ i, ∃ n : ℕ, (axes 𝒜 X).x i ^ n ∈ J := by
  obtain ⟨Q, n, p, d, h⟩ := h
  lift Q to X.G using X.mem_of_sub (nsmul_mem m n) p d
  refine ⟨⟨⟨⟨{a | ∀ c, q * (c * a) ∈ I}, fun a b c => by simpa only [mul_add] using add_mem (a c) (b c)⟩, by simp⟩,
    fun b _ a c => by simpa only [mul_assoc, smul_eq_mul] using a (c * b)⟩, fun a m => by simpa using m 1, exists_pow_mem 𝒜 X Q p fun φ k c => ?_⟩
  obtain ⟨x, ⟨a, b⟩, e⟩ := (AddSubgroup.closure_le ((graded 𝒜 X.G (Q + D) ⊓ I).map (Rees.val _).toAddMonoidHom)).2 (by
    rintro _ ⟨s, m, b, k, rfl⟩
    obtain ⟨g, x, a, i, rfl⟩ := l s m
    exact ⟨x * .of _ (Q + D - g) b k, ⟨(congrArg (_ ∈ graded 𝒜 X.G ·) (add_sub_cancel g _)).mp (SetLike.mul_mem_graded a (Rees.of_mem ..)), right _ i _⟩, by simp⟩) (h φ k)
  obtain rfl : x = (unitForm 𝒜 Q φ k).x * q := Rees.ext a (SetLike.mul_mem_graded (Rees.of_mem ..) mq) (by simpa using e)
  rw [← (unitForm 𝒜 Q φ k).central, ← mul_assoc, ← (unitForm 𝒜 Q φ k).central]; exact right _ b c

def SectionsComeFromForms (Z : Set ((Val E → ℝ) × 𝒜.A)) (W : Set (Form (graded 𝒜 X.G))) : Prop := ∀ s ∈ Z, ∃ y ∈ W, s = (y.g.1, Rees.val _ y.x)

abbrev cenForm {P : X.G} (p : IsPolytope P.1) {a} (h : a ∈ 𝒜.cen P) := secForm 𝒜 P a (le_full (N := 𝒜.sec) p le_rfl h.1) h.2

theorem SectionsComeFromForms.insert (n : SectionsComeFromForms Z W) {P : X.G} (p : IsPolytope P.1) {a} (h : a ∈ 𝒜.cen P) : SectionsComeFromForms (insert (P.1, a) Z) (insert (cenForm p h) W) :=
  Set.forall_mem_insert.2 ⟨⟨_, .inl rfl, by simp⟩, fun s m => (n s m).imp fun _ => .imp_left .inr⟩

instance : (Ideal.span (Form.x '' W)).IsTwoSided := ⟨fun b h => Submodule.span_induction
  (by rintro _ ⟨y, m, rfl⟩; exact (y.central b).eq ▸ Ideal.mul_mem_left _ b (Ideal.subset_span ⟨y, m, rfl⟩)) (by simp)
  (fun _ _ _ _ p q => by rw [add_mul]; exact add_mem p q) (fun c _ _ p => by rw [smul_mul_assoc]; exact Ideal.mul_mem_left _ c p) h⟩

theorem SectionsComeFromForms.pow_mem (n : SectionsComeFromForms Z W) {D : X.G} {q} (mq : q ∈ graded 𝒜 X.G D) (h : 𝒜.Vanishes H Z D (Rees.val _ q)) (m : H ∈ X.G) :
    ∃ J : Ideal _, (∀ a ∈ J, q * a ∈ Ideal.span (Form.x '' W)) ∧ ∀ i, ∃ n : ℕ, (axes 𝒜 X).x i ^ n ∈ J :=
  pow_mem_of_vanishes mq h m (Ideal.span (Form.x '' W)).toAddSubgroup (fun _ m b => Ideal.mul_mem_right b _ m)
    fun s m => let ⟨y, m, e⟩ := n s m; ⟨_, _, y.mem, Ideal.subset_span ⟨y, m, rfl⟩, e⟩

theorem SectionsComeFromForms.noZero (n : SectionsComeFromForms Z W) (h : 𝒜.Vanishes H Z 0 1) (m : H ∈ X.G) : (axes 𝒜 X).NoZero (Form.x '' W) :=
  let ⟨_, a, b⟩ := n.pow_mem (SetLike.one_mem_graded _) (by rwa [map_one]) m
  fun i => (b i).imp fun _ m => by simpa only [one_mul] using a _ m

theorem SectionsComeFromForms.divides (n : SectionsComeFromForms Z W) (ex : ExactFrom 𝒜.sec Δ) (d : Δ ∈ X.G) {P Q : X.G} (h : 𝒜.Divides H Z P Q) (m : H ∈ X.G) (p : IsPolytope P.1)
    (ample : IsPolytope (Q - X.h).1) : Divides (axes 𝒜 X) W P Q := by
  obtain ⟨x, hx, y, hy, w, hw, q, mq, nx, ny, vx, vy⟩ := h
  have k : IsPolytope Q.1 := by simpa using ample.add X.polytope
  obtain ⟨q, hq, rfl⟩ : ∃ x ∈ graded 𝒜 X.G Q, Rees.val _ x = q := ⟨_, Rees.of_mem (F := filt 𝒜 X.G) Q _ (le_full (N := 𝒜.sec) k le_rfl mq), Rees.val_of ..⟩
  refine ⟨cenForm p hx, cenForm p hy, cenForm k hw, q, rfl, rfl, rfl, hq, ((n.insert p hx).insert k hw).noZero nx m, ((n.insert p hy).insert k hw).noZero ny m, ?_, ?_⟩
  · obtain ⟨J, a, b⟩ := (n.insert p hx).pow_mem hq vx m
    exact (exists_pow_mem_of_ample ex d b (cenForm k hw) ample).imp fun _ => a _
  let I := Ideal.span (Form.x '' Insert.insert (cenForm p hy) W)
  obtain ⟨J, a, b⟩ := pow_mem_of_vanishes (SetLike.one_mem_graded _) (by rwa [map_one]) m ((AddMonoidHom.mulLeft q).range ⊔ I.toAddSubgroup)
    (fun a k b => by
      obtain ⟨_, ⟨c, rfl⟩, z, m, rfl⟩ := AddSubgroup.mem_sup.1 k
      exact AddSubgroup.mem_sup.2 ⟨_, ⟨c * b, rfl⟩, _, I.mul_mem_right b m, by simp [add_mul, mul_assoc]⟩)
    (Set.forall_mem_insert.2 ⟨⟨_, _, hq, AddSubgroup.mem_sup_left ⟨1, mul_one q⟩, rfl⟩, fun s m =>
      let ⟨y, m, e⟩ := n.insert p hy s m; ⟨_, _, y.mem, AddSubgroup.mem_sup_right (Ideal.subset_span ⟨y, m, rfl⟩), e⟩⟩)
  refine (exists_pow_mem_of_ample ex d b (cenForm k hw) ample).imp fun _ m => ?_
  obtain ⟨_, ⟨c, rfl⟩, z, m, e⟩ := AddSubgroup.mem_sup.1 (a _ m)
  exact ⟨c, (congrArg (· ∈ I) (eq_sub_of_add_eq' (e.trans (one_mul _)))).mp m⟩

theorem Fan.eq_top (S : AddSubgroup X.G) (h : ∀ a : X.G, IsPolytope a.1 → ∃ b ∈ S, a + b ∈ S) (g) : g ∈ S := by
  have k a p : a ∈ S := let ⟨_, m, n⟩ := h a p; (add_mem_cancel_right m).1 n
  obtain ⟨n, p⟩ := (X.eventually_polytope g).exists
  exact (add_mem_cancel_right (nsmul_mem (k _ X.polytope) n)).1 (k _ p)

theorem eq_of_strip {G : Type} [AddCommGroup G] (f deg : G →+ ℝ) {e : G} (pos : 0 < deg e) {C} (h : ∀ g, 0 ≤ deg g → deg g ≤ deg e → |f g| ≤ C) (g) :
    f g = deg g / deg e * f e := by
  by_contra ne
  obtain ⟨n, l⟩ := exists_lt_nsmul (abs_sub_pos.2 ne) (C + |f e|)
  obtain ⟨k, ⟨a, b⟩, -⟩ := existsUnique_zsmul_near_of_pos' pos (n • deg g)
  have h := h (n • g - k • e) (by simpa using a) (by simpa using b.le)
  have k : |(n • deg g - k • deg e) / deg e * f e| ≤ |f e| := by grw [abs_mul, abs_of_nonneg (by positivity), b, div_self pos.ne', one_mul]
  refine l.not_ge (le_trans (le_of_eq ?_) ((abs_sub ..).trans (add_le_add h k)))
  rw [← abs_nsmul]; congr 1; simp; field_simp; ring

theorem X_sub_mem_nullOn (L : List X.G) (deg : X.G →+ ℝ) {e : X.G} (p : IsPolytope e.1) (pos : 0 < deg e)
    (h : ∀ S : Finset X.G, ∃ g : List (Form _), g.map (·.g) = L ∧ ∀ a ∈ S, ∀ b ∈ S, IsPolytope a.1 → IsPolytope (b - X.h).1 → deg a ≤ deg b →
      Divides (axes 𝒜 X) {y | y ∈ g} a (b + e)) (D : X.G) :
    (.X D - (deg D / deg e) • .X e) * (L.map .X).prod ∈ nullOn (axes 𝒜 X) W := fun P c => by
  obtain ⟨C, k⟩ := c.curve L (e + e)
  have big (a b : X.G) : ∀ᶠ n : ℕ in atTop, deg a ≤ deg (b + n • e) := by
    simpa only [map_add, map_nsmul, id] using (tendsto_atTop_add_const_left _ (deg b) (tendsto_id.atTop_nsmul_const pos)).eventually_ge_atTop (deg a)
  have ample {a : X.G} (q : IsPolytope a.1) (n : ℕ) : IsPolytope (a + X.h + n • e - X.h).1 := by
    rw [add_right_comm, add_sub_cancel_right]; exact q.add (p.nsmul n)
  obtain ⟨Q, ξ, q, w⟩ : ∃ (Q : PolyFun X.G) (ξ : MvPolynomial X.G ℝ), L.foldr fwdDiff P = Q ∧ ((L.map .X).prod : MvPolynomial X.G ℝ) • P = ξ • Q := by
    clear k h
    induction L with
    | nil => exact ⟨P, 1, rfl, rfl⟩
    | cons g L ih =>
      obtain ⟨Q, ξ, a, b⟩ := ih
      obtain ⟨ζ, e⟩ := Q.exists_X_smul_eq g
      exact ⟨.delta g Q, ξ * _, by simp [a], by rw [List.map_cons, List.prod_cons, mul_smul, b, smul_comm, e, mul_smul]⟩
  rw [q] at k
  let per (f : X.G → ℝ) : AddSubgroup X.G := ⟨⟨⟨{a | Periodic f a}, Periodic.add_period⟩, periodic_with_period_zero f⟩, Periodic.neg⟩
  have aff (a) : ∀ b, b ∈ per (fwdDiff a Q) := Fan.eq_top _ fun b q => ⟨0, zero_mem _, fun c => by
    suffices a ∈ per (fwdDiff b Q) by have := this c; simp only [fwdDiff, add_zero, add_right_comm c b] at *; linarith
    have k {a : X.G} (r : IsPolytope a.1) : ∀ᶠ n : ℕ in atTop, a + X.h + n • e + e ∈ per (fwdDiff b Q) := (big b (a + X.h)).mono fun n l =>
      let ⟨g, w, d⟩ := h {b, a + X.h + n • e}
      (k g w).1 _ _ (d _ (by simp) _ (by simp) q (ample r n) l)
    refine Fan.eq_top _ (fun a r => ?_) a
    obtain ⟨n, u, v⟩ := ((k (a := 0) .zero).and (k r)).exists
    exact ⟨_, u, by simpa only [zero_add, add_assoc] using v⟩⟩
  let f : X.G →+ ℝ := .mk' (fun a => Q a - Q 0) fun a b => by have := aff b a 0; simp only [fwdDiff, zero_add] at this; linarith
  have add a b : Q (a + b) = Q a + f b := by have := f.map_add a b; simp only [f, AddMonoidHom.mk'_apply] at *; linarith
  have der (g a) : ((.X g : MvPolynomial X.G ℝ) • Q) a = f g :=
    (PolyFun.X_smul_apply (p := .C (Q a) + .X * .C (f g)) fun k => by rw [add, map_nsmul]; simp [-Polynomial.X_mul_C]).trans (by simp)
  suffices (.X D - (deg D / deg e) • .X e : MvPolynomial X.G ℝ) • Q = 0 by rw [mul_smul, w, smul_comm, this, smul_zero]
  ext a
  simp only [sub_smul, smul_assoc, PolyFun.coe_sub, PolyFun.coe_smul, Pi.sub_apply, Pi.smul_apply, der]
  refine sub_eq_zero.2 (eq_of_strip f deg pos (C := C) (fun g lo hi => ?_) D)
  obtain ⟨a, u, v, l⟩ : ∃ a, IsPolytope (g + a - X.h).1 ∧ IsPolytope (a - X.h).1 ∧ deg (e + e) ≤ deg a := by
    obtain ⟨m, r⟩ := (X.eventually_polytope g).exists
    obtain ⟨n, l⟩ := (big (e + e) (m • X.h + X.h)).exists
    exact ⟨_, by simpa only [add_assoc] using ample r n, ample (a := m • X.h) (X.polytope.nsmul m) n, l⟩
  have up {a : X.G} (u : IsPolytope (a - X.h).1) : IsPolytope (a + e).1 ∧ IsPolytope (a + e + e - X.h).1 :=
    ⟨.add (by simpa using u.add X.polytope) p, by rw [add_assoc, add_sub_right_comm]; exact u.add (p.add p)⟩
  obtain ⟨y, w, d⟩ := h {e + e, a, a + e, a + e + e, g + a, g + a + e, g + a + e + e}
  have := (k y w).2 (g + a + e) (a + e) (add_assoc _ e e ▸ d _ (by simp) _ (by simp) (up u).1 (up v).2 (by simp only [map_add]; linarith))
    (d _ (by simp) _ (by simp) (p.add p) v l) (add_assoc _ e e ▸ d _ (by simp) _ (by simp) (up v).1 (up u).2 (by simp only [map_add]; linarith))
    (d _ (by simp) _ (by simp) (p.add p) u (by rw [deg.map_add g]; linarith))
  rwa [add_assoc, add_comm g, add, add_sub_cancel_left] at this

end GradedComplexes

namespace ToricAlg
variable {𝒜 : ToricAlg E}

theorem prod_mem_null (p : ∀ i, IsPolytope (L i)) {g : ι → 𝒜.A} (c : ∀ i, g i ∈ 𝒜.cen (L i)) (t : IsToric H)
    (h : 𝒜.Vanishes H (.range fun i => (L i, g i)) 0 1) : ∏ i, of (L i) ∈ 𝒜.null := by
  obtain ⟨X, m, l⟩ := ((eventually_mem t).and (eventually_all.2 fun i => eventually_mem (p i).toric)).exists
  lift L to ι → X.G using l
  simpa [null] using cls_mem_nullAt (Z := ∅) (prod_mem_nullOn univ (fun i => cenForm (p i) (c i))
    (SectionsComeFromForms.noZero (Set.forall_mem_range.2 fun i => ⟨_, ⟨i, mem_univ i, rfl⟩, by simp⟩) h m))

theorem mul_prod_mem_null (p : ∀ i, IsPolytope (L i)) (deg : Chow E →ₗ[ℝ] ℝ) (d : IsPolytope Δ) (pos : 0 < deg (of Δ)) (t : IsToric H)
    (h : ∀ S : Finset (Val E → ℝ), (∀ P ∈ S, IsPolytope P) → ∃ g : ι → 𝒜.A, (∀ i, g i ∈ 𝒜.cen (L i)) ∧
      ∀ P ∈ S, ∀ Q ∈ S, deg (of P) ≤ deg (of Q) → 𝒜.Divides (H + ∑ P ∈ S, P) (.range fun i => (L i, g i)) P (Q + Δ))
    {ζ} (m : ζ ∈ Submodule.span ℝ (.range of)) (z : deg ζ = 0) : ζ * ∏ i, of (L i) ∈ 𝒜.null := by
  suffices ∀ D : Val E → ℝ, (of D - (deg (of D) / deg (of Δ)) • of Δ) * ∏ i, of (L i) ∈ 𝒜.null by
    suffices (ζ - (deg ζ / deg (of Δ)) • of Δ) * ∏ i, of (L i) ∈ 𝒜.null by simpa [z]
    refine Submodule.span_induction (Set.forall_mem_range.2 this) (by simp) (fun _ _ _ _ a b => ?_) (fun c _ _ a => ?_) m
    · rw [map_add, add_div, add_smul, add_sub_add_comm, add_mul]; exact add_mem a b
    · rw [map_smul, smul_eq_mul, mul_div_assoc, mul_smul, ← smul_sub, smul_mul_assoc]; exact 𝒜.null.smul_of_tower_mem c a
  intro D
  by_cases k : IsToric D; swap
  · simp [Chow.of_eq_zero_of_not_isToric k]
  obtain ⟨Δ', ex⟩ := 𝒜.exact
  refine (eventually_const (f := fine (E := E))).1 ?_
  filter_upwards [eventually_mem t, eventually_mem k, eventually_mem d.toric, eventually_mem ex.polytope.toric,
    eventually_all.2 fun i => eventually_mem (p i).toric] with X mH mD mΔ mΔ' mL
  lift L to ι → X.G using mL
  lift Δ to X.G using mΔ
  have := cls_mem_nullAt (𝒜 := 𝒜) (Z := ∅) <| X_sub_mem_nullOn (univ.toList.map L) (.mk' (fun D => deg (of D.1)) fun a b => by
    simp [Chow.of_add (X.toric a) (X.toric b)]) d pos (fun S => ?_) ⟨D, mD⟩
  · simpa [null, Function.comp_def] using this
  classical
  obtain ⟨g, c, h⟩ := h ((S.image Subtype.val).filter IsPolytope) fun _ m => (mem_filter.1 m).2
  refine ⟨univ.toList.map fun i => cenForm (p i) (c i), List.map_map .., fun a ma b mb u v l => ?_⟩
  exact SectionsComeFromForms.divides (Set.forall_mem_range.2 fun i => ⟨cenForm (p i) (c i), List.mem_map_of_mem (f := fun i => cenForm (p i) (c i)) (by simp), by simp⟩) ex mΔ'
    (h a (mem_filter.2 ⟨mem_image_of_mem _ ma, u⟩) b (mem_filter.2 ⟨mem_image_of_mem _ mb, by simpa using v.add X.polytope⟩) l)
    (add_mem mH (sum_mem fun _ m => by obtain ⟨a, -, rfl⟩ := mem_image.1 (mem_filter.1 m).1; exact a.2))
    u (add_sub_right_comm b .. ▸ v.add d)

end ToricAlg
end Grand
