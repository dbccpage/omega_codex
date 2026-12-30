import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TateBall
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRing.TorusIdentityTheorem
open Filter Topology
noncomputable section
namespace ArtinSoluble.L.Blk.Dens
open Chars

section
variable {X Y F U V W κ n : Type} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup V] [Module F V] [AddCommGroup W] [Module F W]

inductive IsVectorFunctionOver (A : Subalgebra F (X → F)) : (X → V) → Prop
  | single {f} (h : f ∈ A) (v : V) : IsVectorFunctionOver A fun x => f x • v
  | add {s t} : IsVectorFunctionOver A s → IsVectorFunctionOver A t → IsVectorFunctionOver A fun x => s x + t x

namespace IsVectorFunctionOver
variable {A : Subalgebra F (X → F)} {s t : X → V} {f : X → F}
theorem const (v : V) : IsVectorFunctionOver A fun _ => v := by simpa using single A.one_mem v
theorem of_mem (h : f ∈ A) : IsVectorFunctionOver A f := by simpa using single h (1 : F)
theorem mem (h : IsVectorFunctionOver A f) : f ∈ A := by
  induction h with
  | single h v => exact mul_mem h (A.algebraMap_mem v)
  | add _ _ a b => exact add_mem a b
theorem bilin {u : X → U} (k : IsVectorFunctionOver A u) (h : IsVectorFunctionOver A s) (β : U →ₗ[F] V →ₗ[F] W) : IsVectorFunctionOver A fun x => β (u x) (s x) := by
  induction k with
  | add _ _ a b => simpa using a.add b
  | single k u =>
    induction h with
    | add _ _ a b => simpa using a.add b
    | single h v => simpa [mul_smul] using single (mul_mem h k) (β u v)
theorem map (h : IsVectorFunctionOver A s) (l : V →ₗ[F] W) : IsVectorFunctionOver A fun x => l (s x) := (const l).bilin h .id
theorem smul (k : IsVectorFunctionOver A f) (h : IsVectorFunctionOver A s) : IsVectorFunctionOver A fun x => f x • s x := k.bilin h (.lsmul F V)
theorem sub (h : IsVectorFunctionOver A s) (k : IsVectorFunctionOver A t) : IsVectorFunctionOver A fun x => s x - t x := by simpa [sub_eq_add_neg] using h.add (k.map (-.id))
theorem mul {R : Type} [Ring R] [Algebra F R] {s t : X → R} (h : IsVectorFunctionOver A s) (k : IsVectorFunctionOver A t) : IsVectorFunctionOver A fun x => s x * t x := h.bilin k (.mul F R)
theorem sum (J : Finset κ) {s : κ → X → V} (h : ∀ j, IsVectorFunctionOver A (s j)) : IsVectorFunctionOver A fun x => ∑ j ∈ J, s j x := by
  rw [← Finset.sum_fn]; exact Finset.sum_induction _ (IsVectorFunctionOver A) (fun _ _ => add) (const 0) fun j _ => h j
theorem prod (J : Finset κ) {s : κ → X → F} (h : ∀ j, IsVectorFunctionOver A (s j)) : IsVectorFunctionOver A fun x => ∏ j ∈ J, s j x := by
  rw [← Finset.prod_fn]; exact of_mem (prod_mem fun j _ => (h j).mem)
theorem pow (h : IsVectorFunctionOver A f) (k : ℕ) : IsVectorFunctionOver A fun x => f x ^ k := of_mem (pow_mem h.mem k)
theorem app {s : X → κ → V} (h : IsVectorFunctionOver A s) (j) : IsVectorFunctionOver A fun x => s x j := h.map (.proj j)
theorem pi [Fintype κ] {s : X → κ → V} (h : ∀ j, IsVectorFunctionOver A fun x => s x j) : IsVectorFunctionOver A s := by
  classical simpa [Finset.univ_sum_single] using sum .univ fun j => (h j).map (.single F (fun _ => V) j)
theorem entry {s : X → Matrix n n F} (h : IsVectorFunctionOver A s) (a b) : IsVectorFunctionOver A fun x => s x a b := h.map (Matrix.entryLinearMap F F a b)
theorem comp {B : Subalgebra F (Y → F)} (h : IsVectorFunctionOver A s) (φ : Y → X) (k : ∀ f ∈ A, (fun y => f (φ y)) ∈ B) : IsVectorFunctionOver B fun y => s (φ y) := by
  induction h with
  | single h v => exact single (k _ h) v
  | add _ _ a b => exact a.add b
theorem fg (h : IsVectorFunctionOver A s) : ∃ N : Submodule F V, N.FG ∧ ∀ x, s x ∈ N := by
  induction h with
  | single h v => exact ⟨_, Submodule.fg_span_singleton v, fun x => Submodule.mem_span_singleton.2 ⟨_, rfl⟩⟩
  | add _ _ a b => exact let ⟨_, a, c⟩ := a; let ⟨_, b, d⟩ := b; ⟨_, a.sup b, fun x => Submodule.add_mem_sup (c x) (d x)⟩
variable [Fintype n] {s : X → Matrix n n F}
theorem matrix (h : ∀ a b, IsVectorFunctionOver A fun x => s x a b) : IsVectorFunctionOver A s := (pi fun a => pi (h a)).map (Matrix.ofLinearEquiv F).toLinearMap
variable [DecidableEq n]
theorem det (h : ∀ a b, IsVectorFunctionOver A fun x => s x a b) : IsVectorFunctionOver A fun x => (s x).det := by
  simp only [Matrix.det_apply']; exact sum _ fun _ => (const _).mul (prod _ fun _ => h _ _)
theorem adjugate (h : IsVectorFunctionOver A s) : IsVectorFunctionOver A fun x => (s x).adjugate := matrix fun a b => by
  simp only [Matrix.adjugate_apply]
  refine det fun c d => ?_
  by_cases e : c = b <;> simp [e, const, h.entry]
end IsVectorFunctionOver
end

variable {p : ℕ} [hp : Fact p.Prime] {G C V W : Type} [CommGroup G] [TopologicalSpace G] [NormedField C]
  [AddCommGroup V] [Module C V] [AddCommGroup W] [Module C W]

variable (C) in
abbrev Rad : Type := {r : ℝ // Tate.IsRad C r}
instance (r : Rad C) : Tate.IsRad C r.1 := r.2

variable [IsUltrametricDist C] {r r' : Rad C} {χ y : Chars G C} {f : Chars G C → C} {s : Chars G C → V} {P : Chars G C → Prop}

variable (G r) in
def bl : Subgroup (Chars G C) := ballGroup C .univ r.2.pos.le r.2.lt
theorem characterBall_mono (h : r' ≤ r) : bl G r' ≤ bl G r := ball_mono h
variable (r) in
theorem tiny_mem : ∀ᶠ χ in tiny G C, χ ∈ bl G r := tiny_basis.mem_of_mem r.2.pos

variable [IsFiniteZpModule p G] [NormedAlgebra ℚ_[p] C]
include hp

variable (p C) in
theorem exists_rad {ε : ℝ} (h : 0 < ε) : ∃ r : Rad C, r.1 < ε := by
  obtain ⟨n, k⟩ := exists_pow_lt_of_lt_one (lt_min h one_pos) (Pow.inv_p_lt p)
  exact ⟨⟨_, pow_pos (Pow.inv_p_pos p) n, (lt_min_iff.1 k).2, (p : C) ^ n, by rw [norm_pow, Pow.norm_p]⟩, (lt_min_iff.1 k).1⟩

theorem exists_characterBall_forall (h : ∀ᶠ χ in tiny G C, P χ) : ∃ r, ∀ χ ∈ bl G r, P χ :=
  let ⟨_, e, k⟩ := tiny_basis.eventually_iff.1 h; (exists_rad p C e).imp fun _ l _ m => k (ball_mono l.le m)

theorem eventually_characterBall_forall (h : ∀ᶠ χ in tiny G C, P χ) : ∀ᶠ r in atBot, ∀ χ ∈ bl G r, P χ :=
  let ⟨r, k⟩ := exists_characterBall_forall h; (eventually_le_atBot r).mono fun _ l χ m => k χ (characterBall_mono l m)

theorem at_one (h : ∀ᶠ χ in tiny G C, P χ) : P 1 := (exists_characterBall_forall h).elim fun _ k => k 1 (one_mem _)

def dv : Filter ℕ := Filter.map Nat.factorial atTop
instance : dv.NeBot := map_neBot
omit hp in
theorem eventually_dv_dvd {M : ℕ} (h : 0 < M) : ∀ᶠ n in dv, M ∣ n := eventually_map.2 ((eventually_ge_atTop M).mono fun _ => Nat.dvd_factorial h)
omit hp in
theorem divisibleFilter_le_atTop : dv ≤ atTop := factorial_tendsto_atTop

theorem eventually_pow_mem_characterBall (χ : Chars G C) (r : Rad C) : ∀ᶠ n in dv, χ ^ n ∈ bl G r := by
  obtain ⟨s, -, s1, h⟩ := exists_ball χ
  obtain ⟨k, hk⟩ := (eventually_pow_mem_ball p C (.univ : Set G) s1 r.2.pos).exists
  filter_upwards [eventually_dv_dvd (pow_pos hp.out.pos k)] with _ ⟨m, e⟩
  rw [e, pow_mul]; exact (bl G r).pow_mem (hk χ h) m

theorem tendsto_pow_dv_tiny (χ : Chars G C) : Tendsto (χ ^ ·) dv (tiny G C) := fun _ h =>
  let ⟨r, k⟩ := exists_characterBall_forall h; (eventually_pow_mem_characterBall χ r).mono fun _ => k _

variable (G r) in
def hol : Subalgebra C (Chars G C → C) where
  carrier := {f | Approx (ball C .univ r.1) f}
  mul_mem' := Approx.mul (affinoid_ball r.2.lt)
  add_mem' := Approx.add
  algebraMap_mem' a := Approx.const a

theorem IsVectorFunctionOver.approx (h : IsVectorFunctionOver (hol G r) f) : Approx (ball C .univ r.1) f := h.mem
theorem IsVectorFunctionOver.mono (h : IsVectorFunctionOver (hol G r) s) (l : r' ≤ r) : IsVectorFunctionOver (hol G r') s := h.comp id fun _ k => Approx.mono k (ball_mono l)
theorem IsVectorFunctionOver.left (h : IsVectorFunctionOver (hol G r) s) (k : y ∈ bl G r) : IsVectorFunctionOver (hol G r) fun χ => s (y * χ) :=
  h.comp _ fun _ m => Approx.translate_ball m r.2.lt k
theorem IsVectorFunctionOver.right (h : IsVectorFunctionOver (hol G r) s) (k : y ∈ bl G r) : IsVectorFunctionOver (hol G r) fun χ => s (χ * y) := by simpa only [mul_comm] using h.left k

variable (G C) in
def germ : Subalgebra C (Chars G C → C) where
  carrier := {f | ∀ᶠ r in atBot, f ∈ hol G r}
  mul_mem' a b := (Eventually.and a b).mono fun _ h => mul_mem h.1 h.2
  add_mem' a b := (Eventually.and a b).mono fun _ h => add_mem h.1 h.2
  algebraMap_mem' a := Eventually.of_forall fun r => (hol G r).algebraMap_mem a

theorem IsVectorFunctionOver.toGerm (h : IsVectorFunctionOver (hol G r) s) : IsVectorFunctionOver (germ G C) s :=
  h.comp id fun _ k => (eventually_le_atBot r).mono fun _ l => ((IsVectorFunctionOver.of_mem k).mono l).mem
theorem IsVectorFunctionOver.small (h : IsVectorFunctionOver (germ G C) s) : ∀ᶠ r in atBot, IsVectorFunctionOver (hol G r) s := by
  induction h with
  | single h v => exact Eventually.mono h fun _ h => .single h v
  | add _ _ a b => exact (a.and b).mono fun _ h => h.1.add h.2

variable (p C) in
theorem nonempty_rad : Nonempty (Rad C) := (exists_rad p C one_pos).nonempty

theorem IsVectorFunctionOver.tendsto (h : IsVectorFunctionOver (germ G C) f) : Tendsto f (tiny G C) (𝓝 (f 1)) :=
  have := nonempty_rad p C; let ⟨r, k⟩ := h.small.exists; k.approx.tendsto_tiny r.2.pos

variable [CompleteSpace C]

theorem IsVectorFunctionOver.inv (h : IsVectorFunctionOver (germ G C) f) (ne : f 1 ≠ 0) : IsVectorFunctionOver (germ G C) fun χ => (f χ)⁻¹ := by
  have k := h.mul (.const (f 1)⁻¹)
  have := nonempty_rad p C
  obtain ⟨r, a, b⟩ := (k.small.and (eventually_characterBall_forall (k.tendsto.eventually (Metric.closedBall_mem_nhds _ one_half_pos)))).exists
  have : IsVectorFunctionOver (hol G r) _ := .of_mem (a.approx.unif.inverse (affinoid_ball r.2.lt).unif one_half_pos.le one_half_lt_one
    fun χ m => by simpa [ne, dist_eq_norm] using b χ m).approx
  simpa [ne] using (IsVectorFunctionOver.const (f 1)⁻¹).mul this.toGerm

theorem IsVectorFunctionOver.matInv {n : Type} [Fintype n] [DecidableEq n] {A : Chars G C → Matrix n n C} (h : IsVectorFunctionOver (germ G C) A) (ne : (A 1).det ≠ 0) :
    IsVectorFunctionOver (germ G C) fun χ => (A χ)⁻¹ := by
  simpa [Matrix.inv_def] using ((IsVectorFunctionOver.det h.entry).inv ne).smul h.adjugate

theorem hensel {q : Chars G C → Polynomial C} (h : IsVectorFunctionOver (germ G C) q) {d : C} (z : (q 1).eval d = 0) (ne : (q 1).derivative.eval d ≠ 0) :
    ∃ f, IsVectorFunctionOver (germ G C) f ∧ f 1 = d ∧ ∀ᶠ χ in tiny G C, (q χ).eval (f χ) = 0 := by
  have := nonempty_rad p C
  obtain ⟨D, e, t⟩ : ∃ D : Chars G C × C × C → C, (∀ χ a b, (q χ).eval a - (q χ).eval b = (a - b) * D (χ, a, b)) ∧
      Tendsto D (tiny G C ×ˢ 𝓝 (d, d)) (𝓝 ((q 1).derivative.eval d)) := by
    clear z ne
    induction h with
    | add _ _ x y =>
      obtain ⟨D, e, t⟩ := x; obtain ⟨D', e', t'⟩ := y
      exact ⟨fun x => D x + D' x, fun χ a b => by simp only [Polynomial.eval_add]; linear_combination e χ a b + e' χ a b, by simpa using t.add t'⟩
    | @single f h v =>
      let E (x : C × C) := ∑ k ∈ v.support, v.coeff k * ∑ i ∈ .range k, x.1 ^ i * x.2 ^ (k - 1 - i)
      have c : Tendsto E (𝓝 (d, d)) (𝓝 (v.derivative.eval d)) := Continuous.tendsto' (by fun_prop) _ _ <| by
        simp only [E, geom_sum₂_self, Polynomial.derivative_eval, Polynomial.sum, mul_assoc]
      have (a b : C) : E (a, b) * (a - b) = v.eval a - v.eval b := by
        rw [Finset.sum_mul]; simp only [mul_assoc, geom_sum₂_mul]; simp [mul_sub, Polynomial.eval_eq_sum, Polynomial.sum]
      exact ⟨fun x => f x.1 * E x.2, fun χ a b => by simp only [Polynomial.eval_smul, smul_eq_mul]; linear_combination -f χ * this a b,
        by simpa using ((IsVectorFunctionOver.of_mem h).tendsto.comp tendsto_fst).mul (c.comp tendsto_snd)⟩
  generalize (q 1).derivative.eval d = b at *
  obtain ⟨P, hP, Q, hQ, k⟩ := eventually_prod_iff.1 ((t.mul_const b⁻¹).eventually (Metric.closedBall_mem_nhds _ one_half_pos))
  obtain ⟨ε, hε, hQ⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hQ
  have q0 := ((h.map (Polynomial.leval d)).mul (.const b⁻¹)).tendsto.eventually (Metric.closedBall_mem_nhds _ hε)
  obtain ⟨r, hr, H⟩ := (h.small.and (eventually_characterBall_forall (hP.and q0))).exists
  obtain ⟨u, u0, us⟩ : ∃ u : ℕ → Chars G C → C, (∀ χ, u 0 χ = d) ∧ ∀ n χ, u (n + 1) χ = u n χ - (q χ).eval (u n χ) * b⁻¹ :=
    ⟨fun n χ => n.rec d fun _ x => x - (q χ).eval x * b⁻¹, fun _ => rfl, fun _ _ => rfl⟩
  have est (χ) (m : χ ∈ bl G r) (n) : dist (u n χ) d ≤ ε ∧ dist (u n χ) (u (n + 1) χ) ≤ ε * (1 / 2) ^ n := by
    induction n with
    | zero => simpa [us, u0, hε.le, z] using (H χ m).2
    | succ n ih =>
      have l : dist (u (n + 1) χ) d ≤ ε := (IsUltrametricDist.dist_triangle_max _ (u n χ) _).trans (max_le
        ((dist_comm _ _).trans_le (ih.2.trans (mul_le_of_le_one_right hε.le (pow_le_one₀ (by norm_num) (by norm_num))))) ih.1)
      have := mul_le_mul ih.2 (k (H χ m).1 (@hQ (u n χ, u (n + 1) χ) (max_le ih.1 l))) dist_nonneg (by positivity)
      refine ⟨l, le_trans (le_of_eq ?_) (this.trans_eq (by ring))⟩
      rw [dist_comm, mul_inv_cancel₀ ne]; simp only [dist_eq_norm, ← norm_mul]; congr 1
      linear_combination us (n + 1) χ - us n χ + b⁻¹ * e χ (u n χ) (u (n + 1) χ)
  choose! f hf using fun χ m => cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ one_half_lt_one fun n => (est χ m n).2)
  have ev {f} (hf : IsVectorFunctionOver (hol G r) f) {q : Chars G C → Polynomial C} (h : IsVectorFunctionOver (hol G r) q) : IsVectorFunctionOver (hol G r) fun χ => (q χ).eval (f χ) := by
    induction h with
    | add _ _ a b => simpa using a.add b
    | single h v =>
      simp only [Polynomial.eval_smul]; simp only [Polynomial.eval_eq_sum]
      exact (IsVectorFunctionOver.of_mem h).smul (.sum _ fun _ => (IsVectorFunctionOver.const _).mul (hf.pow _))
  have hu (n) : IsVectorFunctionOver (hol G r) (fun χ => u n χ) ∧ u n 1 = d := by
    induction n with
    | zero => simp [u0, IsVectorFunctionOver.const]
    | succ n ih => simp only [us]; exact ⟨ih.1.sub ((ev ih.1 hr).mul (.const _)), by simp [ih.2, z]⟩
  refine ⟨f, IsVectorFunctionOver.toGerm (r := r) (.of_mem (UnifLim.approx (.of_approx (ε * 2) fun δ hδ => ?_))),
    tendsto_nhds_unique (hf 1 (one_mem _)) (by simp [hu]), (tiny_mem r).mono fun χ m => ?_⟩
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
    refine ⟨u n, (hu n).1.approx.unif, fun χ m => ?_⟩
    rw [← dist_eq_norm']
    grw [dist_le_of_le_geometric_of_tendsto _ _ one_half_lt_one (fun n => (est χ m n).2) (hf χ m) n, hn]
    apply le_of_eq; ring
  · have := (hf χ m).sub ((((q χ).continuous.tendsto _).comp (hf χ m)).mul_const b⁻¹)
    simpa [ne] using tendsto_nhds_unique this (((hf χ m).comp (tendsto_add_atTop_nat 1)).congr fun n => us n χ)

variable [IsAlgClosed C] [IsMulTorsionFree G]

variable (G r) in
def gen : Filter (Chars G C) where
  sets := {S | ∃ g : Chars G C → C, IsVectorFunctionOver (hol G r) g ∧ (∃ χ ∈ bl G r, g χ ≠ 0) ∧ ∀ χ ∈ bl G r, g χ ≠ 0 → χ ∈ S}
  univ_sets := ⟨_, .const 1, ⟨1, one_mem _, one_ne_zero⟩, by simp⟩
  sets_of_superset := fun ⟨g, a, b, c⟩ h => ⟨g, a, b, fun χ m z => h (c χ m z)⟩
  inter_sets := by
    rintro _ _ ⟨f, hf, ⟨χ, m, z⟩, a⟩ ⟨g, hg, ⟨χ', m', z'⟩, b⟩
    refine ⟨_, hf.mul hg, ?_, fun χ m z => ⟨a χ m (left_ne_zero_of_mul z), b χ m (right_ne_zero_of_mul z)⟩⟩
    by_contra! k
    exact z (hf.approx.eq_zero_of_mul hg.approx r.2.pos m' z' (fun χ m z => (mul_eq_zero.1 (k χ m)).resolve_right z) χ m)

instance : (gen G r).NeBot := forall_mem_nonempty_iff_neBot.1 fun _ ⟨_, _, ⟨χ, m, z⟩, k⟩ => ⟨χ, k χ m z⟩

variable (G r) in
theorem gen_mem : ∀ᶠ χ in gen G r, χ ∈ bl G r := ⟨_, .const 1, ⟨1, one_mem _, one_ne_zero⟩, fun _ h _ => h⟩

theorem IsVectorFunctionOver.gen_ne (h : IsVectorFunctionOver (hol G r) s) (m : χ ∈ bl G r) (z : s χ ≠ 0) : ∀ᶠ χ in gen G r, s χ ≠ 0 :=
  let ⟨l, k⟩ := Module.Projective.exists_dual_ne_zero C z; ⟨_, h.map l, ⟨χ, m, k⟩, fun _ _ z e => z (by simp [e])⟩

theorem IsVectorFunctionOver.eq_zero (h : IsVectorFunctionOver (hol G r) s) (z : ∃ᶠ χ in gen G r, s χ = 0) (m : χ ∈ bl G r) : s χ = 0 := by_contra fun k => z (h.gen_ne m k)

theorem gen_left (m : y ∈ bl G r) (h : ∀ᶠ χ in gen G r, P χ) : ∀ᶠ χ in gen G r, P (y * χ) :=
  let ⟨_, a, ⟨χ, b, z⟩, k⟩ := h; ⟨_, a.left m, ⟨y⁻¹ * χ, mul_mem (inv_mem m) b, by simpa using z⟩, fun _ b => k _ (mul_mem m b)⟩
theorem gen_right (m : y ∈ bl G r) (h : ∀ᶠ χ in gen G r, P χ) : ∀ᶠ χ in gen G r, P (χ * y) := by simpa only [mul_comm] using gen_left m h

theorem gen_tiny (h : ∀ᶠ χ in gen G r, P χ) : ∀ᶠ χ in gen G r, ∀ᶠ η in tiny G C, P (χ * η) :=
  let ⟨g, a, b, k⟩ := h; ⟨g, a, b, fun _ m z =>
    ((tiny_mem r).and ((a.left m).toGerm.tendsto.eventually_ne (by simpa using z))).mono fun _ e => k _ (mul_mem m e.1) e.2⟩

theorem gen_dense {X : Set (Chars G C)} (h : GermDense X) : ∃ᶠ χ in gen G r, χ ∈ X := fun ⟨g, a, ⟨χ, m, z⟩, k⟩ =>
  z (a.approx.eq_zero r.2.pos h (one_mem (bl G r)) (fun η x b => by_contra fun z => k η b (by simpa using z) x) χ m)

theorem gen_mono (l : r' ≤ r) : gen G r' ≤ gen G r := fun _ ⟨g, a, ⟨_, m, z⟩, k⟩ =>
  ⟨g, a.mono l, ((gen_dense (.ball r'.2.pos)).and_eventually (a.gen_ne m z)).exists, fun χ m => k χ (characterBall_mono l m)⟩

theorem IsVectorFunctionOver.ker [FiniteDimensional C V] {L : Chars G C → V →ₗ[C] W} (h : ∀ s, IsVectorFunctionOver (hol G r) s → IsVectorFunctionOver (hol G r) fun χ => L χ (s χ)) :
    ∀ᶠ χ in gen G r, ∀ v, L χ v = 0 → ∃ s, IsVectorFunctionOver (hol G r) s ∧ s χ = v ∧ ∀ ψ ∈ bl G r, L ψ (s ψ) = 0 := by
  classical
  obtain ⟨J, hJ⟩ : ∃ J : Finset (Module.Dual C W), ∀ χ v, (∀ l ∈ J, l (L χ v) = 0) → L χ v = 0 := by
    choose N fg m using fun i => (h _ (.const (Module.finBasis C V i))).fg
    have := Module.Finite.iff_fg.2 (Submodule.fg_iSup N fg)
    let b := Module.finBasis C (iSup N : Submodule C W)
    choose l e using fun i => (b.coord i).exists_extend
    refine ⟨Finset.univ.image l, fun χ v z => ?_⟩
    have : L χ v ∈ iSup N := by
      rw [← (Module.finBasis C V).sum_repr v, map_sum]
      exact sum_mem fun i _ => by rw [map_smul]; exact Submodule.smul_mem _ _ (le_iSup N i (m i χ))
    exact congrArg Subtype.val ((b.forall_coord_eq_zero_iff (x := ⟨_, this⟩)).1 fun i => e i ▸ z (l i) (by simp))
  suffices ∀ᶠ χ in gen G r, ∀ v, (∀ l ∈ J, l (L χ v) = 0) → ∃ s, IsVectorFunctionOver (hol G r) s ∧ s χ = v ∧ ∀ ψ ∈ bl G r, ∀ l ∈ J, l (L ψ (s ψ)) = 0 from
    this.mono fun χ k v z => (k v (by simp [z])).imp fun s k => ⟨k.1, k.2.1, fun ψ m => hJ _ _ (k.2.2 ψ m)⟩
  clear hJ
  induction J using Finset.induction with
  | empty => exact .of_forall fun χ v _ => ⟨_, .const v, by simp⟩
  | insert l J _ ih =>
    simp only [Finset.forall_mem_insert]
    by_cases! c : ∀ t, IsVectorFunctionOver (hol G r) t → (∀ ψ ∈ bl G r, ∀ l ∈ J, l (L ψ (t ψ)) = 0) → ∀ ψ ∈ bl G r, l (L ψ (t ψ)) = 0
    · exact ih.mono fun χ k v z => (k v z.2).imp fun s k => ⟨k.1, k.2.1, fun ψ m => ⟨c s k.1 k.2.2 ψ m, k.2.2 ψ m⟩⟩
    obtain ⟨t, ht, tz, ψ, m, ne⟩ := c
    filter_upwards [ih, ((h t ht).map l).gen_ne m ne] with χ k ne v z
    obtain ⟨s, hs, rfl, sz⟩ := k v z.2
    exact ⟨_, (IsVectorFunctionOver.const (l (L χ (t χ)))⁻¹).smul ((((h t ht).map l).smul hs).sub (((h s hs).map l).smul ht)), by simp [z.1, ne],
      fun ψ m => ⟨by simp [mul_comm], fun l j => by simp [sz ψ m l j, tz ψ m l j]⟩⟩

end ArtinSoluble.L.Blk.Dens
