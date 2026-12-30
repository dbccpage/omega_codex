import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.ExactFunctor
import Gln.GaussianModel.FormsAsCovers.MainTheorem.Fibres.Functoriality.FrameChange

noncomputable section
namespace FormsAsCovers.Summit.Fibres
open FormsAsCovers.Tests FormsAsCovers.Tests.Global FormsAsCovers.Tests.Space FormsAsCovers.Tests.Sheaves FormsAsCovers.Tests.Hecke NumberField Filter
open Grand (Chain HasField Fld frank)
open Grand.Limit (Divisors)
open FormsAsCovers.Graph (Pair graph)
open FormsAsCovers.Near.Copy (whole)
open FormsAsCovers.Infinity.True.Finite (on)
open FormsAsCovers.Infinity.True (void void_mul void_move void_sum mem_void)
open FormsAsCovers.Summit.Exact (Pulls)
open MvPolynomial (X supported rename)

theorem res_sum {P ι : Type} {T : Sheaves P} {G : ι → P → ℝ} {s : Finset ι} {t M} (e : ∀ i, T.Eff (G i)) (a : T.Additive (T.LiesOn (∑ i ∈ s, G i)) t) :
    T.res (∑ i ∈ s, G i) t M = ∑ i ∈ s, T.res (G i) t M := by
  have k (s : Finset ι) : T.Eff (∑ i ∈ s, G i) := ⟨sum_mem fun i _ => (e i).1, Finset.sum_nonneg fun i _ => (e i).2⟩
  induction s using Finset.cons_induction with
  | empty => exact (thick_top.res_congr (s := 0) (k ∅) (fun _ _ o => a.zero o (o.mass_eq le_rfl)) trivial).trans (by simp)
  | cons i s _ h =>
    simp only [Finset.sum_cons] at a ⊢
    rw [thick_top.res_add (e i) (k s) (a.mono fun _ o => o.2) trivial, h (a.mono fun _ o => o.mono fun p _ => le_add_of_nonneg_left ((e i).2 p))]

variable {n N : ℕ} {P Q ι : Type} [Divisors P] [Divisors Q] {Ω : Set P} {c c' : P → Chain n} {τ τ' : P → ℝ → ℝ} [HasField n] [IsPrincipalIdealRing (𝓞 (Fld n))] [NeZero N]
  {f F F' : Lattices n N → ℝ} {σ σ' : ℝ} {W W' D : P → ℝ} {S : Ω → ℝ} {x : frames n}

structure Chart.Carries (C : Chart N Ω c τ) (W e v : P → ℝ) (Θ : Tests.Poly P) (f : Lattices n N → ℝ) : Prop where
  div : on Ω e ∈ (space Ω).Div
  mem (p : Ω) : e p ∈ Set.Icc 0 (C.patch.e p)
  abs_le (p : Ω) : |v p| ≤ 1
  bound (p : Ω) : 0 < C.patch.e p → |f (C.point p)| ≤ 1
  core : f.support ⊆ C.core
  weight (p : Ω) : 0 < e p → v p = f (C.point p)
  cover (p : Ω) : 0 < C.patch.e p → f (C.point p) ≠ 0 → max (W p - e p) 0 ≤ C.patch.main p
  form : ∃ ξ ∈ (space Ω).Div, ∃ η ∈ (space Ω).Div, X 0 ∣ Θ.rename (on Ω) - Near.theta (frank n) ξ η ∧
    ∀ i, (space Ω).FlatOn {p | C.patch.a i p < e p} (ξ - C.patch.a i) ∧ (space Ω).FlatOn {p | C.patch.b i p < e p} (η - C.patch.b i)

structure Splits (a : ι → ℝ) (g : ι → Lattices n N → ℝ) (F : Lattices n N → ℝ) (σ : ℝ) : Prop where
  smooth (i) : IsSmooth (g i)
  near (i) : (g i).support ⊆ {z | |spot z - σ| ≤ 1 / 4}
  sum (z) : HasSum (fun i => a i * g i z) (F z)
  falls (e) : ∃ K : ι → ℝ, Summable (fun i => |a i| * K i) ∧ ∀ i, Falls (g i) (K i) e

namespace Chart.Carries
variable {C : Chart N Ω c τ} {e v : P → ℝ} {Θ : Tests.Poly P} (h : C.Carries W e v Θ f) {u μ : Ω → ℝ}
include h

theorem pull {Ω' : Set Q} {ρ} (m : MapsTo Ω' Ω ρ) (U) : (C.pull m U).Carries (W ∘ ρ) (e ∘ ρ) (v ∘ ρ) (Θ.rename (· ∘ ρ)) f := by
  obtain ⟨ξ, a, η, b, dvd, flat⟩ := h.form
  have k {s u} : (space Ω).FlatOn s u → (space Ω').FlatOn (m.map ⁻¹' s) (u ∘ m.map) := fun ⟨⟨_, a, x⟩, _, b, y⟩ => ⟨⟨_, m.convex a, fun _ k => x k⟩, _, m.convex b, fun _ k => y k⟩
  refine ⟨m.div h.div, (h.mem <| m.map ·), (h.abs_le <| m.map ·), (h.bound <| m.map ·),
    h.core, (h.weight <| m.map ·), (h.cover <| m.map ·), _, m.div a, _, m.div b, ?_, fun i => (flat i).imp k k⟩
  have := map_dvd (rename (· ∘ m.map)) dvd
  simp only [map_sub, MvPolynomial.rename_rename, Near.theta, geom, map_sum, map_mul, map_pow, map_neg, MvPolynomial.rename_X] at this ⊢
  exact this

theorem move (m : IsMoved c c' τ τ' x) : (C.move m).Carries W e v Θ (moved x f) :=
  have eq p : moved x f ((C.move m).point p) = f (C.point p) := congrArg f (C.point_move m p)
  ⟨h.div, h.mem, h.abs_le, fun p => eq p ▸ h.bound p,
    fun _ ne => (h.core ne).imp fun _ => .imp_left fun e => smul_left_cancel (mark N x.1) (by simp [← e, smul_span, Chart.move, mul_assoc]),
    fun p => eq p ▸ h.weight p, fun p => eq p ▸ h.cover p, h.form⟩

variable [NeZero n] (smooth : IsSmooth f)
include smooth

theorem exists_weight : ∃ w : Weight (Flat.Label n), (∀ x, |w x| ≤ 1) ∧ (∀ p, 0 < C.patch.e p → (atlas N Ω c τ).weight C f (C.patch.label p) = w (C.patch.label p)) ∧
    ∀ μ, |μ| ≤ on Ω e → Below μ C.patch.e ∧ weigh C.patch.label w μ = on Ω v * μ := by
  have eq p (q : 0 < C.patch.e p) : (atlas N Ω c τ).weight C f (C.patch.label p) = f (C.point p) := Atlas.weight_eq (i := C) smooth.mem q
  have same p q := (Weight.mul_clip_inv_smul_of_abs_le one_pos (eq p q ▸ h.bound p q)).symm.trans (one_mul _)
  refine ⟨_, Weight.abs_clip_apply_le_one _, same, fun μ le => ⟨⟨1, zero_le_one, fun p => by simpa using (le p).trans (h.mem p).2⟩, funext fun p => ?_⟩⟩
  refine mul_eq_mul_right_iff.2 (or_iff_not_imp_right.2 fun ne => ?_)
  have q := (abs_pos.2 ne).trans_le (le p)
  exact (same p (q.trans_le (h.mem p).2)).symm.trans ((eq p (q.trans_le (h.mem p).2)).trans (h.weight p q).symm)

theorem mul_div (div : μ ∈ (space Ω).Div) (le : |μ| ≤ on Ω e) : on Ω v * μ ∈ (space Ω).Div :=
  let ⟨w, _, _, k⟩ := h.exists_weight smooth; (k μ le).2 ▸ C.patch.isLabel.weigh_div w div (k μ le).1

theorem void_eq (i j) (div : u ∈ (space Ω).Div) (le : |u| ≤ (on Ω e - C.patch.a i ⊔ C.patch.b j) ⊔ 0) (low : |u| ≤ on Ω e) :
    X (on Ω v * u) * Θ.rename (on Ω) - C.patch.form ((atlas N Ω c τ).weight C f) i j * X u ∈ void (space Ω) := by
  obtain ⟨⟨w, one, same, k⟩, ξ, dξ, η, dη, dvd, flat⟩ := And.intro (h.exists_weight smooth) h.form
  have null : Θ.rename (on Ω) - C.patch.theta i j ∈ (space Ω).null (on Ω e - C.patch.a i ⊔ C.patch.b j) := by
    have x := cls_flat (D := on Ω e - C.patch.a i ⊔ C.patch.b j) ((flat i).1.mono fun _ q => (max_lt_iff.1 (sub_pos.1 q.out)).1) (sub_mem dξ (C.patch.left.div i))
    have y := cls_flat (D := on Ω e - C.patch.a i ⊔ C.patch.b j) ((flat j).2.mono fun _ q => (max_lt_iff.1 (sub_pos.1 q.out)).2) (sub_mem dη (C.patch.right.div j))
    rw [cls_sub dξ (C.patch.left.div i), sub_eq_zero] at x; rw [cls_sub dη (C.patch.right.div j), sub_eq_zero] at y
    rw [← toChow_eq, toChow_eq.2 (Ideal.mem_of_dvd _ dvd (cls_eq_zero.1 cls_zero))]
    simp only [Near.theta, Patch.theta, geom, map_sum, map_mul, map_pow, map_neg, mk_X, x, y]
  have x := void_mul (h.mul_div smooth div low) (null_mono null fun p q => (le_max_iff.1 (le_trans (b := |u p|) (by
    grw [Pi.abs_apply, Pi.mul_apply, abs_mul, show |on Ω v p| ≤ 1 from h.abs_le p, one_mul]) (le p))).resolve_right q.not_ge)
  have y := void_move C.patch.isLabel div (C.patch.left.div i) (k u low).1 (C.patch.below_a i) one
  have z := void_move C.patch.isLabel div (C.patch.right.div j) (k u low).1 (C.patch.below_b j) one
  rw [C.patch.form_eq same]
  rw [(k u low).2] at y z
  generalize C.patch = π at x y z
  have split : π.theta i j = X (π.a i) * geom (frank n - 1) (X (π.a i)) (-X (π.b j)) - X (π.b j) * (-X (π.b j)) ^ (frank n - 2) := by
    obtain ⟨m, e⟩ := Nat.exists_eq_add_of_le' π.two_le
    rw [Patch.theta]; generalize π.a i = a, π.b j = b
    rw [e, geom, Finset.sum_range_succ', geom, Finset.mul_sum, sub_eq_add_neg]
    exact congrArg₂ _ (Finset.sum_congr rfl fun _ _ => by simp; ring) (by simp; ring)
  simp only [← Ideal.Quotient.eq_zero_iff_mem, Patch.form, split, map_mul, map_sub] at x y z ⊢
  linear_combination x + Ideal.Quotient.mk _ (geom (frank n - 1) (X (π.a i)) (-X (π.b j))) * y - Ideal.Quotient.mk _ ((-X (π.b j)) ^ (frank n - 2)) * z

variable (near : f.support ⊆ {z | |spot z - σ| ≤ 1 / 4}) (fib : IsFibre N c τ S) (B : ChartNet N Ω c τ) (div : u ∈ (space Ω).Div) (pos : 0 ≤ u)
include near fib div pos

theorem res_mul (le : u ≤ on Ω e) {m : Ω → ℝ} (one : ∀ p, |m p| ≤ 1) : ∃ G : Fin (frank n) × Fin (frank n) → Ω → ℝ, (∀ x, G x ∈ (space Ω).Div ∧ 0 ≤ G x ∧ G x ≤ u) ∧
    ((∀ x, m * G x ∈ (space Ω).Div) → ∀ᶠ T in (space Ω).rich, T.LiesOn u ≤ T.LiesOn S → ∀ ⦃a b χ χ'⦄, T.IsTest (fun _ => True) a χ → T.IsTest (T.LiesOn S) b χ' →
      (∀ x, T.res (G x) χ' = T.op (X (m * G x)) χ) → T.res u (B.net.test T f S χ') = T.op (X (on Ω v * (m * u)) * Θ.rename (on Ω)) χ) := by
  obtain ⟨G, part, sum⟩ := exists_parts (F := fun x : Fin (frank n) × Fin (frank n) => (on Ω e - C.patch.a x.1 ⊔ C.patch.b x.2) ⊔ 0) .univ
    (fun _ => sup_div (sub_mem h.div (sup_div (C.patch.left.div _) (C.patch.right.div _))) (zero_mem _)) (fun _ => le_sup_right) div pos fun p => by
      obtain ⟨⟨i, x⟩, j, y⟩ := And.intro (C.patch.left.zero p) (C.patch.right.zero p)
      rw [Finset.sum_apply]
      exact le_trans (by simp [x, y, le p]) (Finset.single_le_sum (fun _ _ => le_max_right ..) (Finset.mem_univ (i, j)))
  have low x := (part x).2.2.trans inf_le_left
  have piece x := (part x).2.2.trans inf_le_right
  have small x : |m * G x| ≤ G x := fun p => by grw [Pi.abs_apply, Pi.mul_apply, abs_mul, one, one_mul, abs_of_nonneg ((part x).2.1 p)]
  refine ⟨G, fun x => ⟨(part x).1, (part x).2.1, low x⟩, fun dm => ?_⟩
  have key : X (on Ω v * (m * u)) * Θ.rename (on Ω) - ∑ x, C.patch.form ((atlas N Ω c τ).weight C f) x.1 x.2 * X (m * G x) ∈ void (space Ω) := by
    rw [← Ideal.Quotient.eq, ← sum, Finset.mul_sum, Finset.mul_sum, map_mul, void_sum fun x => h.mul_div smooth (dm x) ((small x).trans ((low x).trans le)), Finset.sum_mul, map_sum]
    exact Finset.sum_congr rfl fun x _ => Ideal.Quotient.eq.2 (h.void_eq smooth _ _ (dm x) ((small x).trans (piece x)) ((small x).trans ((low x).trans le)))
  filter_upwards [B.net.isFar_test (i := C) (admits_atlas fib σ).choose_spec smooth.mem near h.core, mem_void.1 key, eventually_all.2 fun x => eventually_div (part x).1]
    with T far key dG on a b χ χ' t t' eq
  ext M
  have := key a χ t M
  simp only [map_sub, LinearMap.sub_apply, Pi.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply, Finset.sum_apply] at this
  rw [this, ← sum, res_sum (fun x => ⟨dG x, (part x).2.1⟩) ((far b χ' t').1.mono (sum ▸ on))]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [op_mul, ← eq, ← res_op ⟨dG x, (part x).2.1⟩]
  exact thick_top.res_congr ⟨dG x, (part x).2.1⟩ (fun N _ o => (far b χ' t').cycle (on _ (o.mono fun p _ => low x p))
    (o.mono fun p q => ((le_max_iff.1 (piece x p)).resolve_right q.not_ge).trans (sub_le_sub_right (h.mem p).2 _))) trivial

theorem res_zero (le : ∀ p, u p ≤ max (W p - e p) 0) : ∀ᶠ T in (space Ω).rich, T.LiesOn u ≤ T.LiesOn S → ∀ ⦃a χ⦄, T.IsTest (T.LiesOn S) a χ → T.res u (B.net.test T f S χ) = 0 := by
  filter_upwards [B.net.isFar_test (i := C) (admits_atlas fib σ).choose_spec smooth.mem near h.core, eventually_div div, C.patch.vanishes fib.div div zero_le_one
    fun p _ q ne => ((le p).trans (h.cover p q (ne_of_eq_of_ne (Atlas.weight_eq (i := C) smooth.mem q).symm ne))).trans (one_mul _).ge] with T far div zero on a χ t
  exact (funext fun M => thick_top.res_congr (s := 0) ⟨div, pos⟩ (fun N _ o => zero a χ _ (t.mono fun _ m => m.mono (by simp)) (far a χ t) N (on N o) o) trivial).trans (map_zero _)

theorem res_inf (le : u ≤ on Ω W ⊔ 0) : ∀ᶠ T in (space Ω).rich, T.LiesOn u ≤ T.LiesOn S → ∀ ⦃a χ⦄, T.IsTest (T.LiesOn S) a χ →
    T.res u (B.net.test T f S χ) = T.res (u ⊓ on Ω e) (B.net.test T f S χ) := by
  have d := inf_div div h.div
  filter_upwards [B.net.isFar_test (i := C) (admits_atlas fib σ).choose_spec smooth.mem near h.core, eventually_div d, eventually_div (sub_mem div d),
    h.res_zero smooth near fib B (sub_mem div d) (sub_nonneg.2 inf_le_left) fun p => by
      have : u p ≤ max (W p) 0 ∧ _ := ⟨le p, (h.mem p).1⟩
      show u p - min (u p) (e p) ≤ _
      clear * - this; grind] with T far d d' zero on a χ t
  ext M
  have := thick_top.res_add (M := M) ⟨d, le_inf pos fun p => (h.mem p).1⟩ ⟨d', sub_nonneg.2 inf_le_left⟩ ((far a χ t).1.mono fun M o => on M (by simpa using o)) trivial
  rwa [add_sub_cancel, zero (fun M o => on M (o.mono fun p _ => sub_le_self _ (le_min (pos p) (h.mem p).1))) t, Pi.zero_apply, add_zero] at this

theorem res_eq (le : u ≤ on Ω e) : ∀ᶠ T in (space Ω).rich, T.LiesOn u ≤ T.LiesOn S → ∀ ⦃a χ⦄, T.IsTest (fun _ => True) a χ →
    T.res u (B.net.test T f S χ) = T.op (X (on Ω v * u) * Θ.rename (on Ω)) χ := by
  obtain ⟨G, part, k⟩ := h.res_mul smooth near fib B div pos le (m := 1) (by simp)
  simp only [one_mul] at k
  filter_upwards [k (part · |>.1), eventually_all.2 fun x => eventually_div (part x).1] with T k d on a χ t
    using k on t (t.mono (by simp)) fun x => funext fun _ => thick_top.res_eq_op ⟨d x, (part x).2.1⟩ t.1 trivial

theorem res_square {C' : Chart N Ω c' τ'} {e' v' Θ'} (h' : C'.Carries W' e' v' Θ' F) (smooth' : IsSmooth F) (near' : F.support ⊆ {z | |spot z - σ'| ≤ 1 / 4}) (fib' : IsFibre N c' τ' S)
    (B' : ChartNet N Ω c' τ') (le : u ≤ on Ω W ⊔ 0) (le' : u ≤ on Ω W' ⊔ 0) : ∀ᶠ T in (space Ω).rich, T.LiesOn u ≤ T.LiesOn S → ∀ ⦃a b χ⦄ ⦃r : ℝ⦄, T.IsTest (fun _ => True) a χ →
      T.IsTest (T.LiesOn S) b (r • B.net.test T f S χ) → T.res u (B'.net.test T F S (r • B.net.test T f S χ)) =
        r • T.op (X (on Ω v * on Ω v' * (u ⊓ (on Ω e ⊓ on Ω e'))) * (Θ.rename (on Ω) * Θ'.rename (on Ω))) χ := by
  obtain ⟨μ, eμ⟩ : ∃ μ, u ⊓ (on Ω e ⊓ on Ω e') = μ := ⟨_, rfl⟩
  have d : μ ∈ (space Ω).Div := eμ ▸ inf_div div (inf_div h.div h'.div)
  have d' := sub_mem (inf_div div h'.div) d
  have p : 0 ≤ μ := eμ ▸ le_inf pos (le_inf (h.mem · |>.1) (h'.mem · |>.1))
  have l : μ ≤ on Ω e := eμ ▸ inf_le_right.trans inf_le_left
  have l' : μ ≤ u ⊓ on Ω e' := eμ ▸ inf_le_inf_left _ inf_le_right
  obtain ⟨G, part, k⟩ := h'.res_mul smooth' near' fib' B' d p (l'.trans inf_le_right) (m := on Ω v) h.abs_le
  obtain ⟨G', part', k'⟩ := h'.res_mul smooth' near' fib' B' d' (sub_nonneg.2 l') ((sub_le_self _ p).trans inf_le_right) (m := 0) (by simp)
  filter_upwards [k fun x => h.mul_div smooth (part x).1 ((abs_of_nonneg (part x).2.1).trans_le ((part x).2.2.trans l)), k' (by simp), h'.res_inf smooth' near' fib' B' div pos le',
    B'.net.isFar_test (i := C') (admits_atlas fib' σ').choose_spec smooth'.mem near' h'.core, eventually_div d, eventually_div d',
    eventually_all.2 fun x => h.res_eq smooth near fib B (part x).1 (part x).2.1 ((part x).2.2.trans l),
    eventually_all.2 fun x => h.res_zero smooth near fib B (part' x).1 (part' x).2.1 fun p => ((part' x).2.2 p).trans (by
      have : u p ≤ max (W p) 0 ∧ _ := ⟨le p, (h.mem p).1⟩
      rw [← eμ]; show min (u p) (e' p) - min (u p) (min (e p) (e' p)) ≤ _
      generalize u p = u, W p = W, e p = x, e' p = y at this; clear * - this; grind (splits := 30))] with T k k' inf far d d' one zero on a b χ r t t'
  have sub {G} (l : G ≤ u ⊓ Infinity.True.Finite.on Ω e') : T.LiesOn G ≤ T.LiesOn S := fun M o => on M (o.mono fun p _ => (l p).trans inf_le_left)
  have null : T.op (X 0) = 0 := by simp [op_X, Sheaves.log, shift_zero]
  replace k := k (sub l') ((thick_top.exists_op t (Θ.rename (Infinity.True.Finite.on Ω))).choose_spec.smul r) t' fun x => by
    rw [map_smul, one x (sub ((part x).2.2.trans l')) t, op_mul, map_smul]
  replace k' := k' (sub (sub_le_self _ p)) t t' fun x => by simp [zero x (sub ((part' x).2.2.trans (sub_le_self _ p))) (t.mono (by simp)), null]
  ext M
  have := thick_top.res_add (M := M) ⟨d, p⟩ ⟨d', sub_nonneg.2 l'⟩ ((far b _ t').1.mono fun M o => sub (by simp) M o.2) trivial
  rw [add_sub_cancel, k, k'] at this
  rw [inf on t', this, eμ, map_smul, ← op_mul, mul_assoc (X _), mul_comm (rename _ Θ'), mul_left_comm (_ : Ω → ℝ), mul_assoc (_ : Ω → ℝ)]
  simp [null]

end Chart.Carries

variable [NeZero n]

theorem Splits.hasSum {a : ℕ → ℝ} {g} (h : Splits a g F σ) (smooth : IsSmooth F) (fib : IsFibre N c τ S) (B : ChartNet N Ω c τ) :
    ∀ᶠ T in (space Ω).rich, ∃ E : ℕ → ℝ, Summable E ∧ ∀ ⦃b χ⦄, T.IsTest (T.LiesOn S) b χ → (∀ i, T.IsTest (T.LiesOn S) (E i * b) (a i • B.net.test T (g i) S χ)) ∧
      ∀ M, T.LiesOn S M → HasSum (fun i => a i * B.net.test T (g i) S χ M) (B.net.test T F S χ M) := by
  obtain ⟨⟨_, adm⟩, _, _, b⟩ := And.intro (admits_atlas fib σ) B.bounded
  have fast d : ∃ K : ℕ → ℝ, Summable (fun i => |a i| * K i) ∧ ∀ i, B.net.Decays (g i) d (K i) := by
    obtain ⟨e, A, k⟩ := B.decays d
    obtain ⟨K, s, f⟩ := h.falls e
    exact ⟨(A * K ·), by simpa only [mul_left_comm] using s.mul_left A, fun i => k (f i)⟩
  have lim := Infinity.True.tendsto_test B.net b adm fib.convexOn smooth.mem (fun i => ⟨(h.1 i).mem, h.2 i⟩) h.sum fast
  choose d E bound using B.net.exists_bound b
  choose K s decays using fast
  filter_upwards [lim, eventually_absorbs (Atlas.Net.Bounded.convex (N := B.net) b),
    eventually_countable_forall.2 fun x : ℕ × ℕ => bound x.1 adm fib.convexOn (h.1 x.2).mem (h.2 _) (decays _ _)] with T lim ⟨R, one, nef⟩ bound
  have sum := (s (d T.C)).mul_left (E T.C * R ^ d T.C)
  refine ⟨_, sum, fun b χ t => ?_⟩
  have k i := ((bound (T.C, i) rfl R b χ one nef t).2.smul (a i)).of_le (a := E T.C * R ^ d T.C * (|a i| * K (d T.C) i) * b) (le_of_eq (by ring))
  exact ⟨k, fun M o => ((Objects.IsTest.tsum k (sum.mul_right b)).1 M o).hasSum_iff_tendsto_nat.2 (lim b χ t M o)⟩

end FormsAsCovers.Summit.Fibres
