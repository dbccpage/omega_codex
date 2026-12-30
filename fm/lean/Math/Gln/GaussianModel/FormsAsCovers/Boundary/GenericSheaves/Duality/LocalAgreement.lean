import Gln.GaussianModel.FormsAsCovers.SheafTests.SumOverPatches

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open FormsAsCovers.Tests Filter Topology Space Sheaves Finset

variable {P Λ ι L Λ' ι' L' : Type} [PseudoMetricSpace Λ] [PseudoMetricSpace Λ'] {k : ℕ} {Y : Space P} {B B' D D' : P → ℝ}
  {A : Atlas Y k Λ ι L} {A' : Atlas Y k Λ' ι' L'} {N : A.Net} {N' : A'.Net} {f : L → ℝ} {f' : L' → ℝ} {t t' : ∀ T : Sheaves P, (T.Ob → ℝ) → T.Ob → ℝ}

variable (N f B) in
structure Valid : Prop where
  bounded : ∃ H m, N.Bounded H m
  admits : A.Admits f.support B 1
  concave : Y.ConvexOn {p | 0 < B p} (-B)
  rapid : N.Rapid f.support f

theorem Valid.additive (h : Valid B N f) : ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (fun _ => True) a χ → T.Additive (T.LiesOn B) (N.test T f B χ) :=
  have ⟨_, _, b⟩ := h.bounded
  (N.isTest b h.admits h.concave h.rapid).mono fun _ ⟨_, k⟩ a χ t => (k a χ (t.mono (by simp))).2.1

theorem Valid.tail (h : Valid B N f) {G : ℕ → P → ℝ} (div : ∀ n, G n ∈ Y.Div)
    (le : ∀ n, ∀ l < n, ∀ p, f (A.point (N.chart l) p) ≠ 0 → G n p ≤ B p - (A.patch (N.chart l)).e p) :
    ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (T.LiesOn B) a χ → ∃ E : ℝ, ∀ (n : ℕ) M, T.LiesOn B M → T.LiesOn (G n) M → |N.test T f B χ M| ≤ E / (n + 1) * T.mass M := by
  obtain ⟨H, m, bd⟩ := h.bounded
  let u (n) := ∏ j ∈ range n, (1 - N.bump j)
  have su (n) : u n ∈ A.smooth := prod_mem fun j _ => sub_mem (one_mem _) (N.smooth j)
  have mem (n x) : u n x ∈ Set.Icc 0 1 := by
    rw [show u n x = _ from prod_apply ..]
    exact unitInterval.prod_mem fun j _ => Set.Icc.one_sub_mem (N.mem j x)
  have less {v : L → ℝ} {x} (m : v x ∈ Set.Icc 0 1) : |(v * f) x| ≤ |f x| := by grw [Pi.mul_apply, abs_mul, abs_of_nonneg m.1, m.2, one_mul]
  have rapid {v} (s : v ∈ A.smooth) (m : ∀ x, v x ∈ Set.Icc 0 1) : N.Rapid f.support (v * f) :=
    ⟨mul_mem s h.rapid.1, fun _ => right_ne_zero_of_mul, fun d => (h.rapid.decays d).imp fun _ k => ⟨k.1, fun l x z => (less (m x)).trans (k.2 l x z)⟩⟩
  have r (n) := rapid (su n) (mem n)
  have r' (n) := rapid (sub_mem (one_mem _) (su n)) fun x => Set.Icc.one_sub_mem (mem n x)
  choose d E bound using N.exists_bound bd
  choose K dec using h.rapid.decays
  have small (d n : ℕ) : N.Decays (u n * f) d (K (d + 1) / (n + 1)) := by
    have := (dec (d + 1)).1
    refine ⟨by positivity, fun l x z => ?_⟩
    by_cases o : u n x = 0
    · rw [Pi.mul_apply, o, zero_mul, abs_zero]; positivity
    grw [less (mem n x), (dec (d + 1)).2 (max l n) x fun j m => (lt_max_iff.1 m).elim (z j) fun l e => o (N.prod_eq_zero l e), div_div, pow_succ']
    gcongr <;> simp
  filter_upwards [eventually_absorbs bd.convex, eventually_countable_forall.2 fun n => N.linear bd h.admits h.concave (r n) (r' n) 1 1,
    eventually_countable_forall.2 fun C => eventually_countable_forall.2 fun n => bound C h.admits h.concave (r n).1 (r n).2 (small _ n),
    eventually_countable_forall.2 fun n => N.vanishes h.admits (r' n).1 (r' n).2 (div n) zero_le_one fun i p _ q m z => by
      obtain ⟨l, lt, ne⟩ := exists_ne_one_of_prod_ne_one ((prod_apply ..).symm.trans_ne (sub_ne_zero.1 (left_ne_zero_of_mul z)).symm)
      obtain ⟨a, b⟩ := A.le q (N.core l (by simpa using ne))
      linarith [le n l (mem_range.1 lt) p (b ▸ right_ne_zero_of_mul z), h.admits.le i p q m (right_ne_zero_of_mul z)]]
    with T ⟨R, one, nef⟩ lin bound zero a χ test
  refine ⟨E T.C * R ^ d T.C * K (d T.C + 1) * a, fun n M x y => ?_⟩
  have := lin n a χ test M x
  simp only [one_smul, ← add_mul, add_sub_cancel, one_mul, zero n a χ test M x y, add_zero] at this
  exact this ▸ ((bound _ n rfl R a χ one nef test).2.le x).trans_eq (by ring)

variable (Y B t t') in
structure Agree (D : P → ℝ) : Prop where
  div : D ∈ Y.Div
  eq : ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (fun _ => True) a χ → ∀ M, T.LiesOn (B ⊓ D) M → t T χ M = t' T χ M

variable (h : Valid B N f) (h' : Valid B' N' f')
include h h'

local notation "𝐀" => Agree Y (B ⊓ B') (fun T => N.test T f B) (fun T => N'.test T f' B')

theorem Valid.additive_sub : ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (fun _ => True) a χ → T.Additive (T.LiesOn (B ⊓ B')) (N.test T f B χ - N'.test T f' B' χ) := by
  filter_upwards [h.additive, h'.additive] with T x y a χ t using ((x a χ t).mono fun _ m => m.mono (by simp)).sub ((y a χ t).mono fun _ m => m.mono (by simp))

theorem Valid.cover {κ : Type} [Fintype κ] {F : κ → P → ℝ} (z : ∀ i, 𝐀 (F i)) (d : D ∈ Y.Div) {c : ℝ} (one : 1 ≤ c) (le : ∀ p, 0 < D p → ∃ i, D p ≤ c * F i p) : 𝐀 D := by
  refine ⟨d, ?_⟩
  filter_upwards [h.additive_sub h', eventually_all.2 (z · |>.eq), eventually_cover F (inf_div (inf_div h.admits.div h'.admits.div) d) (z · |>.div) c
    fun p q => (le p (lt_min_iff.1 q).2).imp fun _ => min_le_of_right_le] with T add z cov a χ t M m
  exact sub_eq_zero.1 (cov _ ((add a χ t).mono fun _ m => m.mono fun _ _ => min_le_left ..)
    (fun i N m => sub_eq_zero.2 (z i a χ t N (m.mono fun _ _ => min_le_min_right _ (min_le_left ..)))) M m)

theorem Valid.test_eq (x : ∀ i, ∃ D, 𝐀 D ∧ ∀ p, f (A.point i p) ≠ 0 → (A.patch i).e p ≤ D p) (y : ∀ i, ∃ D, 𝐀 D ∧ ∀ p, f' (A'.point i p) ≠ 0 → (A'.patch i).e p ≤ D p) :
    ∀ᶠ T in Y.rich, ∀ a χ, T.IsTest (fun _ => True) a χ → ∀ M, T.LiesOn B M → T.LiesOn B' M → N.test T f B χ M = N'.test T f' B' χ M := by
  have sup {D D'} (a : 𝐀 D) (b : 𝐀 D') : 𝐀 (D ⊔ D') :=
    h.cover h' (F := ![D, D']) (Fin.forall_fin_two.2 ⟨a, b⟩) (sup_div a.1 b.1) le_rfl fun p _ => by simp [le_total]
  have (n : ℕ) : ∃ D, 𝐀 D ∧ ∀ l ≤ n, ∀ p, (f (A.point (N.chart l) p) ≠ 0 → (A.patch (N.chart l)).e p ≤ D p) ∧
      (f' (A'.point (N'.chart l) p) ≠ 0 → (A'.patch (N'.chart l)).e p ≤ D p) := by
    choose D a x using x
    choose D' b y using y
    refine ⟨_, sup'_induction (nonempty_range_add_one (n := n)) (fun l => D (N.chart l) ⊔ D' (N'.chart l)) (fun _ a _ b => sup a b) fun _ _ => sup (a _) (b _), fun l le p => ?_⟩
    have := sup_le_iff.1 (le_sup' (fun l => D (N.chart l) ⊔ D' (N'.chart l)) (mem_range_succ_iff.2 le))
    exact ⟨fun z => (x _ p z).trans (this.1 p), fun z => (y _ p z).trans (this.2 p)⟩
  choose D agree le using this
  have dB := inf_div h.admits.div h'.admits.div
  have dG (n) := sub_mem dB (agree n).1
  have cv : Y.ConvexOn {p | 0 < (B ⊓ B') p} (-(B ⊓ B')) :=
    have ⟨_, a, x⟩ := h.concave; have ⟨_, b, y⟩ := h'.concave
    ⟨_, Y.sup_mem a b, fun p q => by rw [neg_inf]; exact congrArg₂ max (x (lt_min_iff.1 q.out).1) (y (lt_min_iff.1 q.out).2)⟩
  filter_upwards [h.additive_sub h', eventually_inf h.admits.div h'.admits.div, eventually_countable_forall.2 (agree · |>.eq),
    h.tail dG fun n l lt p z => sub_le_sub (min_le_left ..) ((le n l lt.le p).1 z), h'.tail dG fun n l lt p z => sub_le_sub (min_le_right ..) ((le n l lt.le p).2 z),
    eventually_countable_forall.2 fun n => eventually_isTest ![D n, B ⊓ B' - D n] (Fin.forall_fin_two.2 ⟨(agree n).1, dG n⟩) dB
      (le_inf h.admits.nonneg h'.admits.nonneg) cv 2 (fun p _ => Fin.exists_fin_two.2 <| (le_total ((B ⊓ B') p) (2 * D n p)).imp_right fun l =>
        show _ ≤ 2 * ((B ⊓ B') p - D n p) by linarith) one_le_two] with T add inf eq u v glue a χ t M m m'
  obtain ⟨E, u⟩ := u a χ (t.mono (by simp))
  obtain ⟨E', v⟩ := v a χ (t.mono (by simp))
  have lim := (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |E + E'|).mul_const (T.cost 1 ^ 2)).mul_const (T.mass M)
  rw [mul_zero, zero_mul, zero_mul] at lim
  refine sub_eq_zero.1 (abs_nonpos_iff.1 (ge_of_tendsto' lim fun n => (glue n _ _ (by positivity) (add a χ t) (Fin.forall_fin_two.2 ⟨fun X l => ?_, fun X l => ?_⟩)).le (inf M m m')))
  all_goals have := T.mass_nonneg X
  · rw [Pi.sub_apply, eq n a χ t X l, sub_self, abs_zero]; positivity
  have g : T.LiesOn (B ⊓ B' - D n) X := l.mono fun _ _ => min_le_right ..
  grw [Pi.sub_apply, abs_sub, u n X (l.mono (by simp)) g, v n X (l.mono (by simp)) g, ← le_abs_self]
  exact le_of_eq (by ring)

end FormsAsCovers.Boundary.Long.Mirror
