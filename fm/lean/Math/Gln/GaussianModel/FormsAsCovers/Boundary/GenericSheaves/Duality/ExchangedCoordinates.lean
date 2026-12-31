import Gln.GaussianModel.FormsAsCovers.SheafTests.SumOverPatches

noncomputable section

namespace FormsAsCovers.Boundary.Long.Mirror

open FormsAsCovers.Tests Filter Topology Space Sheaves
open MvPolynomial (X C aeval)

variable {P Λ Λ' ι L : Type} [PseudoMetricSpace Λ] [PseudoMetricSpace Λ'] {k : ℕ} {Y : Space P} {e u u' D B : P → ℝ} {g : P → Λ} {g' : P → Λ'}
  {ζ ξ ζ' ξ' : Poly P} {r s : Λ → ℝ}

variable (Y e g) in
def Scales (r : Λ → ℝ) (ξ ζ : Poly P) : Prop := Y.Freezes e g ζ fun x => C (r x) * ξ

namespace Scales

theorem congr (h : Scales Y e g r ξ ζ) (a : ζ = ζ') (b : ∀ x, C (r x) * ξ = C (s x) * ξ') : Scales Y e g s ξ' ζ' := by simpa only [Scales, a, b] using h

theorem trans : Scales Y e g r ξ ζ → Scales Y e g s ξ' ξ → Scales Y e g (r * s) ξ' ζ
  | ⟨K, h⟩, ⟨K', h'⟩ => ⟨fun T => K T + |K' T|, fun ε p x => by
    obtain ⟨U, m, W, z, l⟩ := h ε p x
    obtain ⟨U', m', W', z', l'⟩ := h' (ε * (|r x| + 1)⁻¹) (by positivity) x
    refine ⟨_, inter_mem m m', W + C (r x * (|r x| + 1)⁻¹) * W', ?_, (l.and l').mono fun T l => ?_⟩
    · have sub {V ζ} (i : U ∩ U' ⊆ V) (z : ζ ∈ Y.null ((g ⁻¹' V).indicator e)) : ζ ∈ Y.null ((g ⁻¹' (U ∩ U')).indicator e) :=
        null_indicator z fun p q => ⟨(Set.indicator_of_mem (indicator_pos.1 q).1 _).le, i (indicator_pos.1 q).1⟩
      convert add_mem (sub Set.inter_subset_left z) (Ideal.mul_mem_left _ (C (r x)) (sub Set.inter_subset_right z')) using 1
      simp only [Pi.mul_apply, map_mul]; ring
    rw [map_add, map_mul, MvPolynomial.aeval_C]
    refine l.1.add (((normLE_const _).mul l.2).mono ?_)
    grw [le_abs_self (K' T), abs_mul, abs_inv, abs_of_pos (a := |r x| + 1) (by positivity), mul_inv_le_one_of_le₀ (by simp) (by positivity), one_mul]⟩

theorem mul (h : Scales Y e g r ξ ζ) (h' : Scales Y e g s ξ' ζ') : Scales Y e g (r * s) (ξ * ξ') (ζ * ζ') :=
  trans (ξ := ξ * ζ') (by simpa only [Scales, mul_assoc] using Freezes.mul h ζ') (by simpa only [Scales, mul_assoc, mul_comm ξ] using Freezes.mul h' ξ)

theorem add (h : Scales Y e g r ξ ζ) (h' : Scales Y e g r ξ' ζ') : Scales Y e g r (ξ + ξ') (ζ + ζ') := by simpa only [Scales, mul_add] using Freezes.add h h'

theorem pow (h : Scales Y e g r ξ ζ) : ∀ k : ℕ, Scales Y e g (r ^ k) (ξ ^ k) (ζ ^ k)
  | 0 => by simpa [Scales] using Freezes.const
  | k + 1 => by simpa only [pow_succ] using (h.pow k).mul h

protected theorem geom (h : Scales Y e g r ξ ζ) (h' : Scales Y e g r ξ' ζ') : ∀ k : ℕ, Scales Y e g (r ^ k) (geom (k + 1) ξ ξ') (geom (k + 1) ζ ζ')
  | 0 => by simpa [Tests.geom] using h.pow 0
  | k + 1 => by rw [geom_succ, geom_succ (u := ζ)]; exact (h'.pow _).add (pow_succ' r k ▸ h.mul (h.geom h' k))

end Scales

variable (k g) in
def theta (w : Weight Λ) (u u' : P → ℝ) : Poly P := X (weigh g w u) * geom (k - 1) (X u) (-X u') - X (weigh g w u') * (-X u') ^ (k - 2)

theorem scales_theta (h : Y.IsLabel e g) (two : 2 ≤ k) (w : Weight Λ) (a : u ∈ Y.Div ∧ Below u e) (b : u' ∈ Y.Div ∧ Below u' e) :
    Scales Y e g w (geom k (X u) (-X u')) (theta k g w u u') := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' two
  unfold Scales theta
  convert ((h.label_constant_weigh w a.1 a.2).mul (geom (m + 2 - 1) (X u) (-X u'))).sub ((h.label_constant_weigh w b.1 b.2).mul ((-X u') ^ (m + 2 - 2))) using 2
  rw [geom_succ]; simp only [Nat.add_sub_cancel, Nat.add_one_sub_one]; ring

theorem below_weigh (h : Y.IsLabel e g) (w : Weight Λ) (o : 0 ≤ u) (l : u ≤ e) : Below (weigh g w u) e := by
  obtain ⟨K, c, m⟩ := h.compact
  obtain ⟨B, b⟩ := c.exists_bound_of_continuousOn w.continuous.continuousOn
  refine ⟨|B|, abs_nonneg _, fun p => ?_⟩
  grw [← l p, weigh, abs_mul, abs_of_nonneg (o p)]
  obtain z | q := (o p).eq_or_lt
  · simp [← z]
  · exact mul_le_mul_of_nonneg_right ((b _ (m p (q.trans_le (l p)))).trans (le_abs_self B)) q.le

theorem form_swap {π : Patch Y k Λ} {π' : Patch Y k Λ'} {ρ v w : Weight Λ} {w' : Weight Λ'} {i j i' j'} (same : π'.e = π.e) (le : D ≤ π.e)
    (hv : ∀ p, 0 < π.e p → w' (π'.label p) = v (π.label p)) (hw : ∀ x, w x = v x * (-ρ x) ^ (k - 1))
    (ha : X (π'.a i') - X (weigh π.label ρ (π.b j)) ∈ Y.null D) (hb : X (π'.b j') - X (weigh π.label ρ (π.a i)) ∈ Y.null D) :
    π.form w i j - π'.form w' i' j' ∈ Y.null D := by
  have a := And.intro (π.weigh_a ρ i) (below_weigh π.isLabel ρ (π.left.nonneg i) (π.left.le i))
  have b := And.intro (π.weigh_b ρ j) (below_weigh π.isLabel ρ (π.right.nonneg j) (π.right.le j))
  have eq {u} (h : Below u π.e) : weigh π'.label w' u = weigh π.label v u := funext fun p => by
    obtain z | q := (π.isLabel.nonneg p).eq_or_lt
    · obtain ⟨c, -, l⟩ := h
      simp [weigh, show u p = 0 by simpa [← z] using l p]
    · rw [weigh, weigh, hv p q]
  rw [← sub_add_sub_cancel _ (theta k π.label v (weigh π.label ρ (π.b j)) (weigh π.label ρ (π.a i)))]
  refine add_mem ?_ ?_
  · have x : Scales Y π.e π.label (-ρ) (-X (π.b j)) _ := Scales.congr (π.isLabel.label_constant_weigh ρ (π.right.div j) (π.below_b j)) rfl (by simp)
    have y : Scales Y π.e π.label (-ρ) (X (π.a i)) (-X (weigh π.label ρ (π.a i))) := by
      simpa [Scales] using (π.isLabel.label_constant_weigh ρ (π.left.div i) (π.below_a i)).mul (-1)
    have z := x.geom y (k - 1)
    rw [Nat.sub_add_cancel (one_le_two.trans π.two_le), geom_comm] at z
    exact π.isLabel.null ((π.freezes_form w i j).sub ((scales_theta π.isLabel π.two_le v b a).trans z)) (fun p _ => le p) fun x => ⟨_, univ_mem, by simp [hw, Patch.theta]⟩
  rw [theta, ← eq a.2, ← eq b.2]
  refine π'.isLabel.null (Freezes.sub (scales_theta π'.isLabel π.two_le w' (same ▸ b) (same ▸ a)) (π'.freezes_form w' i' j')) (fun p _ => same ▸ le p) fun x => ⟨_, univ_mem, ?_⟩
  rw [Set.preimage_univ, Set.indicator_univ]
  simp only [Space.mem_null, Patch.theta, map_sub, map_mul, map_geom, map_neg, mk_X, sub_eq_zero] at ha hb ⊢
  rw [ha, hb]

theorem null_of_int {κ : Type} [Finite κ] (h : Y.IsLabel e g) (h' : Y.IsLabel u g') (le : ∀ p, 0 < D p → D p ≤ e p ∧ D p ≤ u p) {F : κ → Λ → Λ' → ℝ}
    (c : ∀ i, Continuous (F i).uncurry) {γ : P → κ → ℤ} (eq : ∀ p, 0 < D p → ∀ i, F i (g p) (g' p) = γ p i)
    (z : ∀ m G, (∀ p, 0 < G p → G p = D p ∧ γ p = m) → ζ ∈ Y.null G) : ζ ∈ Y.null D := by
  obtain ⟨K, k, mem⟩ := h.compact
  refine h'.null .const (le · · |>.2) fun x' => ⟨_, k.eventually_forall_of_forall_eventually (P := fun y' y => ∀ i, |F i y y' - F i y x'| < 4⁻¹) fun y _ =>
    eventually_all.2 fun i => (((c i).comp continuous_swap).sub (((c i).uncurry_right x').comp continuous_snd)).abs.continuousAt.eventually_lt_const (by simp), ?_⟩
  refine h.null .const (fun p q => (Set.indicator_of_mem (indicator_pos.1 q).1 _).trans_le (le p (indicator_pos.1 q).2).1) fun x =>
    ⟨{y | ∀ i, |F i y x' - F i x x'| < 4⁻¹}, eventually_all.2 fun i => (((c i).uncurry_right x').sub continuous_const).abs.continuousAt.eventually_lt_const (by simp),
      z (fun i => round (F i x x')) _ fun p q => ?_⟩
  obtain ⟨a, q⟩ := indicator_pos.1 q
  obtain ⟨b, q⟩ := indicator_pos.1 q
  refine ⟨(Set.indicator_of_mem a _).trans (Set.indicator_of_mem b _), funext fun i => .symm (round_eq_iff.2 ?_)⟩
  have a := abs_lt.1 (a i)
  have b := abs_lt.1 (b _ (mem p (q.trans_le (le p q).1)) i)
  constructor <;> linarith [eq p q i]

structure Within (π : Patch Y k Λ) (D : P → ℝ) : Prop where
  div : D ∈ Y.Div
  nonneg : 0 ≤ D
  le : D ≤ π.e

theorem Within.isFrame {π : Patch Y k Λ} {a : Fin k → P → ℝ} (h : Within π D) (f : Y.IsFrame π.e a) : Y.IsFrame D (a · ⊓ D) where
  div i := inf_div (f.div i) h.div
  nonneg i p := le_min (f.nonneg i p) (h.nonneg p)
  le _ _ := min_le_right ..
  zero p := (f.zero p).imp fun _ e => by simpa [e] using h.nonneg p
  flat i j := (f.flat i j).imp fun _ => .imp_right fun e p m => by
    obtain ⟨x, y⟩ : a i p < D p ∧ a j p < D p := by simpa using m
    simpa [x.le, y.le] using e ⟨x.trans_le (h.le p), y.trans_le (h.le p)⟩

def Within.patch {π : Patch Y k Λ} (h : Within π D) : Patch Y k Λ where
  e := D
  label := π.label
  a := (π.a · ⊓ D)
  b := (π.b · ⊓ D)
  main := 0
  two_le := π.two_le
  isLabel := ⟨h.div, h.nonneg, π.isLabel.compact.imp fun _ => .imp_right fun m p q => m p (q.trans_le (h.le p)),
    fun d ⟨c, o, l⟩ => π.isLabel.weighs d ⟨c, o, fun p => by grw [l, h.le p]⟩⟩
  left := h.isFrame π.left
  right := h.isFrame π.right
  twice p j _ l := (l.not_ge (add_nonneg ((h.isFrame π.left).nonneg j p) ((h.isFrame π.right).nonneg j p))).elim

theorem Within.cycle {A : Atlas Y k Λ ι L} {i S c f} (h : Within (A.patch i) D) (N : A.Net) (b : A.Admits S B c) (s : f ∈ A.smooth) (z : f.support ⊆ S)
    (al : ∀ j p, 0 < (A.patch j).e p → 0 < D p → f (A.point j p) ≠ 0 → A.point j p = A.point i p) :
    ∀ᶠ T in Y.rich, ∀ r r' a χ, T.IsTest (T.LiesOn B) a χ → ∀ M, T.LiesOn B M → T.LiesOn (h.patch.piece r r') M →
      N.test T f B χ M = T.op (h.patch.form (A.weight i f) r r') χ M := by
  let π (o : Option ι) := o.elim h.patch A.patch
  have le (o) : (π o).e ≤ (A.patch (o.getD i)).e := by cases o; exacts [h.le, le_rfl]
  have side {o o' u v u' v'} (du : u ∈ Y.Div) (dv : v ∈ Y.Div) (eu : u' = u ⊓ (π o).e) (ev : v' = v ⊓ (π o').e) {Q : Set P}
      (z : X u - X v ∈ Y.null (Q.indicator (((A.patch (o.getD i)).e - u) ⊓ ((A.patch (o'.getD i)).e - v)))) :
      X u' - X v' ∈ Y.null (Q.indicator (((π o).e - u') ⊓ ((π o').e - v'))) := by
    subst eu ev
    set F := Q.indicator (((π o).e - u ⊓ (π o).e) ⊓ ((π o').e - v ⊓ (π o').e))
    have on {p} (q : 0 < F p) : p ∈ Q ∧ u p < (π o).e p ∧ v p < (π o').e p := by simpa using indicator_pos.1 q
    replace z := null_indicator (D := F) z fun p q => ⟨(Set.indicator_of_mem (on q).1 _).trans_le <| min_le_min
      (sub_le_sub (le o p) (le_min le_rfl (on q).2.1.le)) (sub_le_sub (le o' p) (le_min le_rfl (on q).2.2.le)), (on q).1⟩
    rw [← toChow_eq] at z ⊢
    exact (cls_congr (fun p q => min_eq_left (on q).2.1.le) (inf_div du (π o).isLabel.div) du).trans
      (z.trans (cls_congr (fun p q => min_eq_left (on q).2.2.le) (inf_div dv (π o').isLabel.div) dv).symm)
  have ea (o r) : (π o).a r = (A.patch (o.getD i)).a r ⊓ (π o).e := by cases o; exacts [rfl, left_eq_inf.2 ((A.patch _).left.le r)]
  have eb (o r) : (π o).b r = (A.patch (o.getD i)).b r ⊓ (π o).e := by cases o; exacts [rfl, left_eq_inf.2 ((A.patch _).right.le r)]
  let A' : Atlas Y k Λ (Option ι) L := ⟨π, fun o => A.point (o.getD i), (·.elim ∅ A.core),
    by rintro (_ | o) j p q m; exacts [m.elim, (A.le (q.trans_le (le j p)) m).imp_left (le j p).trans],
    fun _ _ r s => side ((A.patch _).left.div r) ((A.patch _).left.div s) (ea ..) (ea ..) (A.left _ _ r s),
    fun _ _ r s => side ((A.patch _).right.div r) ((A.patch _).right.div s) (eb ..) (eb ..) (A.right _ _ r s)⟩
  have smooth {f} (s : f ∈ A.smooth) : f ∈ A'.smooth := by rintro (_ | j); exacts [(s i).imp fun _ e p q => e p (q.trans_le (h.le p)), s j]
  let N' : A'.Net := ⟨(some <| N.chart ·), N.bump, (smooth <| N.smooth ·), N.mem, N.core, fun o => (N.finite (o.getD i)).imp fun _ k p q => k p (q.trans_le (le o p))⟩
  rw [h.patch.form_eq (w' := A'.weight none f) fun p q => (Atlas.weight_eq s (q.trans_le (h.le p))).trans (Atlas.weight_eq (i := none) (smooth s) q).symm]
  exact N'.cycle (i := none) (c := c) ⟨b.1, b.2, b.3, by rintro (_ | j); exacts [fun _ _ m => m.elim, b.le j]⟩ (smooth s) z fun j p q => al _ p (q.trans_le (le j p))

end FormsAsCovers.Boundary.Long.Mirror
