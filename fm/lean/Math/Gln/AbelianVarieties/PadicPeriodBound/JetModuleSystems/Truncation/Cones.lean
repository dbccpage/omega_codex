import Gln.AbelianVarieties.PadicPeriodBound.JetModuleSystems.Levels.LaurentMatrices
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.Cones.ProductsAndReading

open Filter Topology
open scoped NNReal
noncomputable section
namespace JetModuleSystems
open AbcFoundations HCone HeightLimitLattices Hadamard S
variable {X Y : Type*} [MetricSpace X] [Hadamard X] [HCone X] [MetricSpace Y] [Hadamard Y] [HCone Y]
def Sh (f : X → Y) : Prop := LipschitzWith 1 f ∧ (∀ x, nrm (f x) = nrm x) ∧ ∀ (c : ℝ≥0) x, f (c • x) = c • f x
theorem Sh.of {f : X → Y} (h : Iso f) : Sh f := ⟨h.1.lipschitz, h.nrm_eq, h.smul⟩
theorem Sh.ip {f : X → Y} (h : Sh f) (x y) : ip x y ≤ ip (f x) (f y) := inner_le_of_short_map h.1 h.2.1 x y
omit [Hadamard X] [Hadamard Y] in
theorem Sh.comp {Z : Type*} [MetricSpace Z] [HCone Z] {g : Y → Z} {f : X → Y} (k : Sh g) (h : Sh f) : Sh fun x => g (f x) :=
  ⟨(k.1.comp h.1).weaken (one_mul _).le, fun x => (k.2.1 _).trans (h.2.1 x), fun c x => (congrArg g (h.2.2 c x)).trans (k.2.2 _ _)⟩
theorem Sh.dist_eq {f : X → Y} (h : Sh f) {x y} (l : HCone.ip (f x) (f y) ≤ HCone.ip x y) : dist (f x) (f y) = dist x y := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq_eq, dist_sq_eq, h.2.1, h.2.1, le_antisymm l (h.ip x y)]
theorem Sh.box {f : X → Y} (h : Sh f) {x y} (l : HCone.ip (f x) (f y) ≤ HCone.ip x y) : f (x ⊞₂ y) = f x ⊞₂ f y :=
  map_box h.1 h.2.2 (h.dist_eq l)
omit [Hadamard X] in
theorem eq_of_norm_sq_add_le_two_mul_inner {x y : X} (h : nrm x ^ 2 + nrm y ^ 2 ≤ 2 * ip x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_sq_eq x y]) (sq_nonneg _)))
omit [Hadamard X] in
theorem norm_le_of_norm_sq_le_inner {x y : X} (h : nrm x ^ 2 ≤ ip x y) : nrm x ≤ nrm y := by
  by_contra n
  nlinarith [(le_abs_self _).trans (abs_coneInner_le x y), nrm_nonneg x, nrm_nonneg y, not_le.1 n]
omit [Hadamard X] in
theorem eq_of_nrm_le {x y : X} (h : nrm x ^ 2 ≤ ip x y) (l : nrm y ≤ nrm x) : x = y :=
  eq_of_norm_sq_add_le_two_mul_inner (by linarith [pow_le_pow_left₀ (nrm_nonneg y) l 2])
theorem inner_boxAdd_self (x y : X) : ip x (x ⊞₂ y) = nrm x ^ 2 + ip x y := by
  have := dist_sq_eq x (x ⊞₂ y)
  rw [dist_box_self, nrm_box_sq] at this; linarith
theorem isClosed_convex_inner_halfspace (n : X) (c : ℝ) : IsClosed {z | c ≤ ip n z} ∧ GConvex {z | c ≤ ip n z} :=
  ⟨isClosed_le continuous_const (continuous_coneInner.comp (.prodMk_right n)), fun x hx y hy t ht => le_trans (by
    nlinarith [mul_le_mul_of_nonneg_left (show c ≤ _ from hx) (sub_nonneg.2 ht.2), mul_le_mul_of_nonneg_left (show c ≤ _ from hy) ht.1])
    (gconcave_inner n x y t ht)⟩

section
variable {Γ : Set (X → X)} (h : ∀ g ∈ Γ, Sh g) {x n : X}
include h
theorem cone_and_isClosed_fixedPoints : IsClosedUnderAddSmul {y | ∀ g ∈ Γ, g y = y} ∧ IsClosed {y | ∀ g ∈ Γ, g y = y} :=
  ⟨⟨fun g k => nrm_eq_zero.1 (((h g k).2.1 _).trans nrm_zero), fun c y a g k => by rw [(h g k).2.2, a g k],
    fun y a z c g k => by rw [(h g k).box (by rw [a g k, c g k]), a g k, c g k]⟩, by
    simp only [Set.setOf_forall]
    exact isClosed_biInter fun g k => isClosed_eq (h g k).1.continuous continuous_id⟩
theorem isClosedConvexNonempty_fixedPoints : IsClosedConvexNonempty {y | ∀ g ∈ Γ, g y = y} := ⟨(cone_and_isClosed_fixedPoints h).2, (cone_and_isClosed_fixedPoints h).1.geodesically_convex, 0, (cone_and_isClosed_fixedPoints h).1.zero⟩
theorem prj_eq (x) : prj Γ x = proj {y | ∀ g ∈ Γ, g y = y} x :=
  have k := isClosedConvexNonempty_fixedPoints h
  have := Classical.epsilon_spec_aux ⟨(0 : X)⟩ (fun y => (∀ g ∈ Γ, g y = y) ∧ ∀ y', (∀ g ∈ Γ, g y' = y') → dist x y ≤ dist x y')
    ⟨_, proj_mem k x, fun _ => dist_proj_le k x⟩
  proj_unique k this.1 (this.2 _ (proj_mem k x))
theorem prj_fix (x) : ∀ g ∈ Γ, g (prj Γ x) = prj Γ x := prj_eq h x ▸ proj_mem (isClosedConvexNonempty_fixedPoints h) x
theorem prj_self (a : ∀ g ∈ Γ, g n = n) : prj Γ n = n := (prj_eq h n).trans (proj_eq_self (isClosedConvexNonempty_fixedPoints h) a)
theorem prj_lip : LipschitzWith 1 (prj Γ) := funext (prj_eq h) ▸ proj_lip (isClosedConvexNonempty_fixedPoints h)
theorem inner_projection_eq_norm_sq (x) : ip x (prj Γ x) = nrm (prj Γ x) ^ 2 := prj_eq h x ▸ (ip_proj_variance₂ (isClosedConvexNonempty_fixedPoints h) (cone_and_isClosed_fixedPoints h).1.2.1 x).1
theorem inner_le_inner_projection_of_fixed (x) (a : ∀ g ∈ Γ, g n = n) : ip x n ≤ ip (prj Γ x) n := prj_eq h x ▸ (ip_proj_variance₂ (isClosedConvexNonempty_fixedPoints h) (cone_and_isClosed_fixedPoints h).1.2.1 x).2 n a
theorem nrm_prj_le (x) : nrm (prj Γ x) ≤ nrm x := norm_le_of_norm_sq_le_inner ((coneInner_comm _ _).trans (inner_projection_eq_norm_sq h x)).ge
theorem inner_nonpos_of_projection_eq_zero (z : prj Γ x = 0) (a : ∀ g ∈ Γ, g n = n) : ip x n ≤ 0 := by simpa [z] using inner_le_inner_projection_of_fixed h x a
theorem prj_eq_of (a : ∀ g ∈ Γ, g n = n) (l : nrm n ^ 2 ≤ ip x n) (l' : nrm (prj Γ x) ≤ nrm n) : prj Γ x = n :=
  (eq_of_nrm_le (l.trans ((inner_le_inner_projection_of_fixed h x a).trans_eq (coneInner_comm _ _))) l').symm
theorem prj_mem {K : Set X} (c : IsClosed K) (v : GConvex K) (m : x ∈ K) (s : ∀ g ∈ Γ, ∀ z ∈ K, g z ∈ K) : prj Γ x ∈ K := by
  let p := prj Γ x
  have k : IsClosedConvexNonempty (K ∩ {z | nrm p ^ 2 ≤ ip p z}) := ⟨c.inter (isClosed_convex_inner_halfspace _ _).1, v.inter (isClosed_convex_inner_halfspace _ _).2, x, m, ((coneInner_comm _ _).trans (inner_projection_eq_norm_sq h x)).ge⟩
  obtain ⟨a, a'⟩ := proj_spec k (0 : X)
  have f : ∀ g ∈ Γ, g _ = _ := fun g e => proj_unique k ⟨s g e _ a.1, le_trans a.2 (((h g e).ip _ _).trans_eq (by rw [prj_fix h x g e]))⟩
    (by rw [dist_comm, dist_comm 0]; exact ((h g e).2.1 _).le)
  have q := a' x ⟨m, ((coneInner_comm _ _).trans (inner_projection_eq_norm_sq h x)).ge⟩
  rw [dist_comm 0, dist_comm 0, dist_sq_eq _ x, coneInner_comm] at q
  have r := inner_le_inner_projection_of_fixed h x f
  exact (eq_of_norm_sq_add_le_two_mul_inner (x := p) (by have := a.2; simp only [nrm, Set.mem_setOf_eq] at *; linarith)).symm.subst (motive := (· ∈ K)) a.1
theorem nrm_prj_mean {y : ℕ → X} {m : ℕ} (l : ∀ i < m, ip (prj Γ x) x ≤ ip (prj Γ x) (y i)) : m * nrm (prj Γ x) ≤ nrm (boxSum y m) := by
  have a := (Finset.sum_le_sum fun i k => l i (Finset.mem_range.1 k)).trans (sum_ip_le_ip_boxSum₂ _ y m)
  rw [coneInner_comm, inner_projection_eq_norm_sq h, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at a
  have c := norm_le_of_norm_sq_le_inner (x := (m : ℝ≥0) • prj Γ x) (y := boxSum y m) (by
    rw [nrm_smul, coneInner_smul_left, NNReal.coe_natCast]; nlinarith [mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α := ℝ) m)])
  rwa [nrm_smul] at c
variable {Γ' : Set (Y → Y)} (h' : ∀ g ∈ Γ', Sh g) {f : X → Y}
include h'
theorem nrm_prj_map (k : Sh f) (a : ∀ g' ∈ Γ', g' (f (prj Γ x)) = f (prj Γ x)) : nrm (prj Γ x) ≤ nrm (prj Γ' (f x)) :=
  k.2.1 _ ▸ norm_le_of_norm_sq_le_inner (by rw [k.2.1, ← inner_projection_eq_norm_sq h, coneInner_comm (f _)]; exact (k.ip _ _).trans (inner_le_inner_projection_of_fixed h' _ a))
theorem map_prj₀ {K : Set X} (c : IsClosed K) (v : GConvex K) (m : x ∈ K) (s : ∀ g ∈ Γ, ∀ z ∈ K, g z ∈ K) (l : LipschitzWith 1 f)
    (i : ∀ y ∈ K, ∀ z ∈ K, dist (f y) (f z) = dist y z) (e : ∀ g ∈ Γ, ∀ z ∈ K, ip (prj Γ' (f x)) (f z) ≤ ip (prj Γ' (f x)) (f (g z)))
    (a : ∀ g' ∈ Γ', g' (f (prj Γ x)) = f (prj Γ x)) (q : nrm (f (prj Γ x)) ^ 2 ≤ ip (f x) (f (prj Γ x))) : f (prj Γ x) = prj Γ' (f x) := by
  have := prj_mem h (K := K ∩ f ⁻¹' {z | nrm (prj Γ' (f x)) ^ 2 ≤ ip (prj Γ' (f x)) z}) (c.inter ((isClosed_convex_inner_halfspace _ _).1.preimage l.continuous))
    (fun y hy z hz t ht => ⟨v y hy.1 z hz.1 t ht, by
      rw [Set.mem_preimage, map_geo l (i y hy.1 z hz.1) ht]; exact (isClosed_convex_inner_halfspace _ _).2 (f y) hy.2 (f z) hz.2 t ht⟩)
    ⟨m, ((coneInner_comm _ _).trans (inner_projection_eq_norm_sq h' _)).ge⟩ fun g k z hz => ⟨s g k z hz.1, le_trans hz.2 (e g k z hz.1)⟩
  exact (prj_eq_of h' a q (norm_le_of_norm_sq_le_inner this.2)).symm
theorem map_prj {K : Set X} (c : IsClosed K) (v : GConvex K) (m : x ∈ K) (s : ∀ g ∈ Γ, ∀ z ∈ K, g z ∈ K) (k : Sh f)
    (i : ∀ y ∈ K, ∀ z ∈ K, dist (f y) (f z) = dist y z) (e : ∀ g ∈ Γ, ∀ z ∈ K, ∃ g' ∈ Γ', f (g z) = g' (f z))
    (e' : ∀ g' ∈ Γ', ∀ z ∈ K, ∃ g ∈ Γ, f (g z) = g' (f z)) : f (prj Γ x) = prj Γ' (f x) :=
  map_prj₀ h h' c v m s k.1 i (fun g a z hz => let ⟨g', a', q⟩ := e g a z hz
      ((h' g' a').ip _ _).trans_eq (by rw [q, prj_fix h' _ g' a']))
    (fun g' a' => let ⟨g, a, q⟩ := e' g' a' _ (prj_mem h c v m s); by rw [← q, prj_fix h x g a]) (by rw [k.2.1, ← inner_projection_eq_norm_sq h]; exact k.ip _ _)
end
theorem prj_iso {Γ : Set (X → X)} (h : ∀ g ∈ Γ, Sh g) {φ : X → X} (i : Isometry φ) (a : ∀ y, (∀ g ∈ Γ, g y = y) → φ y = y) (x) :
    prj Γ (φ x) = prj Γ x := by
  have k := isClosedConvexNonempty_fixedPoints h
  rw [prj_eq h, prj_eq h]
  refine proj_unique k (proj_mem k _) ?_
  rw [← i.dist_eq x, a _ (proj_mem k _), ← i.dist_eq x, a _ (proj_mem k x)]
  exact dist_proj_le k _ (proj_mem k x)

section
variable {n y y' : X} (a : ip n y = 0) (a' : ip n y' = 0) (c : ip n (y ⊞₂ y') ≤ 0)
include a a' c
theorem perp_add : ip n (y ⊞₂ y') = ip n y + ip n y' := le_antisymm (by linarith) (coneInner_box_superadditive _ _ _)
theorem cancel : dist (y ⊞₂ n) (y' ⊞₂ n) = dist y y' := dist_box_of_inner_add (perp_add a a' c)
theorem inner_orthogonalSum_eq : ip y' (y ⊞₂ n) = ip y' y := by rw [cone_inner_add_swap (perp_add a a' c), coneInner_comm y' n, a', add_zero]
theorem inner_orthogonal_sum_same_right : ip (y ⊞₂ n) (y' ⊞₂ n) = ip y y' + nrm n ^ 2 := by
  have := dist_sq_eq (y ⊞₂ n) (y' ⊞₂ n)
  rw [cancel a a' c, dist_sq_eq, nrm_box_sq, nrm_box_sq, coneInner_comm y n, coneInner_comm y' n] at this
  linarith
theorem flat3 : (y ⊞₂ n) ⊞₂ y' = (y ⊞₂ y') ⊞₂ n := by
  have p := inner_orthogonalSum_eq a a' c
  have q := perp_add a a' c
  have e₁ := coneInner_box_superadditive ((y ⊞₂ n) ⊞₂ y') (y ⊞₂ y') n
  have e₂ := coneInner_box_superadditive ((y ⊞₂ n) ⊞₂ y') y y'
  have e₃ := coneInner_box_superadditive y (y ⊞₂ n) y'
  have e₄ := coneInner_box_superadditive y' (y ⊞₂ n) y'
  have e₅ := coneInner_box_superadditive n (y ⊞₂ n) y'
  have e₆ := coneInner_box_superadditive n y n
  rw [coneInner_comm _ n] at e₁
  rw [coneInner_comm _ y, coneInner_comm _ y'] at e₂
  rw [inner_boxAdd_self] at e₃
  rw [coneInner_self] at e₄ e₆
  refine eq_of_norm_sq_add_le_two_mul_inner ?_
  simp only [nrm_box_sq]
  rw [coneInner_comm _ y', coneInner_comm y n, coneInner_comm (y ⊞₂ y') n] at *
  linarith [coneInner_comm y y']
theorem shear_le {g : X → X} (i : Iso g) (f : g (y ⊞₂ n) = y ⊞₂ n) (e : n ⊞₂ g n = y' ⊞₂ n) (l : nrm y' ≤ nrm n) :
    dist y y' ^ 2 ≤ nrm y ^ 2 - nrm n ^ 2 := by
  have p := coneInner_box_superadditive (y ⊞₂ n) n (g n)
  have q := i.cone_inner_map_map (y ⊞₂ n) n
  have r := inner_boxAdd_self n y
  rw [f] at q
  rw [e, inner_orthogonal_sum_same_right a a' c, q, coneInner_comm _ n, box_comm y, r] at p
  linarith [dist_sq_eq y y', pow_le_pow_left₀ (nrm_nonneg _) l 2]
end
theorem prj_box {Γ : Set (X → X)} (h : ∀ g ∈ Γ, Iso g) {C : Set X} (k : IsClosedUnderAddSmul C) (c : IsClosed C) {x n} (m : x ∈ C) (s : ∀ g ∈ Γ, ∀ z ∈ C, g z ∈ C)
    (a : ∀ g ∈ Γ, g n = n) (o : ∀ z ∈ C, ip n z = 0) : prj Γ (x ⊞₂ n) = prj Γ x ⊞₂ n :=
  have h' := fun g e => Sh.of (h g e)
  have p := prj_mem h' c k.geodesically_convex m s
  (map_prj₀ h' h' (f := (· ⊞₂ n)) c k.geodesically_convex m s (.of_dist_le_mul fun y z => by simpa using dist_box_left y z n)
    (fun y u z v => cancel (o y u) (o z v) (o _ (k.box u v)).le)
    (fun g e z _ => ((h g e).cone_inner_map_map _ _).ge.trans_eq (by rw [prj_fix h' _ g e, (h g e).box, a g e]))
    (fun g e => by rw [(h g e).box, a g e, prj_fix h' _ g e]) (by
      rw [inner_orthogonal_sum_same_right (o _ m) (o _ p) (o _ (k.box m p)).le, nrm_box_sq, inner_projection_eq_norm_sq h', coneInner_comm _ n, o _ p]; linarith)).symm
theorem inner_projection_le {C : Set X} (k : IsClosedUnderAddSmul C) {v V n : X} (h : ∀ z ∈ C, ip v z ≤ 0) (hV : V ∈ C) (o : 0 ≤ ip v V) (hn : n ∈ C) :
    ip (v ⊞₂ V) n ≤ ip V n := by
  have o' := le_antisymm (h V hV) o
  have key : ∀ z ∈ C, 2 * ip (v ⊞₂ V) z ≤ nrm V ^ 2 + nrm z ^ 2 := fun z hz => by
    have t := pow_le_pow_left₀ dist_nonneg (dist_triangle ((2 : ℝ≥0) • v) (v ⊞₂ V) ((2 : ℝ≥0) • z)) 2
    have u := (t.trans add_sq_le)
    simp only [dist_sq_eq, nrm_smul, coneInner_smul_left, coneInner_smul_right, nrm_box_sq, inner_boxAdd_self, o', NNReal.coe_ofNat, mul_pow] at u
    linarith [h z hz]
  refine le_of_forall_pos_le_add fun ε e => ?_
  let s : ℝ≥0 := ⟨ε / (nrm n ^ 2 + 1), by positivity⟩
  have s0 : (0 : ℝ) < s := div_pos e (by positivity)
  have s1 : (s : ℝ) * (nrm n ^ 2 + 1) = ε := div_mul_cancel₀ _ (by positivity)
  have a := key _ (k.box hV (k.smul s hn))
  have c := coneInner_box_superadditive (v ⊞₂ V) V (s • n)
  rw [coneInner_comm _ V, box_comm v, inner_boxAdd_self, coneInner_comm V v, o', coneInner_smul_right, box_comm V v] at c
  rw [nrm_box_sq, nrm_smul, coneInner_smul_right] at a
  refine le_of_mul_le_mul_left ?_ s0
  rw [← s1]
  nlinarith [sq_nonneg (s * nrm n), sq_nonneg (s : ℝ)]

end JetModuleSystems
