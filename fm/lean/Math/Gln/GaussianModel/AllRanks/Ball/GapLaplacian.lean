import Gln.GaussianModel.AllRanks.Ball.Group
import Gln.GaussianModel.AllRanks.Ball.Cubic
import Gln.GaussianModel.AllRanks.Ball.Gap.Defs

noncomputable section
namespace Grand.Ball.Jump
open Filter Topology Set
open scoped Pointwise

variable {X : Type*} [Space X] (J : Jump X) {h F F' : C(X, ℝ)}

abbrev M := Mid J.lo J.hi
def res : C(X, ℝ) →ₗ[ℝ] C(J.Q, ℝ) := ⟨⟨(·.comp ⟨Grp.val, Grp.continuous_val⟩), fun _ _ => rfl⟩, fun _ _ => rfl⟩
@[simp] theorem res_apply (h y) : J.res h y = h y.1 := rfl

theorem mid_cases (x : X) : (∃ y : J.Q, y.1 = J.lo + x) ∨ ∀ h ∈ J.M, h x = 0 :=
  (ne_or_eq ..).imp (J.exists_val (J.lo.2.add_left x)) fun k h m => by rw [← (m x).1, ← k, (m _).2]

theorem mid_induction (m : h ∈ J.M) {p : ℝ → Prop} (z : p 0) (k : ∀ y : J.Q, p (h y.1)) (x) : p (h x) :=
  (J.mid_cases x).elim (fun ⟨y, e⟩ => by rw [← (m x).1, ← e]; exact k y) fun e => (e h m).symm ▸ z

theorem exists_mid {g : C(J.Q, ℝ)} (t : Tendsto g (cocompact _) (𝓝 0)) : ∃ h ∈ J.M, J.res h = g := by
  obtain ⟨F, a, b⟩ : ∃ F : X → ℝ, (∀ y : J.Q, F y.1 = g y) ∧ ∀ x, (¬∃ y : J.Q, y.1 = x) → F x = 0 :=
    ⟨_, Grp.isEmbedding_val.injective.extend_apply g 0, Function.extend_apply' _ _⟩
  have c : ContinuousOn F {x | J.lo.1 + x = x} := fun x _ => by
    obtain ⟨y, rfl⟩ | n := em (∃ y : J.Q, y.1 = x)
    · rw [ContinuousWithinAt, ← nhdsWithin_inter_of_mem (s := {x | J.hi.1 + x ≠ x}) (mem_nhdsWithin_of_mem_nhds
        ((isOpen_ne_fun (continuous_const_add _) continuous_id).mem_nhds (J.hi_add_ne y))), ← range_val, ← Grp.isEmbedding_val.map_nhds_eq, tendsto_map'_iff, a]
      exact (g.2.tendsto y).congr fun _ => (a _).symm
    · refine ContinuousAt.continuousWithinAt fun U m => ?_
      rw [b x n] at m
      obtain ⟨Z, c, s⟩ := mem_cocompact.1 (t m)
      refine mem_map.2 (mem_of_superset ((c.image Grp.continuous_val).isClosed.compl_mem_nhds fun ⟨y, _, e⟩ => n ⟨y, e⟩) fun x k => ?_)
      obtain ⟨y, rfl⟩ | n := em (∃ y : J.Q, y.1 = x)
      · rw [mem_preimage, a]; exact s fun i => k ⟨y, i, rfl⟩
      · rw [mem_preimage, b x n]; exact mem_of_mem_nhds m
  exact ⟨⟨fun x => F (J.lo + x), c.comp_continuous (continuous_const_add _) J.lo.2.add_left⟩, fun x => ⟨congrArg F (J.lo.2.add_left x),
    b _ fun ⟨y, e⟩ => J.hi_add_ne y ((add_left_comm ..).trans e.symm)⟩, by ext; simp [a]⟩

def lift : C(J.Q, ℝ) →ₗ[ℝ] C(X, ℝ) := J.M.subtype ∘ₗ (exists_section J.res J.M).choose
theorem lift_mem (g) : J.lift g ∈ J.M := Subtype.prop _

theorem lift_res (m : h ∈ J.M) : J.lift (J.res h) = h := sub_eq_zero.1 <| ContinuousMap.ext <| J.mid_induction (sub_mem (J.lift_mem _) m) (p := (· = 0)) rfl
  fun y => sub_eq_zero.2 (DFunLike.congr_fun ((exists_section J.res J.M).choose_spec h m) y)

theorem res_lift {g : C(J.Q, ℝ)} (t : Tendsto g (cocompact _) (𝓝 0)) : J.res (J.lift g) = g := by obtain ⟨h, m, rfl⟩ := J.exists_mid t; rw [J.lift_res m]

theorem Δ_congr (d : h ∈ D X) (m : h ∈ J.M) (e : ∀ y : J.Q, h y.1 ≠ 0 → F y.1 = F' y.1) : Δ h F = Δ h F' := by
  rw [← sub_eq_zero, ← map_sub, ← J.lo.2.Δ_eq d (Mid.inv m)]
  refine Δ_local d 0 fun x => (J.mid_cases x).elim (fun ⟨y, k⟩ => or_iff_not_imp_left.2 fun n => ?_) fun k => .inl (k h m)
  rw [T_apply, ← k]; exact sub_eq_zero.2 (e y (by rwa [k, (m x).1]))

theorem exists_extend {Z : Set J.Q} (c : IsCompact Z) : ∃ E : C(J.Q, ℝ) →ₗ[ℝ] C(X, ℝ), ∀ f, ∀ y ∈ Z, E f y.1 = f y := by
  obtain ⟨χ, o, -, k, -⟩ := exists_continuous_one_zero_of_isCompact c isClosed_empty (disjoint_empty _)
  exact ⟨J.lift ∘ₗ .mulLeft ℝ χ, fun f y m => (DFunLike.congr_fun (J.res_lift (g := χ * f) k.mul_right.is_zero_at_infty) y).trans (by simp [o m])⟩

def LaplacianDomain : Submodule ℝ C(J.Q, ℝ) where
  carrier := {g | HasCompactSupport g ∧ J.lift g ∈ D X}
  zero_mem' := ⟨.zero, by simp⟩
  add_mem' a b := ⟨a.1.add b.1, by rw [map_add]; exact add_mem a.2 b.2⟩
  smul_mem' c _ a := ⟨a.1.smul_left (f := fun _ => c), by rw [map_smul]; exact Submodule.smul_mem _ c a.2⟩

theorem res_mem (d : h ∈ D X) (m : h ∈ J.M) (c : HasCompactSupport (J.res h)) : J.res h ∈ J.LaplacianDomain := ⟨c, (J.lift_res m).symm ▸ d⟩

theorem exists_res {g} (k : g ∈ J.LaplacianDomain) : ∃ h ∈ D X, h ∈ J.M ∧ J.res h = g := ⟨_, k.2, J.lift_mem g, J.res_lift k.1.is_zero_at_infty⟩

theorem exists_ΔQ : ∃ B : C(J.Q, ℝ) →ₗ[ℝ] C(J.Q, ℝ) →ₗ[ℝ] ℝ, ∀ g ∈ J.LaplacianDomain, ∀ (f : C(J.Q, ℝ)) (F : C(X, ℝ)), (∀ y, g y ≠ 0 → F y.1 = f y) → B g f = Δ (J.lift g) F := by
  choose E e using fun g : J.LaplacianDomain => J.exists_extend g.2.1
  let B (g : J.LaplacianDomain) := (Δ (J.lift g)).toLinearMap ∘ₗ E g
  have key (g : J.LaplacianDomain) (f : C(J.Q, ℝ)) (F : C(X, ℝ)) (k : ∀ y, g.1 y ≠ 0 → F y.1 = f y) : B g f = Δ (J.lift g) F := J.Δ_congr g.2.2 (J.lift_mem _) fun y n => by
    rw [← res_apply, J.res_lift g.2.1.is_zero_at_infty] at n
    rw [k y n]; exact e g f y (subset_tsupport _ n)
  clear_value B
  obtain ⟨B', k⟩ := LinearMap.exists_extend (K := ℝ) (p := J.LaplacianDomain) (V' := C(J.Q, ℝ) →ₗ[ℝ] ℝ) ⟨⟨B, fun a b => LinearMap.ext fun f => by
    obtain ⟨E, e⟩ := J.exists_extend ((a.2.1.isCompact.union b.2.1).union (a + b).2.1)
    rw [LinearMap.add_apply, key a f (E f) fun y n => e f y (.inl (.inl (subset_tsupport _ n))), key b f (E f) fun y n => e f y (.inl (.inr (subset_tsupport _ n))),
      key (a + b) f (E f) fun y n => e f y (.inr (subset_tsupport _ n))]
    simp⟩, fun c a => LinearMap.ext fun f => by
    simp [key a f (E a f) fun y n => e a f y (subset_tsupport _ n), key (c • a) f (E a f) fun y n => e a f y (subset_tsupport _ (right_ne_zero_of_mul n))]⟩
  exact ⟨B', fun g m f F l => (LinearMap.congr_fun₂ k ⟨g, m⟩ f).trans (key ⟨g, m⟩ f F l)⟩

def ΔQ : C(J.Q, ℝ) →ₗ[ℝ] C(J.Q, ℝ) →ₗ[ℝ] ℝ := J.exists_ΔQ.choose

theorem ΔQ_res (k : J.res h ∈ J.LaplacianDomain) (m : h ∈ J.M) (F) : J.ΔQ (J.res h) (J.res F) = Δ h F :=
  (J.exists_ΔQ.choose_spec _ k (J.res F) F fun _ _ => rfl).trans (by rw [J.lift_res m])

theorem within {g N C} (k : g ∈ J.LaplacianDomain) (s : tsupport g ⊆ N) (l : ‖Δ (J.lift g)‖ ≤ C) : Gap.Within (J.ΔQ g) N C := fun f b => by
  obtain ⟨E, e⟩ := J.exists_extend k.1
  rw [show J.ΔQ g f = _ from J.exists_ΔQ.choose_spec g k f ((E f ⊔ -1) ⊓ 1) fun y n => by simp [e f y (subset_tsupport _ n), abs_le.1 (b y (s (subset_tsupport _ n)))]]
  exact (abs_apply_le _ (t := 1) (norm_le fun x => by simp [abs_le])).trans (by rwa [mul_one])

theorem split {b K W} (p : Pole (cell b K) W) (c : IsCompact K) : ∃ i N C, IsCompact N ∧ ∀ k ≥ i, let g := J.res (T J.lo.1 (W k - W i))
    T J.lo.1 (W k - W i) ∈ J.M ∧ g ∈ J.LaplacianDomain ∧ 0 ≤ g ∧ tsupport g ⊆ N ∧ Gap.Within (J.ΔQ g) N C := by
  obtain ⟨U, cU, m, s⟩ := exists_compact_between (isCompact_cell b c) (isOpen_ne_fun (continuous_const_add J.hi.1) (continuous_const_add J.lo.1)) <| by
    rintro _ ⟨u, -, rfl⟩ e
    simp only [← pt_tor, ← pt_add] at e
    exact J.cov.ne' (Subtype.ext (by simpa [add_assoc] using congr($e + -pt (Space.L.tor u + b))))
  obtain ⟨i, e⟩ := p.stable (subset_interior_iff_mem_nhdsSet.1 m)
  obtain ⟨C, d⟩ := p.deg
  have cN := Grp.isEmbedding_val.isInducing.isCompact_preimage' (cU.image (continuous_const_add J.lo.1))
    (image_subset_iff.2 fun x k => J.exists_val (J.lo.2.add_left x) (by rw [← add_assoc, hi_add_lo]; exact s k))
  refine ⟨i, _, C + C, cN, fun k l => ?_⟩
  have mid : T J.lo.1 (W k - W i) ∈ J.M := fun x => ⟨by rw [T_apply, J.lo.2.add_left]; rfl, sub_eq_zero.2 (e k l _ fun m => s m (by simp [← add_assoc, J.hi.2.eq]))⟩
  have sub : tsupport (J.res (T J.lo.1 (W k - W i))) ⊆ Grp.val ⁻¹' ((J.lo.1 + ·) '' U) :=
    closure_minimal (fun y n => ⟨y.1, by_contra fun m => n (by simp [e k l _ m]), y.ball_add⟩) cN.isClosed
  have dk := sub_mem (d k).1 (d i).1
  have mem := J.res_mem (T_mem _ dk) mid (cN.of_isClosed_subset isClosed_closure sub)
  refine ⟨mid, mem, fun y => sub_nonneg.2 (p.mono l _), sub, J.within mem sub ?_⟩
  rw [J.lift_res mid, ← conv_dirac, Δ_conv _ dk, map_sub]
  exact (norm_mul_le' ..).trans ((mul_le_of_le_one_right (norm_nonneg _) (norm_dirac_le (-J.lo.1))).trans (norm_sub_le_of_le (d k).2 (d i).2))

theorem conv_mid (σ : Meas X) (m : h ∈ J.M) : conv σ h ∈ J.M := fun x => by
  simp only [conv_apply]
  exact ⟨congrArg σ (by ext; simp [add_assoc, m _]), (congrArg σ (by ext; simp [add_assoc, m _])).trans σ.map_zero⟩

theorem T_mid (x) (m : h ∈ J.M) : T x h ∈ J.M := by simpa using J.conv_mid (dirac x) m
theorem dil_mid (k) (m : h ∈ J.M) : dil k h ∈ J.M := fun x => by simp [show k • J.hi.1 = J.hi from congr($(J.act_hi k).1), m _]
theorem shift_res (x : J.Q) (h) : Gap.shift x (J.res h) = J.res (T x.1 h) := rfl
theorem scale_res {k : ℚ} (n : k ≠ 0) (h) : Gap.scale k (J.res h) = J.res (dil (.mk0 k n) h) := ContinuousMap.ext fun y => congrArg h (J.val_smul (.mk0 k n) y)

theorem shift_mem {g} (x : J.Q) (k : g ∈ J.LaplacianDomain) : Gap.shift x g ∈ J.LaplacianDomain := by
  refine ⟨k.1.comp_homeomorph (.addLeft x), ?_⟩
  obtain ⟨h, d, m, rfl⟩ := J.exists_res k
  rw [shift_res, J.lift_res (J.T_mid _ m)]; exact T_mem _ d

theorem scale_mem {g} {c : ℚ} (n : c ≠ 0) (k : g ∈ J.LaplacianDomain) : Gap.scale c g ∈ J.LaplacianDomain := by
  obtain ⟨h, d, m, rfl⟩ := J.exists_res k
  exact ⟨k.1.comp_homeomorph (.smulOfNeZero c n), by rw [J.scale_res n, J.lift_res (J.dil_mid _ m)]; exact dil_mem _ d⟩

theorem mul_mem {g h} (a : g ∈ J.LaplacianDomain) (b : h ∈ J.LaplacianDomain) : g * h ∈ J.LaplacianDomain := by
  refine ⟨a.1.mul_right, ?_⟩
  obtain ⟨g, d, m, rfl⟩ := J.exists_res a
  obtain ⟨h, d', m', rfl⟩ := J.exists_res b
  rw [show J.res g * J.res h = J.res (g * h) by ext; simp, J.lift_res fun x => by simp [m x, m' x]]; exact mul_mem_D d d'

theorem bump {Z U : Set J.Q} (c : IsCompact Z) (m : U ∈ 𝓝ˢ Z) : ∃ g ∈ J.LaplacianDomain, 0 ≤ g ∧ g ≤ 1 ∧ (∀ x ∈ Z, g x = 1) ∧ ∀ x ∉ U, g x = 0 := by
  obtain ⟨N, cN, a, b⟩ := exists_compact_between c isOpen_interior (subset_interior_iff_mem_nhdsSet.2 m)
  obtain ⟨O, o, e⟩ := Grp.isEmbedding_val.isOpen_iff.1 (isOpen_interior (s := N))
  obtain ⟨g, d, i, z, one⟩ := exists_bump (Z := Oᶜ ∪ range (J.hi.1 + ·)) (o.isClosed_compl.union (isClosed_range_add J.hi.1)) (c.image Grp.continuous_val).isClosed
    (disjoint_right.2 <| by rintro _ ⟨y, m, rfl⟩ (k | ⟨_, k⟩); exacts [k (e.ge (a m)), J.hi_add_ne y k])
  have out (y) (n : y ∉ N) : J.res (T J.lo.1 g) y = 0 := by simpa using z.self_of_nhdsSet y.1 (.inl fun m => n (interior_subset (e.le m)))
  exact ⟨_, J.res_mem (T_mem _ d) (fun x => ⟨congrArg g (J.lo.2.add_left x), z.self_of_nhdsSet _ (.inr ⟨_, add_left_comm _ _ x⟩)⟩) (.intro cN out),
    fun _ => (i _).1, fun _ => (i _).2, fun y m => by simpa using one _ ⟨y, m, rfl⟩, fun y n => out y fun m => n (interior_subset (b m))⟩

theorem exists_continuous (σ : C(X, ℝ) →ₗ[ℝ] ℝ) (C) (l : ∀ f, |σ f| ≤ C * ‖f‖) : ∃ τ : Meas X, ∀ f, τ f = σ f :=
  ⟨⟨σ, AddMonoidHomClass.continuous_of_bound σ C l⟩, fun _ => rfl⟩

theorem conv_mem {g σ Z C} (k : g ∈ J.LaplacianDomain) (c : IsCompact Z) (w : Gap.Within σ Z C) : ∃ h ∈ J.LaplacianDomain, ∀ x, h x = σ (Gap.shift x g) := by
  obtain ⟨h, d, m, rfl⟩ := J.exists_res k
  have key {f : C(J.Q, ℝ)} {t} (p : 0 < t) (l : ∀ y ∈ Z, |f y| ≤ t) : |σ f| ≤ C * t := by
    simpa [abs_of_pos p, inv_mul_le_iff₀' p] using w (t⁻¹ • f) (by simpa [abs_of_pos p, inv_mul_le_iff₀ p])
  obtain ⟨τ, e⟩ := exists_continuous (σ ∘ₗ J.res) C fun f => (eq_or_ne f 0).elim (by simp [·]) fun n => key (norm_pos_iff.2 n) fun _ _ => abs_le_norm f _
  have v (x) : J.res (conv τ h) x = σ (Gap.shift x (J.res h)) := by rw [res_apply, conv_apply, e]; rfl
  refine ⟨_, J.res_mem (Ball.conv_mem τ d) (J.conv_mid τ m) (.intro (k.1.isCompact.add c.neg) fun x n => eq_of_forall_dist_le fun ε e => ?_), v⟩
  obtain ⟨δ, p, lt⟩ := exists_pos_mul_lt e C
  rw [Real.dist_0_eq_abs, v]
  refine (key p fun y i => ?_).trans lt.le
  have : J.res h (x + y) = 0 := image_eq_zero_of_notMem_tsupport fun j => n ⟨_, j, -y, by simpa, add_neg_cancel_right ..⟩
  exact (abs_eq_zero.2 this).trans_le p.le

theorem pole {K} {Z : Set J.Q} (m : K ∈ 𝓝 (0 : V X)) (c : IsCompact Z) : ∃ (w : C(J.Q, ℝ)) (W : ℕ → C(J.Q, ℝ)) (N : Set J.Q) (C : ℝ), IsCompact N ∧ Monotone W ∧
    (∀ i, W i ∈ J.LaplacianDomain ∧ 0 ≤ W i ∧ tsupport (W i) ⊆ N ∧ Gap.Within (J.ΔQ (W i)) N C) ∧
    ∀ g ∈ J.LaplacianDomain, tsupport g ⊆ Z → (∀ x, |g x| ≤ 1) → (∀ u ∈ K, 1 / 2 ≤ g (J.j u)) → ∃ i, 1 / 4 ≤ J.ΔQ g (w + W i) := by
  obtain ⟨K, m, s, cK⟩ := local_compact_nhds m
  have o : IsOpen {x | J.lo.1 + x ∉ Grp.val '' Z} := ((c.image Grp.continuous_val).isClosed.preimage (continuous_const_add J.lo.1)).isOpen_compl
  obtain ⟨b, out⟩ := exists_cell cK (o.mem_nhds fun ⟨y, _, e⟩ => J.hi_add_ne y ((add_far _).trans (e.trans (add_far _)).symm))
  obtain ⟨W, W', p, p', l⟩ := exists_poles b m (ε := 1 / 4) (by norm_num)
  obtain ⟨i', e⟩ := p'.stable (o.mem_nhdsSet.2 (image_subset_iff.2 out))
  obtain ⟨i, N, C, cN, spec⟩ := J.split p cK
  refine ⟨J.res (W i - W' i'), fun k => J.res (T J.lo.1 (W (max k i) - W i)), N, C, cN, fun a b l => ContinuousMap.le_def.2 fun y => ?_,
    fun k => (spec (max k i) (le_max_right ..)).2, fun g k sub bd big => ?_⟩
  · simpa using ContinuousMap.le_def.1 (p.mono (max_le_max_right i l)) y.1
  obtain ⟨h, d, m, rfl⟩ := J.exists_res k
  have zero (u) (i : u ∈ K) : h (tor u + pt b) = 0 := by
    obtain ⟨y, e⟩ | z := J.mid_cases (tor u + pt b)
    exacts [by_contra fun n => out u i ⟨y, sub (subset_tsupport (J.res h) (show h y.1 ≠ 0 by rwa [e, (m _).1])), e⟩, z h m]
  obtain ⟨j, l, a, a'⟩ := ((l h d (1 / 2) 0 (fun u i => (big u (s i)).trans_eq (m (tor u)).1) fun u i => (zero u i).le).and
    ((eventually_ge_atTop i).and (eventually_ge_atTop i'))).exists
  refine ⟨j, ?_⟩
  beta_reduce
  rw [← J.res.map_add, J.ΔQ_res k m, J.Δ_congr d m (F := W i - W' i' + T J.lo.1 (W (max j i) - W i)) (F' := W j - W' j) fun y n => by
    simp [a, e j a' y.1 fun z => z ⟨y, sub (subset_tsupport (J.res h) n), y.ball_add.symm⟩]]
  linarith [norm_le (J.mid_induction m (p := (|·| ≤ 1)) (by simp) bd)]

def motion : Gap.Motion (Space.n X) J.Q where
  j := J.j
  continuous_j := J.continuous_j
  D := J.LaplacianDomain
  Δ := J.ΔQ
  compact k := k.1
  within k := ⟨_, J.within k le_rfl le_rfl⟩
  bump := J.bump
  mul_mem := J.mul_mem
  conv_mem := J.conv_mem
  symm a b := by
    obtain ⟨g, d, m, rfl⟩ := J.exists_res a
    obtain ⟨h, d', m', rfl⟩ := J.exists_res b
    rw [J.ΔQ_res a m, J.ΔQ_res b m', Δ_symm d d']
  pos k n := by
    obtain ⟨h, d, m, rfl⟩ := J.exists_res k
    rw [J.ΔQ_res k m]
    exact lt_of_not_ge fun l => n (ContinuousMap.ext fun y => (eq_far d l y.1).trans (by simpa using (m far).2))
  cubic k := by
    obtain ⟨h, d, m, rfl⟩ := J.exists_res k
    have m' : h ^ 2 ∈ J.M := fun x => by simp [m x]
    have e (i : ℕ) : J.res h ^ i = J.res (h ^ i) := by ext; simp
    rw [e, e, J.ΔQ_res k m, J.ΔQ_res (by rw [← e, sq]; exact J.mul_mem k k) m', cubic d]
  shift_mem := J.shift_mem
  Δ_shift x f k := by
    obtain ⟨E, e⟩ := J.exists_extend k.1
    obtain ⟨h, d, m, rfl⟩ := J.exists_res k
    rw [ΔQ, J.exists_ΔQ.choose_spec _ k f (E f) fun y n => e f y (subset_tsupport _ n),
      J.exists_ΔQ.choose_spec _ (J.shift_mem x k) (Gap.shift x f) (T x.1 (E f)) fun y n => e f (x + y) (subset_tsupport _ n),
      shift_res, J.lift_res m, J.lift_res (J.T_mid _ m), Δ_T _ d, T_T, add_comm, x.2, J.lo.2.Δ_eq d (Mid.inv m)]
  scale_mem := J.scale_mem
  Δ_scale {g c} f n k := by
    obtain ⟨E, e⟩ := J.exists_extend k.1
    obtain ⟨h, d, m, rfl⟩ := J.exists_res k
    rw [ΔQ, J.exists_ΔQ.choose_spec _ k f (E f) fun y n => e f y (subset_tsupport _ n),
      J.exists_ΔQ.choose_spec _ (J.scale_mem n k) (Gap.scale c f) (dil (.mk0 c n) (E f)) fun y z =>
        (DFunLike.congr_fun (J.scale_res n _) y).symm.trans (e f (c • y) (subset_tsupport _ z)), J.scale_res n, J.lift_res m, J.lift_res (J.dil_mid _ m)]
    simp [Δ_dil _ d, dil_dil]
  pole := J.pole

end Grand.Ball.Jump
