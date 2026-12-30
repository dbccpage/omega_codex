import Gln.AnabelianGeometry.TeichmullerForms.LGroup.Line.Points

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
open Function Polynomial SurfaceGroup Filter Topology
open scoped unitInterval

def IsSlit (Z : Set ℂ) : Prop :=
  ∀ R : ℝ, ∃ v : ℂ, (∀ z ∉ Z, ∀ t : I, z + (t : ℝ) * v ∉ Z) ∧ ∀ z, ‖z‖ ≤ R → z + v ∉ Z

theorem IsSlit.joinedIn {Z : Set ℂ} (h : IsSlit Z) {x y : ℂ} (hx : x ∉ Z) (hy : y ∉ Z) : JoinedIn Zᶜ x y := by
  obtain ⟨v, flow, ball⟩ := h (max ‖x‖ ‖y‖)
  have up {z} (hz : z ∉ Z) : JoinedIn Zᶜ z (z + v) :=
    ⟨⟨⟨fun t => z + (t : ℝ) * v, by fun_prop⟩, by simp, by simp⟩, flow z hz⟩
  obtain ⟨ℓ, hℓ⟩ : JoinedIn (Metric.closedBall 0 (max ‖x‖ ‖y‖)) x y :=
    .of_segment_subset ((convex_closedBall ..).segment_subset (by simp) (by simp))
  exact ((up hx).trans ⟨ℓ.map (continuous_add_const v),
    fun t => ball _ (mem_closedBall_zero_iff.1 (hℓ t))⟩).trans (up hy).symm

theorem IsSlit.exists_notMem {Z : Set ℂ} (h : IsSlit Z) : ∃ z, z ∉ Z := ⟨_, (h 0).choose_spec.2 0 (by simp)⟩

variable {r : ℕ} (κ : ℝ) (T : Fin r → ℂ)

def abscissa (z : ℂ) : ℝ := z.re - κ * z.im

def rays (e : ℝ) : Set ℂ := {z | ∃ i, abscissa κ z = abscissa κ (T i) ∧ e * z.im ≤ e * (T i).im}

def strip (n : ℕ) : Set ℂ := {z | ∀ i : Fin r, (i.1 < n → abscissa κ (T i) < abscissa κ z) ∧
  (n ≤ i.1 → abscissa κ z < abscissa κ (T i))}

def wideStrip (i : Fin r) : Set ℂ := {z | ∀ i', (i' < i → abscissa κ (T i') < abscissa κ z) ∧
  (i < i' → abscissa κ z < abscissa κ (T i'))}

variable {κ T} {e : ℝ} {z : ℂ} {n : ℕ} {i : Fin r}

@[fun_prop] theorem continuous_abscissa : Continuous (abscissa κ) := by unfold abscissa; fun_prop

theorem eq_of_abscissa {x y : ℂ} (h : abscissa κ x = abscissa κ y) (h' : x.im = y.im) : x = y :=
  Complex.ext (by simpa [abscissa, h'] using h) h'

theorem exists_strictMono_abscissa (hT : Injective T) :
    ∃ (κ : ℝ) (π : Equiv.Perm (Fin r)), StrictMono fun i => abscissa κ (T (π i)) := by
  obtain ⟨κ, hκ⟩ := (Set.finite_range fun p : Fin r × Fin r =>
    ((T p.1).re - (T p.2).re) / ((T p.1).im - (T p.2).im)).exists_notMem
  refine ⟨κ, _, (Tuple.monotone_sort (abscissa κ ∘ T)).strictMono_of_injective
    (.comp (fun i i' h => hT (eq_of_abscissa h (by_contra fun h' => hκ ⟨(i, i'), ?_⟩))) (Equiv.injective _))⟩
  simp only [comp_apply, abscissa] at h
  exact div_eq_of_eq_mul (sub_ne_zero.2 h') (by linarith)

theorem range_subset_rays : Set.range T ⊆ rays κ T e := Set.range_subset_iff.2 fun i => ⟨i, rfl, le_rfl⟩

theorem isClosed_rays : IsClosed (rays κ T e) := by
  rw [rays, Set.ofPred_exists]
  exact isClosed_iUnion_of_finite fun i =>
    .and (isClosed_eq (by fun_prop) (by fun_prop)) (isClosed_le (by fun_prop) (by fun_prop))

theorem isSlit_rays (he : e = 1 ∨ e = -1) : IsSlit (rays κ T e) := fun R => by
  obtain ⟨M, hM, h⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    (eventually_all.2 fun i => eventually_gt_atTop (e * (T i).im + R))).exists
  refine ⟨⟨κ * e * M, e * M⟩, fun z hz t ⟨i, h₁, h₂⟩ => hz ⟨i, ?_, ?_⟩, fun z hz ⟨i, _, h₂⟩ => ?_⟩
  · rw [← h₁]; simp [abscissa]; ring
  · have := mul_nonneg t.2.1 hM
    obtain rfl | rfl := he <;> simp at h₂ <;> linarith
  · have := abs_le.1 (z.abs_im_le_norm.trans hz)
    have := h i
    obtain rfl | rfl := he <;> simp at h₂ <;> linarith

theorem rays_inter_subset (hT : StrictMono fun i => abscissa κ (T i)) :
    rays κ T (-1) ∩ rays κ T 1 ⊆ Set.range T := by
  rintro z ⟨⟨i, h, _⟩, i', h', _⟩
  obtain rfl : i = i' := hT.injective (h.symm.trans h')
  exact ⟨i, eq_of_abscissa h.symm (by linarith)⟩

theorem notMem_rays_of_mem_strip (h : z ∈ strip κ T n) : z ∉ rays κ T e :=
  fun ⟨i, hi, _⟩ => by have := h i; grind

theorem convex_strip : Convex ℝ (strip κ T n) := by
  have : IsLinearMap ℝ (abscissa κ) := by constructor <;> intros <;> simp [abscissa] <;> ring
  exact fun x hx y hy s t hs ht h i =>
    ⟨fun hi => convex_halfSpace_gt this _ ((hx i).1 hi) ((hy i).1 hi) hs ht h,
      fun hi => convex_halfSpace_lt this _ ((hx i).2 hi) ((hy i).2 hi) hs ht h⟩

theorem exists_mem_strip (hT : StrictMono fun i => abscissa κ (T i)) (h : z ∉ rays κ T (-1))
    (h' : z ∉ rays κ T 1) : ∃ n ≤ r, z ∈ strip κ T n := by
  classical
  have ex : ∃ n, ∀ i : Fin r, n ≤ i.1 → abscissa κ z < abscissa κ (T i) := ⟨r, by omega⟩
  refine ⟨Nat.find ex, Nat.find_le (by omega), fun i => ⟨fun hi => ?_, Nat.find_spec ex i⟩⟩
  refine lt_of_le_of_ne (not_lt.1 fun hz => Nat.find_min ex hi fun i' hi' => hz.trans_le (hT.monotone hi'))
    fun hz => ?_
  exact (le_total z.im (T i).im).elim (fun _ => h' ⟨i, hz.symm, by linarith⟩) fun _ => h ⟨i, hz.symm, by linarith⟩

theorem wideStrip_mem_nhds (hT : StrictMono fun i => abscissa κ (T i)) : wideStrip κ T i ∈ 𝓝 (T i) :=
  eventually_all.2 fun _ => .and
    (eventually_all.2 fun h => (continuous_abscissa.tendsto _).eventually_const_lt (hT h))
    (eventually_all.2 fun h => (continuous_abscissa.tendsto _).eventually_lt_const (hT h))

theorem notMem_rays_of_mem_wideStrip (he : e ≠ 0) (h : z ∈ wideStrip κ T i) (hz : z ≠ T i)
    (him : e * (T i).im ≤ e * z.im) : z ∉ rays κ T e := by
  rintro ⟨i', h₁, h₂⟩
  obtain rfl : i' = i := by have := h i'; grind
  exact hz (eq_of_abscissa h₁ (mul_left_cancel₀ he (h₂.antisymm him)))

theorem mem_strip_left (h : z ∈ wideStrip κ T i) (hz : abscissa κ z < abscissa κ (T i)) : z ∈ strip κ T i :=
  fun i' => ⟨(h i').1, fun hi : i ≤ i' => hi.eq_or_lt.elim (· ▸ hz) (h i').2⟩

theorem mem_strip_right (h : z ∈ wideStrip κ T i) (hz : abscissa κ (T i) < abscissa κ z) :
    z ∈ strip κ T (i + 1) :=
  fun i' => ⟨fun hi => (show i' ≤ i from Nat.le_of_lt_succ hi).eq_or_lt.elim (· ▸ hz) (h i').1, (h i').2⟩

variable (κ T) in
theorem eventually_notMem_rays (he : e = 1 ∨ e = -1) :
    ∀ᶠ R : ℝ in atTop, ∀ z : ℂ, R ≤ ‖z‖ → 0 ≤ e * z.im → z ∉ rays κ T e := by
  filter_upwards [eventually_all.2 fun i =>
    eventually_gt_atTop (|abscissa κ (T i)| + |κ| * |(T i).im| + |(T i).im|)] with R hR z hz him ⟨i, h₁, h₂⟩
  have : |z.im| ≤ |(T i).im| := by obtain rfl | rfl := he <;> grind
  refine (hR i).not_ge (hz.trans (z.norm_le_abs_re_add_abs_im.trans ?_))
  grw [← this, ← h₁, ← abs_mul, ← abs_add_le (abscissa κ z), abscissa, sub_add_cancel]

variable (κ T) in
theorem eventually_mem_strip : ∀ᶠ R : ℝ in atTop, (R : ℂ) ∈ strip κ T r ∧ (-R : ℂ) ∈ strip κ T 0 := by
  filter_upwards [eventually_all.2 fun i => eventually_gt_atTop |abscissa κ (T i)|] with R hR
  exact ⟨fun i => ⟨fun _ => (abs_lt.1 (hR i)).2.trans_eq (by simp [abscissa]), by omega⟩,
    fun i => ⟨by omega, fun _ => (abs_lt.1 (hR i)).1.trans_eq' (by simp [abscissa])⟩⟩

end MainClauses.AnabelianReciprocity.Forms.HyperbolicCurveLGroup.Line
