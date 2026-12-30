import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.Defs
import Gln.GaussianModel.AllRanks.EntryTimes.AdelicBumps

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology
variable {n N : ℕ} {U K : Set (Fin n → 𝔸)} {θ φ : Test (Fin n) ℝ} {μ ν : Measure (Fin n → 𝔸)} {u : Fin n → 𝔸} {a b : ℝ} {r r' : ℚ}

structure IsPositiveDefiniteBump (U : Set (Fin n → 𝔸)) (θ : Test (Fin n) ℝ) : Prop where
  nonneg (x) : 0 ≤ θ x
  le_one (x) : θ x ≤ 1
  even (x) : θ (-x) = θ x
  zero : θ 0 = 1
  mem {x} : θ x ≠ 0 → x ∈ U
  definite (x) : 0 ≤ Test.mirror θ x
  compact : HasCompactSupport θ

theorem exists_isPositiveDefiniteBump (o : U ∈ 𝓝 0) : ∃ θ, IsPositiveDefiniteBump U θ := by
  obtain ⟨R, p, N, z, s⟩ := exists_box_subset o
  have := NeZero.mk z
  have h := Entry.isBump_round (E := Euc (Fin n)) p
  have l := h.lives N 0
  have m {x} (z : Entry.bump (Entry.round (Euc (Fin n)) R) N 0 x ≠ 0) : x ∈ box R N := ⟨by simpa using l.near z, by simpa using l.mem z⟩
  refine ⟨_, h.bump_nonneg (M := N) 0, fun x => le_of_abs_le (l.abs_le x), fun x => by rw [← Entry.bump_neg h.even, neg_zero],
    Entry.bump_self.trans h.zero, fun z => s (m z), fun x => ?_, .intro (isCompact_box R N) fun _ => not_imp_comm.1 m⟩
  rw [Entry.mirror_cell h.even]
  exact mul_nonneg (by positivity) (by split_ifs; exacts [h.definite _, le_rfl])

theorem mirror_translate_even (e : ∀ x, θ (-x) = θ x) (u ξ) : Test.mirror (Test.translate u θ) ξ = (psi (ξ ⬝ᵥ u) : ℂ).re * Test.mirror θ ξ := by
  have := mirror_translate_add θ u ξ
  rw [mirror_of_neg (ψ := Test.translate (-u) θ) (φ := Test.translate u θ) fun x => by
    rw [Test.translate_apply, Test.translate_apply, ← e]; congr 1; abel] at this
  linarith

theorem integral_le_real (i : Integrates μ) (k : IsCompact K) (l : ∀ x, φ x ≤ 1) (m : ∀ x, φ x ≠ 0 → x ∈ K) : ∫ x, φ x ∂μ ≤ μ.real K :=
  have := i.finite
  (ENNReal.ofReal_le_iff_le_toReal k.measure_ne_top).1 (integral_le_measure (fun x _ => l x) fun x h => (not_imp_comm.1 (m x) h).le)

theorem real_le_integral (i : Integrates μ) (p : ∀ x, 0 ≤ φ x) (m : ∀ x ∈ K, 1 ≤ φ x) : μ.real K ≤ ∫ x, φ x ∂μ :=
  ENNReal.toReal_le_of_le_ofReal (integral_nonneg p) ((i φ).measure_le_integral (.of_forall p) m)

namespace IsPositiveDefiniteBump

theorem translate_le (h : IsPositiveDefiniteBump U θ) (t : IsTransform μ ν) (u) : ∫ x, Test.translate u θ x ∂μ ≤ ∫ x, θ x ∂μ := by
  rw [← t.eq', ← t.eq']
  refine integral_mono (t.right _) (t.right _) fun x => ?_
  rw [mirror_translate_even h.even]
  exact mul_le_of_le_one_left (h.definite x) (le_of_abs_le (abs_re_psi _))

theorem exists_real_le (h : IsPositiveDefiniteBump U θ) (k : IsCompact K) :
    ∃ C > 0, ∀ {μ ν : Measure (Fin n → 𝔸)}, IsTransform μ ν → ∀ u, μ.real ((u + ·) ⁻¹' K) ≤ C * ∫ x, θ x ∂μ := by
  obtain ⟨F, s⟩ := k.elim_finite_subcover (fun v => {x | 2⁻¹ < θ (x - v)}) (fun v => isOpen_lt (by fun_prop) (by fun_prop))
    fun x _ => mem_iUnion.2 ⟨x, by norm_num [h.zero]⟩
  refine ⟨2 * (F.card + 1), by positivity, fun {μ ν} t u => ?_⟩
  have p : 0 ≤ ∫ x, θ x ∂μ := integral_nonneg h.nonneg
  have e (x) : ((2 : ℝ) • ∑ v ∈ F, Test.translate (v - u) θ) x = 2 * ∑ v ∈ F, Test.translate (v - u) θ x := by simp
  refine (real_le_integral (φ := (2 : ℝ) • ∑ v ∈ F, Test.translate (v - u) θ) t.left (fun x => ?_) fun x m => ?_).trans ?_
  · rw [e]; exact mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => h.nonneg _)
  · obtain ⟨v, a, l⟩ := mem_iUnion₂.1 (s m)
    have := Finset.single_le_sum (f := fun v => Test.translate (v - u) θ x) (fun _ _ => h.nonneg _) a
    rw [Test.translate_apply, show x - (v - u) = u + x - v by abel] at this
    rw [e]; linarith [l.out]
  · simp only [e]
    rw [integral_const_mul, integral_finsetSum _ fun _ _ => t.left _]
    grw [Finset.sum_le_card_nsmul _ _ _ fun _ _ => h.translate_le t _]
    rw [nsmul_eq_mul]; linarith

end IsPositiveDefiniteBump

variable (n) in
def standardBump : Test (Fin n) ℝ := (exists_isPositiveDefiniteBump (box_mem_nhds (ι := Fin n) one_pos one_ne_zero)).choose

theorem isPositiveDefiniteBump_box_one : IsPositiveDefiniteBump (box 1 1) (standardBump n) := (exists_isPositiveDefiniteBump (box_mem_nhds one_pos one_ne_zero)).choose_spec

def bumpMass (c : Chain n) (s : ℝ) : ℝ := c.upto s (standardBump n)

variable (c : Chain n)

theorem bumpMass_sub (l : a ≤ b) : bumpMass c b - bumpMass c a = ∫ x, standardBump n x ∂c.fwd.green a b := c.upto_sub l _

theorem integral_green_pos (l : a < b) (p : ∀ x, 0 ≤ φ x) (z : φ 0 ≠ 0) : 0 < ∫ x, φ x ∂c.fwd.green a b :=
  (integral_pos_iff_support_of_nonneg p (c.fwd.integrable φ a b)).2 (c.fwd.pos l (φ.continuous.isOpen_support.mem_nhds z)).bot_lt

theorem strictMono_reparam : StrictMono (bumpMass c) := fun _ _ l =>
  sub_pos.1 (bumpMass_sub c l.le ▸ integral_green_pos c l isPositiveDefiniteBump_box_one.nonneg (by simp [isPositiveDefiniteBump_box_one.zero]))

@[gcongr] theorem bumpMass_mono (l : a ≤ b) : bumpMass c a ≤ bumpMass c b := (strictMono_reparam c).monotone l

theorem continuous_bumpMass : Continuous (bumpMass c) := c.continuous_upto _

theorem surjective_reparam : Function.Surjective (bumpMass c) :=
  (continuous_bumpMass c).surjective (c.tendsto_upto_atTop_atTop <| (standardBump n).continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
    isPositiveDefiniteBump_box_one.compact isPositiveDefiniteBump_box_one.nonneg (by simp [isPositiveDefiniteBump_box_one.zero])) (c.tendsto_upto_atBot_atBot (by simp [isPositiveDefiniteBump_box_one.zero]))

theorem exists_real_le (k : IsCompact K) :
    ∃ C > 0, ∀ (c : Chain n) {a b} (u), a ≤ b → (c.fwd.green a b).real ((u + ·) ⁻¹' K) ≤ C * (bumpMass c b - bumpMass c a) :=
  (isPositiveDefiniteBump_box_one.exists_real_le k).imp fun _ h => ⟨h.1, fun c _ _ u l => bumpMass_sub c l ▸ h.2 (c.isTransform _ _) u⟩

theorem exists_real_le' (k : IsCompact K) : ∃ C > 0, ∀ (c : Chain n) {a b}, a ≤ b → (c.fwd.green a b).real K ≤ C * (bumpMass c b - bumpMass c a) :=
  (exists_real_le k).imp fun _ h => ⟨h.1, fun c _ _ l => by simpa using h.2 c 0 l⟩

theorem exists_measure_le (k : IsCompact K) :
    ∃ C > 0, ∀ (c : Chain n) {a b} (u), a ≤ b → c.fwd.green a b ((u + ·) ⁻¹' K) ≤ .ofReal (C * (bumpMass c b - bumpMass c a)) :=
  (exists_real_le k).imp fun _ h => ⟨h.1, fun c _ _ u l =>
    (ofReal_measureReal ((Homeomorph.addLeft u).isCompact_preimage.2 k).measure_ne_top).ge.trans (ENNReal.ofReal_le_ofReal (h.2 c u l))⟩

theorem exists_le_measure (o : U ∈ 𝓝 0) : ∃ C > 0, ∀ (c : Chain n) {a b}, a ≤ b → .ofReal (C * (bumpMass c b - bumpMass c a)) ≤ c.fwd.green a b U := by
  obtain ⟨θ, h⟩ := exists_isPositiveDefiniteBump o
  obtain ⟨C, p, k⟩ := h.exists_real_le (isCompact_box 1 1)
  refine ⟨C⁻¹, by positivity, fun c a b l => le_trans (ENNReal.ofReal_le_ofReal ?_) <|
    integral_le_measure (f := θ) (fun x _ => h.le_one x) fun x m => (not_imp_comm.1 h.mem m).le⟩
  rw [inv_mul_le_iff₀ p, bumpMass_sub c l]
  exact (integral_le_real (c.fwd.integrates a b) (isCompact_box 1 1) isPositiveDefiniteBump_box_one.le_one fun _ => isPositiveDefiniteBump_box_one.mem).trans
    (by simpa using k (c.isTransform a b) 0)

theorem exists_le_integral (p : ∀ x, 0 ≤ φ x) (z : 0 < φ 0) :
    ∃ C > 0, ∀ (c : Chain n) {a b}, a ≤ b → C * (bumpMass c b - bumpMass c a) ≤ ∫ x, φ x ∂c.fwd.green a b := by
  obtain ⟨e, e0, lt⟩ := exists_between z
  obtain ⟨C, C0, h⟩ := exists_le_measure (U := {x | e ≤ φ x}) (φ.continuous.continuousAt.eventually (le_mem_nhds lt))
  refine ⟨e * C, by positivity, fun c a b l => ?_⟩
  have q (x) : 0 ≤ φ x / e := div_nonneg (p x) e0.le
  have := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg q)).1 <| (h c l).trans <|
    ((c.fwd.integrable φ a b).div_const e).measure_le_integral (.of_forall q) fun _ m => (one_le_div e0).2 m
  rwa [integral_div, le_div_iff₀' e0, ← mul_assoc] at this

variable (n) in
theorem exists_abs_le_seminorm (z : N ≠ 0) : ∃ k, ∃ C > 0, ∀ (c : Chain n) {a b} (φ : Test (Fin n) ℝ), a ≤ b → φ.level ∣ N →
    |∫ x, φ x ∂c.fwd.green a b| ≤ φ.seminorm k * C * (bumpMass c b - bumpMass c a) := by
  obtain ⟨A, A0, h⟩ := exists_lintegral_le (Fin n)
  obtain ⟨C, C0, k⟩ := exists_measure_le (isCompact_box (ι := Fin n) 1 (N : ℚ)⁻¹)
  refine ⟨Fintype.card (Fin n) + 1, (A + 1) * C, by positivity, fun c a b φ l d => ?_⟩
  have := sub_nonneg.2 (bumpMass_mono c l)
  have := φ.seminorm_nonneg (Fintype.card (Fin n) + 1)
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.enorm_eq_ofReal_abs]
  refine ((enorm_integral_le_lintegral_enorm _).trans (h _ N _ z (k c · l) φ d)).trans (ENNReal.ofReal_le_ofReal ?_)
  simp only [mul_assoc]; gcongr; simp

theorem exists_lipschitz (φ : Test (Fin n) ℝ) : ∃ C > 0, ∀ (c : Chain n) a b, |c.upto b φ - c.upto a φ| ≤ C * |bumpMass c b - bumpMass c a| := by
  obtain ⟨k, C, p, h⟩ := exists_abs_le_seminorm n φ.level_ne_zero
  have := φ.seminorm_nonneg k
  refine ⟨(φ.seminorm k + 1) * C, by positivity, fun c a b => ?_⟩
  wlog l : a ≤ b generalizing a b with s
  · rw [abs_sub_comm, abs_sub_comm (bumpMass c b)]; exact s b a (le_of_not_ge l)
  grw [c.upto_sub l, h c φ l dvd_rfl, ← le_abs_self]
  have := sub_nonneg.2 (bumpMass_mono c l)
  gcongr; simp

theorem reparam_mirror_neg (s) : bumpMass c.mirror (-s) = c.G (Test.mirror (standardBump n)) - c.upto s (Test.mirror (standardBump n)) := by
  rw [← c.mirror_G, ← c.mirror.upto_add_mirror (-s), neg_neg]; exact (add_sub_cancel_right ..).symm

variable (n) in
theorem exists_mirror_le : ∃ C > 0, ∀ (c : Chain n) a b, |bumpMass c.mirror (-a) - bumpMass c.mirror (-b)| ≤ C * |bumpMass c b - bumpMass c a| := by
  simpa only [reparam_mirror_neg, sub_sub_sub_cancel_left] using exists_lipschitz (Test.mirror (standardBump n))

@[simp] theorem scale_one (s) : c.fwd.scale 1 s = s := (c.fwd.scale 1).injective (by rw [← c.fwd.scale_mul one_ne_zero one_ne_zero, mul_one])

theorem scale_inv (z : r ≠ 0) (s) : c.fwd.scale r (c.fwd.scale r⁻¹ s) = s := by rw [← c.fwd.scale_mul z (inv_ne_zero z), mul_inv_cancel₀ z, scale_one]

theorem scale_comm (z : r ≠ 0) (z' : r' ≠ 0) (s) : c.fwd.scale r (c.fwd.scale r' s) = c.fwd.scale r' (c.fwd.scale r s) := by
  rw [← c.fwd.scale_mul z z', mul_comm, c.fwd.scale_mul z' z]

theorem scale_neg_one (s) : c.fwd.scale (-1) s = s := by
  have e := scale_inv c (r := -1) (by simp) s
  rw [inv_neg_one] at e
  have a := (c.fwd.scale (-1)).le_iff_le (x := s) (y := c.fwd.scale (-1) s)
  grind

theorem scale_mirror (z : r ≠ 0) (s) : c.mirror.fwd.scale r (-s) = -c.fwd.scale r⁻¹ s := by
  apply (strictMono_reparam c.mirror).injective
  have h := c.mirror.upto_add_mirror (-s) (shrink r (standardBump n))
  rw [neg_neg, mirror_mirror, mirror_shrink z, upto_shrink _ z, upto_shrink _ (inv_ne_zero z), G_shrink _ z, anomaly_inv, mirror_mirror,
    Test.mirror_apply_zero, mirror_G] at h
  rw [reparam_mirror_neg, bumpMass]; linarith

variable (n) in
theorem exists_scale_le (z : r ≠ 0) :
    ∃ C > 0, ∀ (c : Chain n) a b, |bumpMass c (c.fwd.scale r b) - bumpMass c (c.fwd.scale r a)| ≤ C * |bumpMass c b - bumpMass c a| := by
  simpa only [upto_shrink _ z, add_sub_add_right_eq_sub] using! exists_lipschitz (shrink r (standardBump n))

def period (r : ℚ) (s : ℝ) : ℝ := |bumpMass c (c.fwd.scale r s) - bumpMass c s|

theorem period_nonneg (r s) : 0 ≤ period c r s := abs_nonneg _

variable (n) in
theorem exists_period_scale (z : r ≠ 0) : ∃ C > 0, ∀ (c : Chain n) {r'} (s), r' ≠ 0 → period c r' (c.fwd.scale r s) ≤ C * period c r' s :=
  (exists_scale_le n z).imp fun _ h => ⟨h.1, fun c _ s z' => by rw [period, scale_comm c z' z]; exact h.2 ..⟩

theorem period_eq (z : r ≠ 0) (s) : period c r s = |c.upto s (shrink r (standardBump n) - standardBump n) - c.anomaly r| := by
  rw [map_sub, upto_shrink _ z, isPositiveDefiniteBump_box_one.zero, period, bumpMass, bumpMass]; ring_nf

theorem tendsto_period (z : r ≠ 0) : Tendsto (period c r) atBot (𝓝 |c.anomaly r|) := by
  rw [funext (period_eq c z)]
  simpa only [zero_sub, abs_neg] using ((c.tendsto_upto_atBot (φ := shrink r (standardBump n) - standardBump n) (by simp [shrink_apply z])).sub_const (c.anomaly r)).abs

end FormsAsCovers.Boundary.Bars
