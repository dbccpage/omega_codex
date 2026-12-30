import Gln.GaussianModel.FormsAsCovers.Boundary.TriangularPlaces.BallLimits
import Gln.GaussianModel.AllRanks.TestFunctions.Cutoff

noncomputable section
namespace FormsAsCovers.Boundary.Bars
open Grand Grand.𝔸 Grand.Chain Grand.Chain.Blocks MeasureTheory Set Filter Topology
variable {n : ℕ} {P : Type}

theorem upto_nonneg (c : Chain n) {φ : Test (Fin n) ℝ} (p : ∀ x, 0 ≤ φ x) (z : φ 0 = 0) (s) : 0 ≤ c.upto s φ := c.upto_of_zero z s ▸ integral_nonneg p

theorem upto_mono (c : Chain n) {φ : Test (Fin n) ℝ} (p : ∀ x, 0 ≤ φ x) {a b} (l : a ≤ b) : c.upto a φ ≤ c.upto b φ :=
  sub_nonneg.1 (c.upto_sub l φ ▸ integral_nonneg p)

namespace Run
variable {R : Run n P} {a b s : P → ℝ} {x l : Fin n → 𝔸} {K O : Set (Fin n → 𝔸)} {φ : Test (Fin n) ℝ}

theorem NegligiblePeriods.psi_eq (h : R.NegligiblePeriods a) (f : R.Far a b) (mx : x ∈ R.ball a) (ml : l ∈ R.mirror.ball (-b)) : psi (l ⬝ᵥ x) = 1 := by
  suffices 1 ≤ (psi (l ⬝ᵥ x) : ℂ).re by
    have e := (le_of_abs_le (abs_re_psi _)).antisymm this
    exact Circle.ext (Complex.ext e (Complex.abs_re_eq_norm.1 (by simp [e])))
  by_contra! lt
  obtain ⟨θ, i⟩ := exists_isPositiveDefiniteBump (U := {x | 0 < (psi (l ⬝ᵥ x) : ℂ).re}) ((isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp))
  have pos : 0 < Test.mirror θ l := by
    rw [Test.mirror_eq]
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0) (by fun_prop) i.compact.mul_left (fun x => ?_) (by simp [i.zero])
    by_cases z : θ x = 0
    exacts [by simp [z], mul_nonneg (i.mem z).out.le (i.nonneg x)]
  obtain ⟨δ, δ0, lt⟩ := exists_between (mul_pos (sub_pos.2 lt) pos)
  obtain ⟨X, ox, V, v, big⟩ := mem_nhds_prod_iff.1 <| (isOpen_lt continuous_const (by fun_prop) :
    IsOpen {z : (Fin n → 𝔸) × (Fin n → 𝔸) | δ < (1 - (psi (z.2 ⬝ᵥ z.1) : ℂ).re) * Test.mirror θ z.2}).mem_nhds (x := (x, l)) lt
  obtain ⟨L, ol, W, w, add⟩ := mem_nhds_prod_iff.1 (continuous_add.tendsto' (l, 0) _ (add_zero _) v)
  obtain ⟨C, C0, near⟩ := exists_le_near w
  obtain ⟨D, D0, lip⟩ := exists_lipschitz (Test.mirror θ)
  obtain ⟨r, z, hx⟩ := Has.keeps mx has_zero (O := X) (κ := 1 - δ * C / D / 2) (sub_lt_self _ (by positivity)) (by simpa)
  obtain ⟨r', z', hl⟩ := ml L ol
  obtain ⟨p, ⟨u, mu, k⟩, ⟨ξ, mξ, e⟩, lt⟩ := (hx.and (hl.and (h.lt f (mul_ne_zero z' z)))).exists
  rw [(R.c p).fwd.scale_mul z' z, ← scale_inv (R.c p) z' (b p), OrderIso.lt_iff_lt] at lt
  rw [Pi.neg_apply, scale_mirror _ z'] at e
  generalize (R.c p).fwd.scale r'⁻¹ (b p) = b at lt e
  generalize (R.c p).fwd.scale r (a p) = a at lt k
  change ξ ∈ points (R.c p).mirror _ at e
  generalize R.c p = c at k e
  have T := c.isTransform a b
  have m := sub_pos.2 (strictMono_reparam c.mirror (neg_lt_neg lt))
  have val (ξ) : Test.mirror (θ - Test.translate u θ) ξ = (1 - (psi (ξ ⬝ᵥ u) : ℂ).re) * Test.mirror θ ξ := by
    rw [map_sub, Test.sub_apply, mirror_translate_even i.even]; ring
  have q (ξ) : 0 ≤ Test.mirror (θ - Test.translate u θ) ξ / δ := div_nonneg (val ξ ▸ mul_nonneg (sub_nonneg.2 (le_of_abs_le (abs_re_psi _))) (i.definite ξ)) δ0.le
  have low := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg q)).1 <| (near (neg_le_neg lt.le) e).trans <|
    ((T.right _).div_const δ).measure_le_integral (.of_forall q) fun y m => (one_le_div δ0).2 <| val y ▸
      (big (mk_mem_prod mu (show y ∈ V by simpa using add (mk_mem_prod mξ m)))).out.le
  rw [integral_div, T.eq', le_div_iff₀ δ0, show ∫ x, (θ - Test.translate u θ) x ∂_ = _ from integral_sub (T.left _) (T.left _)] at low
  have up := (le_abs_self _).trans (lip c.mirror (-b) (-a))
  rw [c.mirror.upto_sub (neg_le_neg lt.le), T.eq', abs_of_pos m] at up
  have := mul_le_mul_of_nonneg_left up (show 0 ≤ δ * C / D by positivity)
  rw [← mul_assoc, div_mul_cancel₀ _ D0.ne'] at this
  linarith [k le_rfl b θ i.nonneg i.even, mul_pos (mul_pos δ0 C0) m]

theorem NegligiblePeriods.integral_le (h : R.NegligiblePeriods b) (f : R.Far a b) (z : ∀ x ∈ R.ball b, φ x = 0) {ε : ℝ} (e : 0 < ε) :
    ∀ᶠ p in R.U, ∫ x, φ x ∂(R.c p).fwd.green (a p) (b p) ≤ 3 * ε * (bumpMass (R.c p) (b p) - bumpMass (R.c p) (a p)) := by
  obtain ⟨k, C, C0, tail⟩ := exists_abs_le_seminorm n φ.level_ne_zero
  obtain ⟨r, r0, small⟩ := ((eventually_gt_atTop 0).and ((Test.tendsto_cutoff φ 0 k).eventually (ge_mem_nhds (div_pos e C0)))).exists
  rw [pow_zero, one_mul, le_div_iff₀ C0] at small
  have cK := isCompact_box (ι := Fin n) r (φ.level : ℚ)⁻¹
  have out : ∀ x ∉ box r (φ.level : ℚ)⁻¹, Test.cutoff r φ x = 0 := fun x => not_imp_comm.1 fun z =>
    ⟨Test.of_cutoff r0 z, φ.hasLevel.support fun e => z (by simp [Test.cutoff_apply, e])⟩
  generalize box (ι := Fin n) r (φ.level : ℚ)⁻¹ = K at cK out
  obtain ⟨D, D0, all⟩ := exists_real_le' cK
  obtain ⟨M, M0, bound⟩ := (cK.image φ.continuous).isBounded.exists_pos_norm_le
  have cL : IsCompact (K ∩ {x | ε / D ≤ ‖φ x‖}) := cK.inter_right (isClosed_le continuous_const φ.continuous.norm)
  filter_upwards [f.le, (Big.const_mul f (div_pos e M0)).lt (mt (h.meets (a := a) cL) fun ⟨x, m, _, l⟩ =>
    (div_pos e D0).not_ge (by simpa [z x m] using l))] with p le lt
  have i {K} (k : IsCompact K) (M : ℝ) := (integrableOn_const (C := M) (μ := (R.c p).fwd.green (a p) (b p)) k.measure_ne_top).integrable_indicator k.measurableSet
  have core := integral_mono ((R.c p).fwd.integrable (Test.cutoff r φ) _ _) ((i cK (ε / D)).add (i cL M)) fun x => by
    by_cases m : x ∈ K
    · have := (le_abs_self _).trans (Test.norm_cutoff_le r φ x)
      have := bound _ ⟨x, m, rfl⟩
      have := div_pos e D0
      classical simp only [Pi.add_apply, indicator_apply, mem_inter_iff, m, mem_ofPred_eq]; grind
    · simp [m, out x m]
  rw [integral_add' (i cK _) (i cL _), integral_indicator_const _ cK.measurableSet, integral_indicator_const _ cL.measurableSet, smul_eq_mul, smul_eq_mul] at core
  have m := sub_nonneg.2 (bumpMass_mono (R.c p) le)
  have rest := (le_abs_self _).trans (tail (R.c p) (φ - Test.cutoff r φ) le (Test.level_sub_dvd dvd_rfl (Test.level_cutoff_dvd r φ)))
  grw [small, show ∫ x, (φ - Test.cutoff r φ) x ∂_ = _ from integral_sub ((R.c p).fwd.integrable _ _ _) ((R.c p).fwd.integrable _ _ _)] at rest
  grw [lt, all _ le] at core
  field_simp at core; linarith

theorem NegligiblePeriods.mem_mirror (ha : R.NegligiblePeriods a) (hb : R.NegligiblePeriods b) (f : R.Far a b) (h : ∀ x ∈ R.ball b, psi (x ⬝ᵥ l) = 1) : l ∈ R.mirror.ball (-a) := fun O o => by
  obtain ⟨K, o, sub, k⟩ := local_compact_nhds (interior_mem_nhds.2 o)
  suffices ∃ x ∈ R.mirror.ball (-a), x ∈ K from this.elim fun x m => m.1 O (mem_interior_iff_mem_nhds.1 (sub m.2))
  obtain ⟨θ, i⟩ := exists_isPositiveDefiniteBump ((continuous_add_const l).tendsto' 0 l (zero_add l) o)
  obtain ⟨C, C0, low⟩ := exists_le_integral i.nonneg (by simp [i.zero])
  obtain ⟨D, D0, flip⟩ := exists_mirror_le n
  refine ha.mirror.meets (a := -b) k ((Big.const_mul f.mirror (half_pos C0)).mono ?_)
  filter_upwards [f.le, hb.integral_le (φ := Test.mirror (θ - Test.translate l θ)) f (fun x m => by simp [mirror_translate_even i.even, h x m])
    (ε := C / D / 6) (by positivity)] with p le small
  have T := (R.c p).isTransform (a p) (b p)
  have flip := (le_abs_self _).trans (flip (R.c p).mirror (-b p) (-a p))
  rw [neg_neg, neg_neg, mirror_mirror, abs_of_nonneg (sub_nonneg.2 (bumpMass_mono _ (neg_le_neg le)))] at flip
  grw [flip, T.eq, show ∫ x, (θ - Test.translate l θ) x ∂_ = _ from integral_sub (T.right _) (T.right _)] at small
  have := integral_le_real (φ := Test.translate l θ) T.right k (fun _ => i.le_one _) fun x z => by simpa using i.mem z
  field_simp at small
  simp only [Pi.neg_apply]; linarith [low (R.c p).mirror (neg_le_neg le)]

variable (R) in
structure Clean (b : P → ℝ) (O : Set (Fin n → 𝔸)) : Prop where
  isOpen : IsOpen O
  zero : 0 ∈ O
  anomaly {N : ℕ} : N ≠ 0 → ¬R.Big fun p => |(R.c p).anomaly N|
  small {φ : Test (Fin n) ℝ} : tsupport φ ⊆ O \ {0} → ¬R.Big fun p => (R.c p).upto (b p) φ

theorem Clean.negligiblePeriods_of_clean (h : R.Clean b O) (l : a ≤ᶠ[R.U] b) : R.NegligiblePeriods a := calm_of_forall_prime_not_big_period fun q pp big => by
  have z : (q : ℚ) ≠ 0 := mod_cast pp.ne_zero
  obtain ⟨K, o, sub, k⟩ := local_compact_nhds (h.isOpen.mem_nhds h.zero)
  have T (r : ℚ) := (continuous_const_smul (T := Fin n → 𝔸) r).tendsto' 0 0 (smul_zero _)
  obtain ⟨V, v, β, i⟩ := exists_bump_nhds (inter_mem o (T (q : ℚ)⁻¹ o))
  obtain ⟨χ, one, pos, -, s⟩ := Test.exists_plateau (k.diff (isOpen_interior (s := V ∩ ((q : ℚ) • ·) ⁻¹' V))) (h.isOpen.sdiff isClosed_singleton)
    (sdiff_subset_sdiff sub (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 (inter_mem v (T q v)))))
  have χ0 : χ 0 = 0 := image_eq_zero_of_notMem_tsupport fun m => (s m).2 rfl
  have β0 := i.eq_one (mem_of_mem_nhds v)
  have le (x) : |β ((q : ℚ) • x) - β x| ≤ χ x := by
    by_cases m : x ∈ K
    · by_cases m' : x ∈ interior (V ∩ ((q : ℚ) • ·) ⁻¹' V)
      · simp [i.eq_one (interior_subset m').1, i.eq_one (interior_subset m').2, (pos x).1]
      · exact one x ⟨m, m'⟩ ▸ abs_sub_le_of_nonneg_of_le (i.nonneg _) (i.le_one _) (i.nonneg _) (i.le_one _)
    · rw [i.eq_zero (m ·.1), i.eq_zero fun k => m (by simpa [z] using k.2)]; simp [(pos x).1]
  obtain ⟨C, C0, low⟩ := exists_le_integral i.nonneg (by simp [β0])
  refine h.small s (((big.const_mul C0).sub (h.anomaly pp.ne_zero)).mono (l.mono fun p l => le_trans ?_ (upto_mono _ (pos · |>.1) l)))
  have up := upto_nonneg (R.c p) (φ := χ + (shrink q β - β)) (fun x => by have := le x; simp only [Test.add_apply, Test.sub_apply, shrink_apply z]; grind)
    (by simp [shrink_apply z, χ0]) (a p)
  have down := upto_nonneg (R.c p) (φ := χ - (shrink q β - β)) (fun x => by have := le x; simp only [Test.sub_apply, shrink_apply z]; grind)
    (by simp [shrink_apply z, χ0]) (a p)
  simp only [map_add, map_sub, upto_shrink _ z, β0, one_mul] at up down
  have := neg_abs_le ((R.c p).anomaly q)
  have := le_abs_self ((R.c p).anomaly q)
  obtain k | k := le_total (a p) ((R.c p).fwd.scale q (a p)) <;> have e := low (R.c p) k <;> rw [← (R.c p).upto_sub k] at e
  · rw [period, abs_of_nonneg (sub_nonneg.2 (bumpMass_mono _ k))]; linarith
  · rw [period, abs_of_nonpos (sub_nonpos.2 (bumpMass_mono _ k))]; linarith

theorem Clean.eq_zero (h : R.Clean b O) (f : R.Far a b) (m : x ∈ R.ball a) (o : x ∈ O) : x = 0 := by
  by_contra z
  obtain ⟨s, f, f'⟩ := f.exists_between
  have op := h.isOpen.sdiff (isClosed_singleton (x := 0))
  obtain ⟨K, o, sub, k⟩ := local_compact_nhds (op.mem_nhds ⟨o, z⟩)
  obtain ⟨χ, one, pos, -, sub⟩ := Test.exists_plateau k op sub
  obtain ⟨L, ol, W, w, add⟩ := mem_nhds_prod_iff.1 (continuous_add.tendsto' (x, 0) _ (add_zero _) o)
  obtain ⟨C, C0, near⟩ := exists_le_near w
  refine h.small sub ((Big.const_mul f' C0).mono ?_)
  filter_upwards [f'.le, (h.negligiblePeriods_of_clean (f.trans f').le).eventually_mem f m ol] with p le ⟨u, mu, e⟩
  have := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg (pos · |>.1))).1 <| (near le e).trans <|
    ((R.c p).fwd.integrable χ _ _).measure_le_integral (.of_forall (pos · |>.1)) fun y m => (one y (by simpa using add (mk_mem_prod mu m))).ge
  rw [← (R.c p).upto_sub le] at this
  linarith [upto_nonneg (R.c p) (pos · |>.1) (image_eq_zero_of_notMem_tsupport fun m => (sub m).2 rfl) (s p)]

end Run
end FormsAsCovers.Boundary.Bars
