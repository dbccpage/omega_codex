import Gln.GaussianModel.AllRanks.Twisted.Lang.Jets
import Gln.GaussianModel.AllRanks.Twisted.Lang.CompactFamilies

namespace Grand.Twisted
open GaussianFoundations GaussianFoundations.Galois Maass Filter Topology Mirror Lin.Sub Far Function MeasureTheory ComplexConjugate 𝔸
open RankTwoForms.Planes hiding Frame
open Finset hiding mem_pow mem_inf
open ZMod (toCircle)
noncomputable section
set_option linter.unusedSectionVars false

variable {τ : Scale} {L Ω : Lin} [World L] {W : AllFields τ L} {n : ℕ} [HasField n] [NeZero n] {m : Crossings W n} [Tensor Ω] [Complete Ω] [IsRich Ω] {P : Type}
  [MulAction (Addr n) P] [Points (Addr n) P] {C : Maass.Curve Ω (Addr n) P} [C.IsAdditive] {v : C.Var} (s : Setting m v) {r t δ : ℝ} {χ : PhaseProfile (Addr n)}
  {β : Profile (Addr n)} {ν : Addr n → ℂ} (q : Quad (Addr n)) (θ : Circle) {φ : Test (Fin n) ℂ}

def entry (x : Addr n × Circle) (ξ : Addr n) : ℝ := (hat q.κ ξ * wave ξ x.1 * conj (x.2 : ℂ)).re

theorem abs_entry_le (x ξ) : |entry q x ξ| ≤ ‖hat q.κ ξ‖ := (Complex.abs_re_le_norm _).trans (by simp)

variable (χ β ν) in
def IsRipple : Prop := ∀ u z, χ u z = β u + (ν u * conj ((z * θ : Circle) : ℂ)).re

variable {θ} in
theorem IsRipple.mass_eq (h : IsRipple χ β ν θ) : χ.mass = β.mass := (integral_congr_ae (.of_forall fun u => by
  simpa [h _ _, -Complex.mul_re] using integral_harmonics (β u) 1 (ν u) 0 θ)).trans β.mass_eq_integral.symm

variable {θ} in
theorem IsRipple.le (h : IsRipple χ β ν θ) (l : ∀ u, ‖ν u‖ ≤ β u) (u z) : χ u z ≤ 2 * β u := by grw [h u z, Complex.re_le_norm, two_mul]; simpa using l u

theorem Quad.zero_near_cell {u} (m : u ∈ tsupport q.β) : q.ψ u = 0 ∧ q.κ u = 0 := by
  have : q.ψ u = 0 := closure_minimal (t := {u | q.ψ u = 0}) (fun u n => by
    have := congr($(q.disjoint.eq_bot) u); simp at this n ⊢; grind) (isClosed_eq q.ψ.continuous continuous_const) m
  exact ⟨this, by simpa [this] using q.norm_κ u⟩

variable {q} (e : ∀ u, φ u = q.κ (shift u))
include e

theorem hat_eq_transform : hat q.κ = fun ξ => φ.transform (tw (shift.symm ξ)) := funext fun ξ => (integral_congr_ae (.of_forall fun u => by
  beta_reduce; rw [← conj_psi, e, smul_eq_mul, mul_comm]; rfl) : φ.transform (tw (shift.symm ξ)) = ∫ u, q.κ (shift u) * conj (wave ξ (shift u) : ℂ)).symm

theorem integrable_hat_κ : Integrable (hat q.κ) := hat_eq_transform e ▸ integrable_tw φ.transform.integrable

theorem integrable_mean : Integrable fun ξ => (hat q.κ ξ * conj (hat q.ν ξ)).re / (2 * q.β.mass) := by
  have b ξ : ∀ᵐ u, ‖q.ν u * conj (wave ξ u : ℂ)‖ ≤ q.β u := .of_forall (by simpa using q.norm_ν)
  have c : Continuous (hat q.ν) := continuous_of_dominated (fun _ => Continuous.aestronglyMeasurable (by fun_prop)) b q.β.integrable
    (.of_forall fun u => show Continuous fun ξ : Addr n => q.ν u * conj (psi (tw (shift.symm ξ) ⬝ᵥ shift.symm u) : ℂ) by fun_prop)
  exact ((integrable_hat_κ e).mul_bdd (Complex.continuous_conj.comp c).aestronglyMeasurable
    (.of_forall fun ξ => (RCLike.norm_conj _).trans_le (norm_integral_le_of_norm_le q.β.integrable (b ξ)))).re.div_const _

namespace Setting

omit e in
variable (q) in
def common (i : m.I) (a : ZMod (m.p i)) : ℝ := orders (m.c i).swap (fun ξ => ‖hat q.κ (shift (tw ξ))‖) a / s.T.width

omit e in
theorem commute_scalar (S : ∀ i, ZMod (m.p i) → ℝ) (a) : Commute (s.op fun i => scalarSq _ (S i)) (s.op a) :=
  .map (funext fun i => (commute_scalarSq (a i)).eq) s.op

theorem summable_below {p} (c : Crossing n p) {f : Addr n → ℝ} (l : ∀ ξ, |f ξ| ≤ ‖hat q.κ ξ‖) : Summable fun t => f (shift (tw (address c.g t))) :=
  (summable_test φ.transform c.g).of_norm_bounded fun _ => (l _).trans_eq (by simp [hat_eq_transform e])

omit e in
theorem summable_profile {p} (c : Crossing n p) (ψ : Profile (Addr n)) : Summable fun t => ψ (shift (address c.g t)) :=
  summable_of_compact (ψ.hasCompactSupport.comp_homeomorph shift) (subset_tsupport _) _

theorem plane_zeros (i b) : s.plane (q.zeros.turn θ) i b = share (m.c i) s.T.width q.ψ b.1 +
    orders (m.c i) (fun u => (φ u * conj ((toCircle b.2 * θ : Circle) : ℂ)).re) b.1 / (s.T.width * density (m.c i).g) := by
  rw [share, ← add_div, orders, orders, ← Summable.tsum_add]
  · simp only [e]; rfl
  exacts [(summable_profile _ _).subtype _, ((summable_test φ _).subtype _).of_norm_bounded fun _ => (Complex.abs_re_le_norm _).trans (by simp; rfl)]

theorem eventually_line {K} (k : IsCompact K) : ∀ᶠ i in m.𝒰, ∀ t, address (m.c i).g t ∈ K → ∀ (k a : ZMod (m.p i)) (ψ : Profile (Addr n)),
    (∀ ξ, ψ ξ ≤ ‖hat q.κ ξ‖ + entry q (shift (address (m.c i).g t), toCircle k * θ) ξ) → orders (m.c i).swap (dualProfile ψ <| shift ·) a / s.T.width ≤
      s.common q i a + ∑ j, s.plane (q.zeros.turn θ) i (j, k + a * (j - res (m.p i) (m.c i).α t)) - ∑ j, share (m.c i) s.T.width q.ψ j := by
  obtain ⟨N, z, den⟩ := (divisible_ne_zero.and (eventually_all.2 fun j => eventually_subset_multiples (k.image (f := (finite · j)) (by fun_prop)))).exists
  filter_upwards [eventually_unit m z, eventually_unit m (NeZero.ne φ.level)] with i u u' t h k a ψ l
  simp only [s.plane_zeros θ e, sum_add_distrib, ← sum_div, AddChar.map_add_eq_mul, mul_right_comm _ _ θ,
    sum_line _ φ u' u ((den_iff z (m.c i).integral_g).2 (mem_lattice.2 fun j => den j _ ⟨_, h, rfl⟩))]
  rw [add_sub_assoc, add_sub_cancel_left, mul_comm s.T.width, mul_div_mul_left _ _ (density_pos _).ne', common, ← add_div]
  refine div_le_div_of_nonneg_right ((hasSum_le (fun _ => l _) ((summable_profile (m.c i).swap (dualProfile ψ)).subtype _).hasSum
    (((summable_below e (m.c i).swap (f := (‖hat q.κ ·‖)) (by simp)).subtype _).hasSum.add ((summable_below e (m.c i).swap (abs_entry_le q _)).subtype _).hasSum)).trans_eq ?_) s.pos.le
  simp only [entry, hat_eq_transform e, Homeomorph.symm_apply_apply, wave_shift_shift_eq_psi, tw_tw]; rfl

theorem sum_zeros (i) : ∑ b, s.plane (q.zeros.turn θ) i b = (m.p i : ℕ) * ∑ j, share (m.c i) s.T.width q.ψ j := by
  have z : ∑ k : ZMod (m.p i), conj (toCircle k : ℂ) = 0 := by
    simpa [ZMod.stdAddChar_apply] using congr(conj $(AddChar.sum_mulShift 1 (ZMod.isPrimitive_stdAddChar (m.p i))))
  simp only [s.plane_zeros θ e, Fintype.sum_prod_type, sum_add_distrib, orders_re, ← sum_div, ← Complex.re_sum, ← mul_sum, Circle.coe_mul, map_mul, ← sum_mul, z]
  simp [mul_sum]

theorem eventually_common (l : ∫ ξ, ‖hat q.κ ξ‖ < t) : ∀ᶠ i in m.𝒰, ∑ a, s.common q i a ≤ t * density (m.c i).h / s.T.width := by
  rw [← integral_shift, ← integral_tw] at l
  simp only [common, ← sum_div, hat_eq_transform e, Homeomorph.symm_apply_apply, tw_tw] at l ⊢
  filter_upwards [m.tendsto_h.eventually (eventually_tsum_le φ.transform l)] with i h
  rw [sum_orders (m.c i).swap (f := (‖φ.transform ·‖)) (summable_test ..), Crossing.swap_g]
  exact div_le_div_of_nonneg_right h s.pos.le

theorem eventually_balanced (l : ∫ ξ, ‖hat q.κ ξ‖ < t) : ∀ᶠ i in m.𝒰,
    Balanced (s.Q i) (s.Q' i) (s.plane (q.zeros.turn θ) i) (s.common q i) (∑ j, share (m.c i) s.T.width q.ψ j) (t / s.g.T.width) := by
  obtain ⟨u, lo, hi⟩ := exists_between l
  filter_upwards [s.eventually_line θ e (isCompact_singleton (x := 0)), s.eventually_common e lo] with i line sum
  have := s.pos; have := s.pos'; have := (s.B i).pos; have := density_pos (m.c i).h
  refine ⟨s.plane_nonneg _ i, fun _ => div_nonneg (orders_nonneg _ (by simp) _) s.pos.le, s.sum_zeros θ e i, fun a k => ?_, ?_⟩
  · simpa [Mirror.res, orders] using line 0 (by simp) k a 0 fun ξ => by rw [Divisor.zero_apply]; exact neg_le_iff_add_nonneg'.1 (neg_le_of_abs_le (abs_entry_le ..))
  grw [sum, s.scale_eq]; field_simp; exact hi

omit e in
theorem support_ripple (h : ∀ u z, χ u z ≤ 2 * β u) (z) : support (fun u => χ (shift u) z) ⊆ shift ⁻¹' tsupport β := fun u n =>
  subset_tsupport β fun e => n (le_antisymm ((h ..).trans_eq (mul_eq_zero_of_right _ e)) (by simp))

omit e in
theorem eventually_apart (h : ∀ u z, χ u z ≤ 2 * q.β u) : ∀ᶠ i in m.𝒰, ∀ b, s.plane χ i b ≠ 0 → ∀ k, s.plane (q.zeros.turn θ) i (b.1, k) = 0 := by
  obtain ⟨K, k, sub⟩ := (q.zeros.turn θ).exists_compact
  filter_upwards [eventually_distinct m (k.union (shift.isCompact_preimage.2 q.β.hasCompactSupport))] with i inj b n k
  obtain ⟨t, z, r⟩ := exists_of_orders _ (left_ne_zero_of_mul n)
  replace z := support_ripple h _ z
  rw [← r, plane, share, orders_res _ inj ((sub _).trans Set.subset_union_left) (.inr z)]
  simp [Quad.zeros, PhaseProfile.ripple_apply, q.zero_near_cell (u := shift (address (m.c i).g t)) z]

omit e in
theorem integral_entries (h : IsRipple χ q.β ν θ) (c : Continuous ν) (l : ∀ u, ‖ν u‖ ≤ q.β u) (ξ) :
    ∫ u, ∫ z, χ u z * entry q (u, z * θ) ξ ∂phases = (hat q.κ ξ * conj (hat ν ξ)).re / 2 := by
  have i : Integrable fun u => hat q.κ ξ * conj (ν u * conj (wave ξ u : ℂ)) :=
    (q.β.integrable.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (.of_forall (by simpa))).const_mul _
  rw [hat.eq_1 ν, ← integral_conj, ← integral_const_mul, ← RCLike.re_to_complex, ← integral_re i, ← integral_div]
  exact integral_congr_ae (.of_forall fun u => by
    simpa [h _ _, entry, -Complex.mul_re, -RCLike.mul_re, mul_assoc, mul_comm (conj (ν u))] using integral_harmonics (q.β u) 0 (ν u) (hat q.κ ξ * wave ξ u) θ)

variable (w : s.T.width = q.width) (h : IsRipple χ q.β ν θ) (c : Continuous ν) (l : ∀ u, ‖ν u‖ ≤ q.β u)
include w h c l

theorem isDiagonal (p : 0 < δ) (et : (∫ ξ, ‖hat q.κ ξ‖) + δ / 2 = t) (lt : t ≤ s.g.T.width) :
    s.g.IsDiagonal (s.space (s.plane χ)) (s.op fun i => scalarSq _ (s.common q i))
      (s.op fun i => mulSq _ (s.plane χ i) (zeroSeries (s.Q i) (s.plane (q.zeros.turn θ) i) (s.common q i) (∑ j, share (m.c i) s.T.width q.ψ j)))
      (2 * ‖hat q.κ ·‖) (fun ξ => (hat q.κ ξ * conj (hat ν ξ)).re / (2 * q.β.mass)) t δ := by
  classical
  have R := s.hasRank_plane (h.mass_eq.trans_lt (w ▸ lt_add_of_pos_left _ q.ψ_pos))
  have k := shift.isCompact_preimage.2 q.β.hasCompactSupport
  have sub := support_ripple (h.le l)
  obtain ⟨I, _, part, ψ, ψ', err, le', mass, spec, near⟩ := exists_small_parts (σ := entry q) (δ := δ / 11) (by rw [hat_eq_transform e]; fun_prop) (integrable_hat_κ e).norm
    (by simp) (by unfold entry; rw [hat_eq_transform e]; change Continuous fun x : (Addr n × Circle) × Addr n => (_ * (psi (tw (shift.symm x.2) ⬝ᵥ shift.symm x.1.1) : ℂ) * _).re; fun_prop)
    (abs_entry_le q) (q.β.hasCompactSupport.prod isCompact_univ) 
    (.prod (Set.nonempty_iff_ne_empty.2 fun z => q.β_pos.ne' (by simp [Divisor.mass_eq_integral, tsupport_eq_empty_iff.1 z])) Set.univ_nonempty)
    (fun x m => by
      have i : Integrable fun ξ => hat q.κ ξ * wave ξ x.1 := hat_eq_transform e ▸ (integrable_tw (φ.transform.modulate (shift.symm x.1)).integrable).congr (.of_forall fun ξ =>
        (mul_comm ..).trans (by rw [dotProduct_comm]; rfl))
      refine (integral_re (i.mul_const _)).trans ?_
      rw [integral_mul_const, show ∫ ξ, hat q.κ ξ * wave ξ x.1 = 0 from .trans (integral_congr_ae (.of_forall fun ξ => by
        rw [hat_eq_transform e]; exact (mul_comm ..).trans congr(($(congrArg psi (dotProduct_comm ..)) : ℂ) * _))) (((integral_tw _).trans (φ.inversion (shift.symm x.1))).trans ((e _).trans (q.zero_near_cell m.1).2))]
      simp) (by positivity)
  let vec i := invFunOn (res (m.p i) (m.c i).α) (address (m.c i).g ⁻¹' (shift ⁻¹' tsupport q.β))
  let pt i (b : ZMod (m.p i) × ZMod (m.p i)) := (shift (address (m.c i).g (vec i b.1)), toCircle b.2 * θ)
  have good i b (n : s.plane χ i b ≠ 0) : (pt i b).1 ∈ tsupport q.β ∧ res (m.p i) (m.c i).α (vec i b.1) = b.1 :=
    invFunOn_pos (s := address (m.c i).g ⁻¹' (shift ⁻¹' tsupport q.β)) ((exists_of_orders _ (left_ne_zero_of_mul n)).imp fun _ h => ⟨sub _ h.1, h.2⟩)
  let E a := s.op fun i => projSq _ (s.plane χ i) {b | part (pt i b) = a}
  have lim (f : I → ℝ) : Tendsto (fun i => (∑ b, s.plane χ i b * f (part (pt i b))) / (m.p i : ℕ)) m.𝒰 (𝓝 (∑ a, rk (E a).range * f a)) :=
    (tendsto_finsetSum _ fun a _ => (s.tendsto_part R _).mul_const (f a)).congr fun i => by
      simp only [div_mul_eq_mul_div, ← sum_div, sum_mul, sum_filter]; rw [sum_comm]; simp
  have total : ∑ a, rk (E a).range = χ.mass / s.T.width := tendsto_nhds_unique (by simpa using lim 1) R.tendsto
  have t0 : 0 ≤ t / s.g.T.width := div_nonneg (by rw [← et]; positivity) s.pos'.le
  have B := s.eventually_balanced θ e (t := t) (by linarith)
  have scale i (ψ : Profile (Addr n)) a {x} (l : orders (m.c i).swap (dualProfile ψ <| shift ·) a / s.T.width ≤ x) : share (m.c i).swap s.g.T.width (dualProfile ψ) a ≤ x * (s.Q i).scale / (s.Q' i).scale := by
    have := s.pos; have := (s.B i).pos; have := (s.B i).pos'
    grw [← l, s.scale_eq, share]; exact le_of_eq (by rw [Crossing.swap_g]; field_simp)
  refine ⟨I, _, E, ψ, ψ', fun x m => ?_, total.trans (s.rk_space R).symm, ?_, fun a => ⟨⟨s.fibre_op fun _ => const_projSq _,
    ⟨s.commute_scalar .., (s.op_mul (R.light.mono fun _ l => l.mul_mul ..)).trans (s.op_mul (R.light.mono fun _ l => by rw [projSq, l.mul_mul, mul_comm])).symm⟩,
    (spec a).1, ⟨by linarith [mass.1, (spec a).1], by linarith [mass.2, (spec a).1]⟩, ?_, ?_⟩,
    Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (s.mul_mem_space R ..), (spec a).2.1⟩⟩
  · obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m
    rw [← Lin.Map.sum_apply, ← map_sum, ← Lin.Map.mul_apply, s.op_mul (c := fun i => mulSq _ (s.plane χ i) 1)
      (R.light.mono fun i l => by rw [Finset.sum_apply, sum_projSq (part <| pt i ·), l.mul_mul, one_mul])]
  · have i := integrable_finsetSum univ fun a _ => (spec a).2.2.1.const_mul (rk (E a).range)
    have z : 0 < χ.mass / s.T.width := div_pos (h.mass_eq ▸ q.β_pos) s.pos
    refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (i.div_const (χ.mass / s.T.width)) (.of_forall fun ξ => ?_)).trans ?_
    swap
    · rw [integral_div, integral_finsetSum _ fun a _ => (spec a).2.2.1.const_mul _, div_le_iff₀' z, ← total, sum_mul]
      exact sum_le_sum fun a _ => (integral_const_mul ..).trans_le (mul_le_mul_of_nonneg_left (by linarith [(spec a).2.2.2]) (rk_nonneg _))
    have sub' z : support (fun u => χ (shift u) z * entry q (shift u, z * θ) ξ) ⊆ _ := fun _ n => sub z (left_ne_zero_of_mul n)
    have mean : Tendsto (fun i => (∑ b, s.plane χ i b * entry q (pt i b) ξ) / (m.p i : ℕ)) m.𝒰 (𝓝 ((hat q.κ ξ * conj (hat ν ξ)).re / 2 / s.T.width)) := by
      rw [← integral_entries θ h c l]
      refine ((tendsto_plane m (by unfold entry; fun_prop) k sub').div_const s.T.width).congr' ((eventually_distinct m k).mono fun i inj => ?_)
      simp only [sum_div]
      refine sum_congr rfl fun b _ => ?_
      rw [plane, share, orders, orders, tsum_congr (g := fun t : Mirror.res (m.p i) (m.c i).α ⁻¹' {b.1} => χ (shift (address (m.c i).g t)) (toCircle b.2) * entry q (pt i b) ξ)
        fun t => mul_eq_mul_left_iff.2 (or_iff_not_imp_right.2 fun n => by
          simp only [pt, show vec i b.1 = t from (congrArg _ t.2.symm).trans (inj.leftInvOn_invFunOn (sub _ n))]), tsum_mul_right]
      ring
    refine (le_div_iff₀ z).2 (le_trans (le_of_eq ?_) (le_of_tendsto_of_tendsto' ((lim fun a => ψ a ξ - ψ' ξ).sub mean).abs (lim (err · ξ)) fun i => ?_))
    · rw [← abs_of_pos z, ← abs_mul, s.rk_space R, h.mass_eq]
      simp only [div_mul_eq_mul_div, ← sum_div]
      exact congrArg _ (by field_simp [s.pos.ne', q.β_pos.ne'])
    grw [← sub_div, ← sum_sub_distrib, abs_div, Nat.abs_cast, abs_sum_le_sum_abs]
    gcongr with b
    rw [← mul_sub, abs_mul, abs_of_nonneg (s.plane_nonneg χ i b)]
    obtain z | z := eq_or_ne (s.plane χ i b) 0
    exacts [by simp [z], mul_le_mul_of_nonneg_left (near _ ⟨(good i b z).1, trivial⟩ ξ).2 (s.plane_nonneg χ i b)]
  all_goals simp only [E, ← map_mul, s.polys_eq, s.K_eq, sub_div, div_self s.pos'.ne']; rw [op_eq, preimage_lim]; apply s.lim_mono
  · filter_upwards [B, R.light, s.eventually_apart θ (h.le l), s.eventually_line θ e k,
      (tendsto_share m.swap s.g.T.width (dualProfile (ψ a))).eventually_lt_const ((div_lt_one s.pos').2 (by rw [mass_dualProfile]; linarith [mass.1, (spec a).1]))] with i B R d line sum x m
    refine Lin.Map.mem_preimage.2 ((s.B i).zeros_mem B t0 m R d (share_nonneg _ s.pos' _) sum fun b m n j => scale _ _ _ ?_)
    simpa only [(good i b n).2, (mem_filter.1 m).2] using line _ (good i b n).1 b.2 j _ fun ξ => (near (pt i b) ⟨(good i b n).1, trivial⟩ ξ).1
  exact B.mono fun i B x m => Lin.Map.mem_preimage.2 ((s.B i).line.residueOrderPolys_mono le_rfl (fun j => scale _ _ _ (div_le_div_of_nonneg_right
    (Summable.tsum_le_tsum (fun _ => le' _) ((summable_profile _ (dualProfile ψ')).subtype _) ((summable_below e _ (f := (‖hat q.κ ·‖)) (by simp)).subtype _)) s.pos.le))
    ((s.B i).scalar_mem B t0 ((div_le_one s.pos').2 lt) m))

omit h c l in
theorem isCross (p : 0 < δ) (et : (∫ ξ, ‖hat q.κ ξ‖) + δ / 2 = t) (lt : t ≤ s.g.T.width) (z : 0 < r) (le : ∀ u, 2 * q.β u ≤ r)
    (low : ∀ u z, q.zeros.turn θ u z ≤ s.g.T.width / 4) : s.g.IsCross (s.space (s.rest q.ψ)) (s.mulFlat q.ψ) (s.jets (q.zeros.turn θ)) (s.jets (.flat q.ψ))
      (s.jets (q.cell.turn θ)) (s.jets (.flat q.β)) (2 * ‖hat q.κ ·‖) (fun ξ => (hat q.κ ξ * conj (hat q.ν ξ)).re / (2 * q.β.mass)) (2 * r) t δ := by
  have lψ : q.ψ.mass < s.T.width := w ▸ lt_add_of_pos_right _ q.β_pos
  have t0 : 0 ≤ t := by rw [← et]; positivity
  have B := s.eventually_balanced θ e (t := t) (by linarith)
  obtain ⟨f, F⟩ := Filter.skolem.1 ((B.and (s.sum_share_le lψ)).mono fun i h => (s.B i).exists_factors h.1 h.2)
  obtain ⟨g, F⟩ := Filter.skolem.1 F
  have comm := s.commute_scalar (s.common q)
  have side χ (ν : C(Addr n, ℂ)) (h : IsRipple χ q.β ν θ) (l : ∀ u, ‖ν u‖ ≤ q.β u) : s.g.IsSide (s.space (s.rest q.ψ)) (s.mulFlat q.ψ) (s.op f)
      (s.op fun i => scalarSq _ (s.common q i)) (s.jets χ) (2 * ‖hat q.κ ·‖) (fun ξ => (hat q.κ ξ * conj (hat ν ξ)).re / (2 * q.β.mass)) (2 * r) t δ := by
    have R := s.hasRank_plane (h.mass_eq.trans_lt (w ▸ lt_add_of_pos_left _ q.ψ_pos))
    have D := s.low_plane z fun u z => (h.le l u z).trans (le u)
    have A := s.eventually_apart θ (h.le l)
    rw [← s.space_eq R (o' := s.rest q.ψ) (by convert s.hasRank_rest lψ using 1; rw [one_sub_div s.pos.ne', h.mass_eq, w, Quad.width, add_sub_cancel_left])]
    refine ⟨s.isPoly (by positivity) (D.mono fun _ => And.left), s.mem_space (R.light.mono fun _ => Light.mul_jets), (comm _).mul_right (comm _),
      s.op fun i => lowSq _ (s.plane χ i) (s.rest q.ψ i 0), s.op fun i => mulSq _ (s.plane χ i) (flatSeries (s.Q i) (share (m.c i) s.T.width q.ψ)),
      s.op fun i => mulSq _ (s.plane χ i) (g i), _, s.isPoly (by positivity) (D.mono fun _ h => h.2.1 _), s.fibre_op fun _ => const_flatSeries,
      s.mem_space (R.light.mono fun _ => Light.mul_low), s.isUnit R (s.isPoly (by positivity) ((D.and F).mono fun _ h => h.1.2.2 _ fun k b => (h.2.2.2.1 k b).1))
        (F.mono fun _ h k b => (h.2.2.1 k b).2), ?_, ?_, ?_, s.isDiagonal θ e w h ν.continuous l p et lt⟩
    · exact s.isUnit R (s.isPoly t0 ((B.and A).mono fun i h => (s.B i).low_zeros h.1 h.2))
        (.of_forall fun _ k _ => by simpa only [zeroSeries, Polynomial.coeff_C_zero] using isSlopes_scalar (digits_killed k) _)
    · exact (s.op_mul ((R.light.and (s.sum_share_le lψ)).mono fun _ h => h.1.jets_flat (share_nonneg _ s.pos _) h.2)).trans (s.op_mul (.of_forall fun _ => rfl)).symm
    rw [← map_mul, ← map_mul]
    exact s.op_mul ((F.and (R.light.and A)).mono fun _ h => h.1.2.2.2 _ h.2.1 h.2.2)
  refine ⟨s.op f, _, s.isPoly t0 (F.mono fun _ => And.left), ⟨s.isPoly t0 (B.mono fun i => (s.B i).low_scalar), fun x m => ?_,
    s.injective (s.hasRank_rest lψ) (.of_forall fun i => ((s.B i).exists_scalar_inv (s.common q i)).elim fun a h =>
      ⟨mulSq _ (s.rest q.ψ i) 1 * a, by rw [mul_assoc, map_mul, h, RingHom.map_one, mul_one]⟩)⟩,
    (s.isPoly (by linarith [s.pos']) ((s.low_plane (by linarith [s.pos']) low).mono fun _ => And.left)).mono (by linarith),
    (s.op_mul (c := 0) (F.mono fun _ h => h.2.1)).trans (map_zero _), s.jets_mulFlat lψ, ?_, side _ q.ν (fun _ _ => rfl) q.norm_ν, ?_⟩
  · obtain ⟨y, -, rfl⟩ := Lin.Map.mem_image.1 m
    exact Lin.Map.mem_image.2 ⟨_, trivial, congr($((comm _).eq) y).symm⟩
  · rw [jets, graph_op]; exact s.on_lim fun _ => Board.on_op ..
  convert side (.flat q.β) 0 (fun _ _ => by simp) (by simp) using 2
  simp [hat]

end Setting
end
end Grand.Twisted
