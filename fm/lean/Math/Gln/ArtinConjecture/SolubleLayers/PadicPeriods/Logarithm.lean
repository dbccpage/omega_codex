import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Polydisc
import Gln.Functoriality.SmallRank.ClassFieldTheory.LocallyAlgebraic.CharacterPeriods
noncomputable section
namespace ArtinSoluble.P
open Filter Topology ClassFieldsTheory.LA
open PadicHodge hiding io
open scoped Nat IntermediateField
variable {p : ℕ} [hp : Fact p.Prime] {x y : Qp p}

abbrev toPadicComplex₂ : Qp p →+* ℂ_[p] := algebraMap _ _

theorem norm_toCp_eq (x : Qp p) : ‖toPadicComplex₂ x‖ = ‖x‖ := UniformSpace.Completion.norm_coe x
theorem galois_toCp_comm (g : Γ p) (x : Qp p) : σC g (toPadicComplex₂ x) = toPadicComplex₂ (g x) := σC_coe g x
theorem exists_toCp_eq_of_eventually_fixed {c : ℂ_[p]} (h : ∀ᶠ g in 𝓝 1, σC g c = c) : ∃ a, toPadicComplex₂ a = c := alg_of h

theorem nr_iff : Nr (toPadicComplex₂ x) ↔ ‖x - 1‖ < ‖(p : Qp p)‖ := by
  rw [← norm_toCp_eq, ← norm_toCp_eq, map_sub, map_one, map_natCast]; rfl

theorem Log.norm_p_pos : 0 < ‖(p : Qp p)‖ := norm_pos_iff.2 (Nat.cast_ne_zero.2 hp.out.ne_zero)
theorem Log.norm_p_lt : ‖(p : Qp p)‖ < 1 := by rw [← norm_toCp_eq, map_natCast]; exact isAttractingFixedPoint_one_add_pow_sub_one.lt
open Log

theorem Log.norm_eq_one (h : ‖x - 1‖ < 1) : ‖x‖ = 1 := by
  simpa using norm_of_sub (x := x) (y := 1) (by simpa)

theorem exists_pow_near (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 < r) : ∃ n : ℕ, 0 < n ∧ ‖x ^ n - 1‖ < r := by
  have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) x)
  have := FiniteDimensional.proper ℚ_[p] ℚ_[p]⟮x⟯
  obtain ⟨a, -, u, hu, t⟩ := (isCompact_closedBall (0 : ℚ_[p]⟮x⟯) 1).tendsto_subseq
    (x := fun n => IntermediateField.AdjoinSimple.gen ℚ_[p] x ^ n) fun n =>
      mem_closedBall_zero_iff.2 (show ‖x ^ n‖ ≤ 1 by simp [hx])
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.1 t.cauchySeq r hr
  have h : dist (x ^ u (N + 1)) (x ^ u N) < r := hN (N + 1) N.le_succ
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt (hu N.lt_add_one)
  rw [dist_eq_norm, hk, add_assoc, pow_add, ← mul_sub_one, norm_mul, norm_pow, hx] at h
  exact ⟨k + 1, k.succ_pos, by simpa using h⟩

theorem Log.tendsto_factorial : Tendsto (fun n : ℕ => (n ! : Qp p)) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.2 fun r hr => ?_
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hr (norm_p_lt (p := p))
  refine ⟨p ^ k, fun n hn => ?_⟩
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (pow_pos hp.out.pos k) hn
  rw [dist_zero_right, hc, Nat.cast_mul, norm_mul, Nat.cast_pow, norm_pow]
  exact (mul_le_of_le_one_right (by positivity) (IsUltrametricDist.norm_natCast_le_one _ c)).trans_lt hk

theorem Log.spec {m : ℕ} (hm : 0 < m) (h : Nr (toPadicComplex₂ (x ^ m))) :
    Tendsto (fun n : ℕ => (x ^ (n !) - 1) / (n ! : Qp p)) atTop (𝓝 (padicLogarithm x)) ∧
      toPadicComplex₂ ((m : Qp p) * padicLogarithm x) = ClassFieldsTheory.LA.lg (toPadicComplex₂ (x ^ m)) := by
  obtain ⟨b, hb⟩ := exists_toCp_eq_of_eventually_fixed (c := ClassFieldsTheory.LA.lg (toPadicComplex₂ (x ^ m)))
    ((ev_fix (x ^ m)).mono fun g e => by rw [sigmaC_lg_eq_lg_sigmaC h, galois_toCp_comm, e])
  obtain ⟨a, rfl⟩ : ∃ a, m * a = b := ⟨b / m, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hm.ne')⟩
  suffices t : Tendsto (fun n : ℕ => (x ^ (n !) - 1) / (n ! : Qp p)) atTop (𝓝 a) by
    rw [show padicLogarithm x = a from t.limUnder_eq]; exact ⟨t, hb⟩
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm' (a := fun n => ‖(n ! : Qp p)‖ * (‖a‖ ^ 2 / ‖(p : ℂ_[p])‖)) ?_
    (by simpa using (tendsto_factorial (p := p)).norm.mul_const (‖a‖ ^ 2 / ‖(p : ℂ_[p])‖))
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨c, hc⟩ := Nat.dvd_factorial hm hn
  obtain ⟨nr, e⟩ := padicLog_zpow₃ h c
  rw [zpow_natCast, ← map_pow, ← pow_mul, ← hc] at nr e
  replace e : ClassFieldsTheory.LA.lg (toPadicComplex₂ (x ^ n !)) = toPadicComplex₂ ((n ! : Qp p) * a) := by
    rw [e, ← hb, hc]; simp only [map_mul, map_natCast]; push_cast; ring
  have s : ‖ClassFieldsTheory.LA.lg (toPadicComplex₂ (x ^ n !)) - _‖ ≤ _ := isAttractingFixedPoint_one_add_pow_sub_one.sub nr
  rw [← norm_padicLog₃ nr, e, ← map_one toPadicComplex₂, ← map_sub, ← map_sub, norm_toCp_eq, norm_toCp_eq, norm_sub_rev] at s
  have n0 : (n ! : Qp p) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  rw [div_sub' n0, norm_div, div_le_iff₀ (norm_pos_iff.2 n0)]
  exact s.trans_eq (by rw [norm_mul]; ring)

theorem tendsto_padicLogarithm (hx : ‖x‖ = 1) :
    Tendsto (fun n : ℕ => (x ^ (n !) - 1) / (n ! : Qp p)) atTop (𝓝 (padicLogarithm x)) :=
  let ⟨_, hm, h⟩ := exists_pow_near hx (norm_p_pos (p := p)); (Log.spec hm (nr_iff.2 h)).1

theorem toCp_padicLog_eq_lg (h : Nr (toPadicComplex₂ x)) : toPadicComplex₂ (padicLogarithm x) = ClassFieldsTheory.LA.lg (toPadicComplex₂ x) := by
  simpa only [pow_one, Nat.cast_one, one_mul] using (Log.spec (x := x) one_pos (by rwa [pow_one])).2

theorem norm_padicLogarithm (h : ‖x - 1‖ < ‖(p : Qp p)‖) : ‖padicLogarithm x‖ = ‖x - 1‖ := by
  rw [← norm_toCp_eq, toCp_padicLog_eq_lg (nr_iff.2 h), norm_padicLog₃ (nr_iff.2 h), ← norm_toCp_eq (x - 1), map_sub, map_one]

theorem padicLogarithm_mul₂ (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : padicLogarithm (x * y) = padicLogarithm x + padicLogarithm y := by
  have a := tendsto_padicLogarithm hx
  have b := tendsto_padicLogarithm hy
  refine (Tendsto.limUnder_eq (((a.add b).add ((a.mul b).mul tendsto_factorial)).congr fun n => ?_)).trans
    (by simp)
  have n0 : (n ! : Qp p) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  field_simp; ring

@[simp] theorem padicLogarithm_one₂ : padicLogarithm (1 : Qp p) = 0 := by simpa using padicLogarithm_mul₂ (p := p) norm_one norm_one

theorem plog_inv (hx : ‖x‖ = 1) : padicLogarithm x⁻¹ = -padicLogarithm x := by
  rw [eq_neg_iff_add_eq_zero, ← padicLogarithm_mul₂ (by simp [hx]) hx,
    inv_mul_cancel₀ (by rintro rfl; simp at hx), padicLogarithm_one₂]

theorem padicLogarithm_div (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) : padicLogarithm (x / y) = padicLogarithm x - padicLogarithm y := by
  rw [div_eq_mul_inv, padicLogarithm_mul₂ hx (by simp [hy]), plog_inv hy, sub_eq_add_neg]

theorem plog_pow (hx : ‖x‖ = 1) (n : ℕ) : padicLogarithm (x ^ n) = n * padicLogarithm x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, padicLogarithm_mul₂ (by simp [hx]) hx, ih]; push_cast; ring

theorem padicLogarithm_zpow (hx : ‖x‖ = 1) (n : ℤ) : padicLogarithm (x ^ n) = n * padicLogarithm x := by
  obtain ⟨n, rfl | rfl⟩ := n.eq_nat_or_neg <;> simp [plog_pow, plog_inv, hx]

theorem padicLogarithm_galois (hx : ‖x‖ = 1) (g : Γ p) : padicLogarithm (g x) = g (padicLogarithm x) :=
  Tendsto.limUnder_eq ((((isometry_gal g).continuous.tendsto _).comp (tendsto_padicLogarithm hx)).congr fun n => by simp)

theorem padicLog_algebraMap {a : ℚ_[p]} (ha : ‖a‖ = 1) :
    padicLogarithm (algebraMap _ (Qp p) a) = algebraMap _ _ (padicLogarithm a) := by
  have c := (algebraMap_isometry ℚ_[p] (Qp p)).isClosedEmbedding
  have t := (tendsto_padicLogarithm ((norm_algebraMap' (Qp p) a).trans ha)).congr
    (f₂ := algebraMap _ _ ∘ fun n : ℕ => (a ^ (n !) - 1) / (n ! : ℚ_[p])) fun n => by simp
  obtain ⟨b, hb⟩ := c.isClosed_range.mem_of_tendsto t (.of_forall fun _ => ⟨_, rfl⟩)
  rw [← hb] at t ⊢
  exact congrArg _ (c.tendsto_nhds_iff.2 t).limUnder_eq.symm

theorem eq_one_of_padicLog_eq_zero (h : ‖x - 1‖ < ‖(p : Qp p)‖) (e : padicLogarithm x = 0) : x = 1 := by
  rw [← sub_eq_zero, ← norm_eq_zero, ← norm_padicLogarithm h, e, norm_zero]

theorem padicLogarithm_eq_zero_iff (hx : ‖x‖ = 1) : padicLogarithm x = 0 ↔ IsOfFinOrder x := by
  rw [isOfFinOrder_iff_pow_eq_one]
  refine ⟨fun e => ?_, fun ⟨n, hn, e⟩ => by simpa [e, hn.ne'] using plog_pow hx n⟩
  obtain ⟨m, hm, h⟩ := exists_pow_near hx (norm_p_pos (p := p))
  exact ⟨m, hm, eq_one_of_padicLog_eq_zero h (by simp [plog_pow hx, e])⟩

theorem continuousAt_padicLogarithm (hx : ‖x‖ = 1) : ContinuousAt padicLogarithm x := by
  refine tendsto_iff_norm_sub_tendsto_zero.2 ((tendsto_norm_sub_self x).congr' ?_)
  filter_upwards [eventually_norm_sub_lt x (norm_p_pos (p := p))] with y h
  have e : ‖y / x - 1‖ = ‖y - x‖ := by rw [div_sub_one (by rintro rfl; simp at hx), norm_div, hx, div_one]
  rw [← padicLogarithm_div ((norm_of_sub (h.trans (hx ▸ norm_p_lt))).trans hx) hx, norm_padicLogarithm (e ▸ h), e]

theorem Log.near_of_pow {k : ℕ} (h : ‖x ^ p ^ k - 1‖ < 1) : ‖x - 1‖ < 1 := by
  have k0 := pow_ne_zero k hp.out.ne_zero
  have hx : ‖x‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) k0).1 (by rw [← norm_pow, norm_eq_one h])
  obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp.out
    (⟨x, hx.le⟩ - 1 : (NormedField.valuation (K := Qp p)).integer) 1 k
  obtain ⟨s, hs, e⟩ : ∃ s : Qp p, ‖s‖ ≤ 1 ∧ (x - 1) ^ p ^ k = x ^ p ^ k - 1 + p * s :=
    ⟨_, (-((⟨x, hx.le⟩ - 1) * r)).2, by
      have := congrArg Subtype.val hr
      push_cast at this ⊢
      rw [sub_add_cancel, one_pow] at this
      linear_combination -this⟩
  rw [← pow_lt_one_iff_of_nonneg (norm_nonneg _) k0, ← norm_pow, e]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt h ?_)
  rw [norm_mul]; exact (mul_le_of_le_one_right (norm_nonneg _) hs).trans_lt norm_p_lt

theorem exists_padicLogarithm_eq₂ (a : Qp p) : ∃ x : Qp p, ‖x - 1‖ < 1 ∧ padicLogarithm x = a := by
  obtain ⟨k, hk⟩ := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one (isAttractingFixedPoint_one_add_pow_sub_one (p := p)).lt).mul_const
    (toPadicComplex₂ a)).norm.eventually_lt_const (u := ‖(p : ℂ_[p])‖) (by rw [zero_mul, norm_zero]; exact ClassFieldsTheory.LA.p_pos)).exists
  rw [show (p : ℂ_[p]) ^ k * toPadicComplex₂ a = toPadicComplex₂ ((p : Qp p) ^ k * a) by rw [map_mul, map_pow, map_natCast]] at hk
  obtain ⟨u, nr, e⟩ := exists_padicLog_eq₂ hk
  obtain ⟨u, rfl⟩ := exists_toCp_eq_of_eventually_fixed (c := u) ((ev_fix ((p : Qp p) ^ k * a)).mono fun g h =>
    eq_of_padicLog_eq₂ (nr.σ g) nr (by rw [← sigmaC_lg_eq_lg_sigmaC nr, e, galois_toCp_comm, h]))
  obtain ⟨x, rfl⟩ := IsAlgClosed.exists_pow_nat_eq u (pow_pos hp.out.pos k)
  exact ⟨x, near_of_pow ((nr_iff.1 nr).trans norm_p_lt), by
    simpa [hp.out.ne_zero] using toPadicComplex₂.injective ((Log.spec (pow_pos hp.out.pos k) nr).2.trans e)⟩

section Compact
variable {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (χ : G →ₜ* (Qp p)ˣ)

theorem Log.norm_char (g : G) : ‖(χ g : Qp p)‖ = 1 := by
  obtain ⟨M, hM⟩ := (isCompact_range (Units.continuous_val.comp (map_continuous χ)).norm).bddAbove
  have le : ∀ g, ‖(χ g : Qp p)‖ ≤ 1 := fun g => not_lt.1 fun h =>
    let ⟨n, hn⟩ := pow_unbounded_of_one_lt M h; hn.not_ge (hM ⟨g ^ n, by simp⟩)
  exact (le g).antisymm ((inv_le_one₀ (by simp)).1 (by simpa using le g⁻¹))

theorem padicLog_char_mul (g h : G) : padicLogarithm (χ (g * h) : Qp p) = padicLogarithm (χ g : Qp p) + padicLogarithm (χ h : Qp p) := by
  rw [map_mul]; exact padicLogarithm_mul₂ (norm_char χ g) (norm_char χ h)

theorem continuous_padicLog_char₂ : Continuous fun g => padicLogarithm (χ g : Qp p) :=
  continuous_iff_continuousAt.2 fun g => (continuousAt_padicLogarithm (norm_char χ g)).comp
    (f := fun g => (χ g : Qp p)) (Units.continuous_val.comp (map_continuous χ)).continuousAt

theorem isOpen_ker_and_finite_order_of_padicLog [IsTopologicalGroup G] (h : ∀ g, padicLogarithm (χ g : Qp p) = 0) :
    IsOpen (χ.toMonoidHom.ker : Set G) ∧ ∃ n : ℕ, 0 < n ∧ ∀ g, χ g ^ n = 1 := by
  have o : IsOpen (χ.toMonoidHom.ker : Set G) := Subgroup.isOpen_of_mem_nhds _ (g := 1) <| by
    filter_upwards [((Units.continuous_val.comp (map_continuous χ)).tendsto' 1 1 (by simp)).eventually
      (eventually_norm_sub_lt 1 (norm_p_pos (p := p)))] with g hg
    exact Units.ext (eq_one_of_padicLog_eq_zero hg (h g))
  have := Subgroup.quotient_finite_of_isOpen _ o
  exact ⟨o, χ.toMonoidHom.ker.index, Nat.card_pos, fun g => by
    rw [← map_pow]; exact χ.toMonoidHom.ker.pow_index_mem g⟩

end Compact

variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem exists_chars_eq (u : σ → Qp p) (hu : ∀ i, ‖u i - 1‖ < 1) :
    ∃ χ : Chars p σ, ∀ i, χ (.ofAdd (Pi.single i 1)) = u i := by
  have one : ∀ r : Qp p, ‖r‖ < 1 → ∃ f : AddChar ℤ_[p] (Qp p), Continuous f ∧ f 1 = 1 + r := fun r hr => by
    have := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral (R := ℚ_[p]) r)
    have := FiniteDimensional.complete ℚ_[p] ℚ_[p]⟮r⟯
    have : IsBoundedSMul ℤ_[p] ℚ_[p]⟮r⟯ := .of_norm_smul_le fun a x => by
      rw [← algebraMap_smul ℚ_[p]]; exact norm_smul_le (a : ℚ_[p]) x
    have t := tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := IntermediateField.AdjoinSimple.gen ℚ_[p] r) hr
    exact ⟨(algebraMap ℚ_[p]⟮r⟯ (Qp p)).toMonoidHom.compAddChar (PadicInt.addChar_of_value_at_one _ t),
      continuous_subtype_val.comp (PadicInt.continuous_addChar_of_value_at_one t), by simp⟩
  choose f c e using fun i => one _ (hu i)
  let F : Multiplicative (σ → ℤ_[p]) →* Qp p := ⟨⟨fun g => ∏ i, f i (g.toAdd i), by simp⟩,
    by simp [AddChar.map_add_eq_mul, Finset.prod_mul_distrib]⟩
  refine ⟨⟨F.toHomUnits, Continuous.of_coeHom_comp (continuous_finsetProd _ fun i _ =>
    (c i).comp ((continuous_apply i).comp continuous_toAdd))⟩, fun i => ?_⟩
  exact (Fintype.prod_eq_single i fun j h => by simp [h]).trans (by simp [e])

theorem padicLog_char_eq_sum (χ : Chars p σ) (g : σ → ℤ_[p]) : padicLogarithm (χ (.ofAdd g) : Qp p) =
    ∑ i, algebraMap ℚ_[p] _ (g i) * padicLogarithm (χ (.ofAdd (Pi.single i 1)) : Qp p) := by
  let l : (σ → ℤ_[p]) →+ Qp p := .mk' (fun g => padicLogarithm (χ (.ofAdd g) : Qp p)) fun _ _ => padicLog_char_mul χ _ _
  change l g = ∑ i, _ * l _
  conv_lhs => rw [← Finset.univ_sum_single g, map_sum]
  refine Finset.sum_congr rfl fun i _ => PadicInt.denseRange_natCast.induction_on (g i)
    (isClosed_eq ((continuous_padicLog_char₂ χ).comp (continuous_ofAdd.comp (continuous_single (A := fun _ => ℤ_[p]) i)))
      (((continuous_algebraMap ℚ_[p] _).comp continuous_subtype_val).mul continuous_const)) fun n => ?_
  rw [PadicInt.coe_natCast, map_natCast, ← nsmul_eq_mul, ← map_nsmul, ← Pi.single_smul, nsmul_one]

theorem exists_char_padicLog_eq_sum (a : σ → Qp p) :
    ∃ χ : Chars p σ, ∀ g, padicLogarithm (χ (.ofAdd g) : Qp p) = ∑ i, algebraMap ℚ_[p] _ (g i) * a i := by
  choose u hu e using fun i => exists_padicLogarithm_eq₂ (a i)
  obtain ⟨χ, h⟩ := exists_chars_eq u hu
  exact ⟨χ, fun g => by rw [padicLog_char_eq_sum]; simp only [h, e]⟩

end ArtinSoluble.P
