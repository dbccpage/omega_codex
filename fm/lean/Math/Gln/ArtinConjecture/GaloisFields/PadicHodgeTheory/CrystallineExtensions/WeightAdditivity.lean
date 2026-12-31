import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.DeRhamFamilies.ImplicationsFamilyFibres
import Gln.Functoriality.SmallRank.PadicHodgeTheory.AdmissibleRepresentations.WittIdempotents
set_option autoImplicit false
open ArtinSoluble.P PadicHodge Filter Topology
open scoped Nat
namespace ArtinGaloisProofs.CrystallineDeRhamInclusion
noncomputable section
variable {p : ℕ} [Fact p.Prime]

abbrev QpLogApprox (x : Qp p) (n : ℕ) : Qp p := (x ^ (n !) - 1) / (n ! : Qp p)

theorem norm_natCast_Qp_eq_padic (k : ℕ) : ‖(k : Qp p)‖ = ‖(k : ℚ_[p])‖ := by
  rw [← map_natCast (algebraMap ℚ_[p] (Qp p)) k]
  exact norm_algebraMap' _ _
theorem norm_nat_ge {k : ℕ} (hk : k ≠ 0) : 1 / (k : ℝ) ≤ ‖(k : ℚ_[p])‖ := by
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p (Fact.out : p.Prime).ne_one
  have h1 : ‖(u : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.2
    (((Fact.out : p.Prime).coprime_iff_not_dvd).2 hu)
  push_cast
  rw [norm_mul, norm_pow, h1, mul_one, Padic.norm_p, inv_pow, one_div]
  refine inv_anti₀ (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _) ?_
  refine le_mul_of_one_le_right (by positivity) ?_
  have : 1 ≤ u := Nat.one_le_iff_ne_zero.2 fun h => hu (h ▸ dvd_zero p)
  exact_mod_cast this
theorem norm_fact_le (n : ℕ) : ‖((n ! : ℕ) : ℚ_[p])‖ ≤ ((p : ℝ)⁻¹) ^ (n / p) := by
  have h : p ^ (n / p) ∣ n ! := by
    refine dvd_trans ?_ (Nat.factorial_dvd_factorial (Nat.mul_div_le n p))
    rw [padicValNat_dvd_iff_le (Nat.factorial_ne_zero _), padicValNat_factorial_mul]
    omega
  obtain ⟨c, hc⟩ := h
  rw [hc]; push_cast
  rw [norm_mul, norm_pow, Padic.norm_p]
  exact mul_le_of_le_one_right (by positivity) (by simpa using Padic.norm_int_le_one (p := p) c)

theorem tendsto_norm_factorial_div_norm_succ₂ : Tendsto (fun n : ℕ => ‖(n ! : Qp p)‖ / ‖((n + 1 : ℕ) : Qp p)‖) atTop (𝓝 0) := by
  have hp := (Fact.out : p.Prime)
  have hm : Tendsto (fun n : ℕ => n / p) atTop atTop := Nat.tendsto_div_const_atTop hp.ne_zero
  have h1 : Tendsto (fun m : ℕ => ((m : ℝ) + 1) * ((p : ℝ)⁻¹) ^ m) atTop (𝓝 0) := by
    have r1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
    have a := tendsto_self_mul_const_pow_of_lt_one (by positivity) r1
    have b := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) r1
    simpa [add_mul] using a.add b
  refine squeeze_zero (fun n => by positivity) (fun n => ?_) (by simpa using (h1.comp hm).const_mul (p : ℝ))
  rw [norm_natCast_Qp_eq_padic, norm_natCast_Qp_eq_padic]
  have hn : ((n + 1 : ℕ) : ℝ) ≤ p * (((n / p : ℕ) : ℝ) + 1) := by
    have := Nat.lt_mul_div_succ n hp.pos
    exact_mod_cast this
  have hg := norm_nat_ge (p := p) (Nat.succ_ne_zero n)
  have h0 : (0 : ℝ) < 1 / ((n + 1 : ℕ) : ℝ) := by positivity
  refine (div_le_div_of_nonneg_left (norm_nonneg _) h0 hg).trans ?_
  rw [div_div_eq_mul_div, div_one, mul_comm]
  refine (mul_le_mul hn (norm_fact_le n) (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
  simp [mul_assoc]

theorem norm_one_add_pow_sub_one_sub_mul_le {y : Qp p} (hy : ‖y‖ ≤ 1) : ∀ N : ℕ, ‖(1 + y) ^ N - 1 - N * y‖ ≤ ‖y‖ ^ 2 := by
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have e : (1 + y) ^ (N + 1) - 1 - (N + 1 : ℕ) * y = ((1 + y) ^ N - 1 - N * y) * (1 + y) + N * y ^ 2 := by
      push_cast; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      refine (mul_le_mul ih ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le norm_one.le hy))
        (norm_nonneg _) (by positivity)).trans (le_of_eq (mul_one _))
    · rw [norm_mul, norm_pow, norm_natCast_Qp_eq_padic]
      exact mul_le_of_le_one_left (by positivity) (by simpa using Padic.norm_int_le_one (p := p) N)

theorem exists_radius_tendsto_QpLogApprox_plog : ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ ∀ x : Qp p, ‖x - 1‖ ≤ r →
    Tendsto (QpLogApprox x) atTop (𝓝 (padicLogarithm x)) ∧ ‖padicLogarithm x‖ ≤ ‖x - 1‖ := by
  obtain ⟨C, hC⟩ := (tendsto_norm_factorial_div_norm_succ₂ (p := p)).bddAbove_range
  refine ⟨min 1 (1 / (|C| + 1)), lt_min one_pos (by positivity), min_le_left _ _, fun x hx => ?_⟩
  have hr1 : ‖x - 1‖ ≤ 1 := hx.trans (min_le_left _ _)
  have hr2 : ‖x - 1‖ ≤ 1 / (|C| + 1) := hx.trans (min_le_right _ _)
  have hf : ∀ n, (0 : ℝ) < ‖(n ! : Qp p)‖ := fun n => norm_pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n))
  have hs : ∀ n, (0 : ℝ) < ‖((n + 1 : ℕ) : Qp p)‖ := fun n => norm_pos_iff.2 (Nat.cast_ne_zero.2 n.succ_ne_zero)
  have key : ∀ n, ‖x ^ (n !) - 1‖ ≤ ‖x - 1‖ * ‖(n ! : Qp p)‖ ∧ ‖QpLogApprox x (n + 1) - QpLogApprox x n‖ ≤
      ‖(n ! : Qp p)‖ / ‖((n + 1 : ℕ) : Qp p)‖ := by
    have sq : ∀ n, ‖x ^ (n !) - 1‖ ≤ ‖x - 1‖ * ‖(n ! : Qp p)‖ →
        ‖x ^ (n + 1)! - 1 - (n + 1 : ℕ) * (x ^ (n !) - 1)‖ ≤
          ‖x - 1‖ * ‖(n ! : Qp p)‖ * (‖x - 1‖ * ‖(n ! : Qp p)‖) := fun n h => by
      have le1 : ‖x ^ (n !) - 1‖ ≤ 1 := h.trans (mul_le_one₀ hr1 (norm_nonneg _)
        (by rw [norm_natCast_Qp_eq_padic]; simpa using Padic.norm_int_le_one (p := p) (n !)))
      have e : x ^ (n + 1)! = (1 + (x ^ (n !) - 1)) ^ (n + 1) := by
        rw [add_sub_cancel, ← pow_mul, Nat.factorial_succ, mul_comm]
      rw [e]
      refine (norm_one_add_pow_sub_one_sub_mul_le le1 _).trans ?_
      rw [pow_two]
      gcongr
    have small : ∀ n, ‖x - 1‖ * ‖(n ! : Qp p)‖ ≤ ‖((n + 1 : ℕ) : Qp p)‖ := fun n => by
      have := (hC ⟨n, rfl⟩).trans (le_abs_self C)
      rw [div_le_iff₀ (hs n)] at this
      calc _ ≤ 1 / (|C| + 1) * (|C| * ‖((n + 1 : ℕ) : Qp p)‖) := mul_le_mul hr2 this (norm_nonneg _) (by positivity)
        _ ≤ 1 * ‖((n + 1 : ℕ) : Qp p)‖ := by
            rw [← mul_assoc]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
        _ = _ := one_mul _
    intro n
    have first : ‖x ^ (n !) - 1‖ ≤ ‖x - 1‖ * ‖(n ! : Qp p)‖ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [← sub_add_cancel (x ^ (n + 1)! - 1) ((n + 1 : ℕ) * (x ^ (n !) - 1))]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · refine (sq n ih).trans ?_
          rw [Nat.factorial_succ, Nat.cast_mul, norm_mul, mul_assoc, mul_comm ‖((n + 1 : ℕ) : Qp p)‖]
          gcongr
          exact small n
        · rw [norm_mul, Nat.factorial_succ, Nat.cast_mul, norm_mul]
          calc _ ≤ ‖((n + 1 : ℕ) : Qp p)‖ * (‖x - 1‖ * ‖(n ! : Qp p)‖) := by gcongr
            _ = _ := by ring
    refine ⟨first, ?_⟩
    have h0 : (n ! : Qp p) ≠ 0 := norm_pos_iff.1 (hf n)
    have h1 : ((n + 1 : ℕ) : Qp p) ≠ 0 := norm_pos_iff.1 (hs n)
    have e : QpLogApprox x (n + 1) - QpLogApprox x n =
        (x ^ (n + 1)! - 1 - (n + 1 : ℕ) * (x ^ (n !) - 1)) / ((n + 1 : ℕ) * (n ! : Qp p)) := by
      simp only [QpLogApprox]
      rw [Nat.factorial_succ, Nat.cast_mul]
      field_simp
    rw [e, norm_div, norm_mul]
    refine (div_le_div_of_nonneg_right (sq n first) (by positivity)).trans ?_
    calc _ = ‖x - 1‖ * ‖x - 1‖ * (‖(n ! : Qp p)‖ / ‖((n + 1 : ℕ) : Qp p)‖) := by
          field_simp
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (mul_le_one₀ hr1 (norm_nonneg _) hr1)
  let K : IntermediateField ℚ_[p] (Qp p) := IntermediateField.adjoin ℚ_[p] {x}
  have : FiniteDimensional ℚ_[p] K := IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have : CompleteSpace K := FiniteDimensional.complete ℚ_[p] K
  have hmem : ∀ n, QpLogApprox x n ∈ K := fun n =>
    div_mem (sub_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ x) _) (one_mem _)) (natCast_mem _ _)
  have hcl : IsComplete (K : Set (Qp p)) := completeSpace_coe_iff_isComplete.1 this
  have hcau : CauchySeq (QpLogApprox x) := NonarchimedeanAddGroup.cauchySeq_of_tendsto_sub_nhds_zero
    (squeeze_zero_norm (fun n => (key n).2) tendsto_norm_factorial_div_norm_succ₂)
  obtain ⟨L, -, hL⟩ := cauchySeq_tendsto_of_isComplete hcl hmem hcau
  have hp : padicLogarithm x = L := hL.limUnder_eq
  refine ⟨hp.symm ▸ hL, hp.symm ▸ le_of_tendsto' hL.norm fun n => ?_⟩
  rw [norm_div, div_le_iff₀ (hf n)]
  exact (key n).1

theorem fact_tend : Tendsto (fun n : ℕ => (n ! : Qp p)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) (tendsto_norm_factorial_div_norm_succ₂ (p := p))
  rw [le_div_iff₀ (norm_pos_iff.2 (Nat.cast_ne_zero.2 n.succ_ne_zero))]
  exact mul_le_of_le_one_right (norm_nonneg _) (by rw [norm_natCast_Qp_eq_padic]; simpa using Padic.norm_int_le_one (p := p) (n + 1))

theorem exists_disc_plog_mul_eq_add : ∃ r : ℝ, 0 < r ∧ ∀ x y : Qp p, ‖x - 1‖ ≤ r → ‖y - 1‖ ≤ r →
    padicLogarithm (x * y) = padicLogarithm x + padicLogarithm y ∧ ‖padicLogarithm x‖ ≤ ‖x - 1‖ ∧ ‖x * y - 1‖ ≤ r := by
  obtain ⟨r, r0, r1, h⟩ := exists_radius_tendsto_QpLogApprox_plog (p := p)
  refine ⟨r, r0, fun x y hx hy => ?_⟩
  have hxy : ‖x * y - 1‖ ≤ r := by
    rw [show x * y - 1 = (x - 1) * y + (y - 1) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hy)
    rw [norm_mul]
    refine (mul_le_mul hx ?_ (norm_nonneg _) r0.le).trans (mul_one r).le
    rw [← sub_add_cancel y 1]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (hy.trans r1) norm_one.le)
  refine ⟨tendsto_nhds_unique (h _ hxy).1 ?_, (h x hx).2, hxy⟩
  have hl := ((h x hx).1.add (h y hy).1).add (fact_tend.mul ((h x hx).1.mul (h y hy).1))
  rw [zero_mul, add_zero] at hl
  refine hl.congr fun n => ?_
  have h0 : (n ! : Qp p) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero n)
  simp only [QpLogApprox]
  rw [mul_pow]
  field_simp
  ring

theorem logEps_eq : ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ ∀ g ∈ V,
    algebraMap ℚ_[p] (Qp p) (logEps g) = padicLogarithm (epsL g : Qp p) := by
  obtain ⟨r, r0, -, h⟩ := exists_radius_tendsto_QpLogApprox_plog (p := p)
  have hc := PadicHodge.W.cont_eps (p := p) 1
  have ho : {g : Γ p | ‖((epsL g : (Qp p)ˣ) : Qp p) - 1‖ < r} ∈ 𝓝 (1 : Γ p) := by
    refine (isOpen_lt ((hc.congr fun g => by simp).sub continuous_const).norm continuous_const).mem_nhds ?_
    simp [PadicHodge.cyclotomicCharacter_map_one, r0]
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_interior (mem_interior_iff_mem_nhds.2 ho)
  refine ⟨V.toSubgroup, V.isOpen', fun g hg => ?_⟩
  have hlt : ‖(epsL g : Qp p) - 1‖ < r := (interior_subset (hV hg) : g ∈ {g : Γ p | ‖(epsL g : Qp p) - 1‖ < r})
  have hg' := (h _ hlt.le).1
  obtain ⟨x, hx⟩ : ∃ x : ℚ_[p], x = ((cyclotomicCharacter (Qp p) p g.toRingEquiv : ℤ_[p]ˣ) : ℤ_[p]) := ⟨_, rfl⟩
  have e : (epsL g : Qp p) = algebraMap ℚ_[p] (Qp p) x := by
    rw [hx]; rfl
  rw [e] at hg' ⊢
  have hq : ∀ n, QpLogApprox (algebraMap ℚ_[p] (Qp p) x) n = algebraMap ℚ_[p] (Qp p) ((x ^ (n !) - 1) / (n ! : ℚ_[p])) :=
    fun n => by simp [QpLogApprox]
  have hi := (algebraMap_isometry ℚ_[p] (Qp p))
  have hcau : CauchySeq fun n : ℕ => (x ^ (n !) - 1) / (n ! : ℚ_[p]) :=
    hi.isUniformInducing.cauchy_map_iff.1 (by
      have := hg'.cauchySeq
      rw [funext hq] at this
      exact this)
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcau
  have hl : logEps g = L := by
    rw [logEps, ← hx]; exact hL.limUnder_eq
  rw [hl]
  exact tendsto_nhds_unique ((hi.continuous.tendsto L).comp hL |>.congr fun n => (hq n).symm) hg'

theorem log_exists_isOpen_subgroup_norm_sub_one_le {H : Subgroup (Γ p)} {η : Γ p → (Qp p)ˣ} (ho : IsOpen (H : Set (Γ p))) (h : IsChar H η)
    {r : ℝ} (r0 : 0 < r) : ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ V ≤ H ∧ ∀ g ∈ V, ‖(η g : Qp p) - 1‖ ≤ r := by
  have h1 : η 1 = 1 := by simpa using h.1 1 H.one_mem 1 H.one_mem
  have hc : ContinuousAt (fun g => (η g : Qp p)) 1 := h.2.continuousAt (ho.mem_nhds H.one_mem)
  have hn : {g | g ∈ H ∧ ‖(η g : Qp p) - 1‖ < r} ∈ 𝓝 (1 : Γ p) := by
    refine inter_mem (ho.mem_nhds H.one_mem) ?_
    exact ((hc.sub continuousAt_const).norm).preimage_mem_nhds (isOpen_Iio.mem_nhds (by simp [h1, r0]))
  obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    isOpen_interior (mem_interior_iff_mem_nhds.2 hn)
  exact ⟨V.toSubgroup, V.isOpen', fun g hg => (interior_subset (hV hg)).1, fun g hg => (interior_subset (hV hg)).2.le⟩

theorem log_hom {H : Subgroup (Γ p)} {η : Γ p → (Qp p)ˣ} (ho : IsOpen (H : Set (Γ p))) (h : IsChar H η) :
    ∃ V : Subgroup (Γ p), IsOpen (V : Set (Γ p)) ∧ V ≤ H ∧ IsHom V (fun g => padicLogarithm (η g : Qp p)) := by
  obtain ⟨r, r0, hr⟩ := exists_disc_plog_mul_eq_add (p := p)
  obtain ⟨V, vo, vH, hV⟩ := log_exists_isOpen_subgroup_norm_sub_one_le ho h r0
  have add : ∀ a ∈ V, ∀ b ∈ V, padicLogarithm (η (a * b) : Qp p) = padicLogarithm (η a : Qp p) + padicLogarithm (η b : Qp p) := fun a ha b hb => by
    rw [h.1 a (vH ha) b (vH hb), Units.val_mul]; exact (hr _ _ (hV a ha) (hV b hb)).1
  refine ⟨V, vo, vH, add, fun g hg => ?_⟩
  have hd : ContinuousWithinAt (fun x => ‖((η g)⁻¹ : Qp p) * (η x : Qp p) - 1‖) V g :=
    (((h.2 g (vH hg)).mono vH).const_smul ((η g)⁻¹ : Qp p) |>.sub continuousWithinAt_const).norm
  have hd0 : Tendsto (fun x => ‖((η g)⁻¹ : Qp p) * (η x : Qp p) - 1‖) (𝓝[(V : Set (Γ p))] g) (𝓝 0) := by
    simpa using hd.tendsto
  refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hd0)
  filter_upwards [self_mem_nhdsWithin] with x hx
  have m : g⁻¹ * x ∈ V := V.mul_mem (V.inv_mem hg) hx
  have e := add g hg _ m
  have e' := h.1 g (vH hg) _ (vH m)
  rw [mul_inv_cancel_left] at e e'
  rw [e, add_sub_cancel_left, e', Units.val_mul, ← mul_assoc, inv_mul_cancel₀ (η g).ne_zero, one_mul]
  exact (hr _ _ (hV _ m) (hV _ m)).2.1

theorem char_eps {H : Subgroup (Γ p)} {η : Γ p → (Qp p)ˣ} (h : IsChar H η) (v : ℤ) :
    IsChar H (fun g => η g * epsL g ^ v) :=
  ⟨fun a ha b hb => by simp only [h.1 a ha b hb, PadicHodge.cyclotomicCharacter_map_mul]; rw [mul_zpow]; exact mul_mul_mul_comm _ _ _ _,
    (h.2.mul (PadicHodge.W.cont_eps v).continuousOn).congr fun g _ => by simp⟩

theorem wt_add (hT2 : ArtinGalois.TateSenFontaineInputs.TateWeightUnique (p := p)) {H : Subgroup (Γ p)} {η : Γ p → (Qp p)ˣ}
    (ho : IsOpen (H : Set (Γ p))) (h : IsChar H η) (v : ℤ) (s : Γ p) :
    wt (fun g => η g * epsL g ^ v) s = wt η s + v := by
  obtain ⟨r, r0, hr⟩ := exists_disc_plog_mul_eq_add (p := p)
  obtain ⟨V, vo, -, hV⟩ := log_hom ho h
  obtain ⟨V', vo', -, hV'⟩ := log_hom ho (char_eps h v)
  obtain ⟨a, ha, -⟩ := hT2 V _ vo hV s
  obtain ⟨a', ha', hu'⟩ := hT2 V' _ vo' hV' s
  have e1 : HasWt (fun g => padicLogarithm (η g : Qp p)) s (wt η s) := Classical.epsilon_spec ⟨a, ha⟩
  have e2 : HasWt _ s (wt (fun g => η g * epsL g ^ v) s) := Classical.epsilon_spec ⟨a', ha'⟩
  suffices HasWt (fun g => padicLogarithm ((η g * epsL g ^ v : (Qp p)ˣ) : Qp p)) s (wt η s + v) by
    rw [hu' _ e2, hu' _ this]
  obtain ⟨β, hβ⟩ := e1
  obtain ⟨W, wo, hW⟩ := logEps_eq (p := p)
  obtain ⟨A, ao, -, hA⟩ := log_exists_isOpen_subgroup_norm_sub_one_le ho h r0
  obtain ⟨B, bo, -, hB⟩ := log_exists_isOpen_subgroup_norm_sub_one_le (H := (⊤ : Subgroup (Γ p))) (η := fun g => epsL g) (by simp) ⟨fun a _ b _ => PadicHodge.cyclotomicCharacter_map_mul a b,
    ((PadicHodge.W.cont_eps 1).congr fun g => by simp).continuousOn⟩ r0
  refine ⟨β, ?_⟩
  filter_upwards [hβ, wo.mem_nhds W.one_mem, ao.mem_nhds A.one_mem, bo.mem_nhds B.one_mem] with g h1 h2 h3 h4
  have key : padicLogarithm ((η g * epsL g ^ v : (Qp p)ˣ) : Qp p) = padicLogarithm (η g : Qp p) + v • padicLogarithm (epsL g : Qp p) := by
    have one : ‖(1 : Qp p) - 1‖ ≤ r := by simpa using r0.le
    have p1 : padicLogarithm (1 : Qp p) = 0 := by simpa using (hr 1 1 one one).1
    have hn : ∀ n : ℤ, ‖((epsL g ^ n : (Qp p)ˣ) : Qp p) - 1‖ ≤ r ∧
        padicLogarithm ((epsL g ^ n : (Qp p)ˣ) : Qp p) = n • padicLogarithm (epsL g : Qp p) := by
      have hi : ‖((epsL g⁻¹ : (Qp p)ˣ) : Qp p) - 1‖ ≤ r := hB _ (B.inv_mem h4)
      have ei : epsL g⁻¹ = (epsL g)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [← PadicHodge.cyclotomicCharacter_map_mul, inv_mul_cancel, PadicHodge.cyclotomicCharacter_map_one])
      rw [ei] at hi
      intro n
      induction n using Int.induction_on with
      | zero => simp [p1, r0.le]
      | succ n ih =>
        obtain ⟨e, -, c⟩ := hr _ _ ih.1 (hB g h4)
        rw [zpow_add_one, Units.val_mul]
        exact ⟨c, by rw [e, ih.2, add_smul, one_smul]⟩
      | pred n ih =>
        obtain ⟨e, -, c⟩ := hr _ _ ih.1 hi
        have ev : padicLogarithm (((epsL g)⁻¹ : (Qp p)ˣ) : Qp p) = -padicLogarithm (epsL g : Qp p) := by
          have := (hr _ _ (hB g h4) hi).1
          rw [← Units.val_mul, mul_inv_cancel, Units.val_one, p1] at this
          linear_combination -this
        rw [zpow_sub_one, Units.val_mul]
        exact ⟨c, by rw [e, ih.2, ev, sub_smul, one_smul, sub_eq_add_neg]⟩
    rw [Units.val_mul, (hr _ _ (hA g h3) (hn v).1).1, (hn v).2]
  rw [key, ← hW g h2]
  rw [show padicLogarithm (η g : Qp p) + v • algebraMap ℚ_[p] (Qp p) (logEps g) - logEps g • (wt η s + (v : Qp p)) =
    padicLogarithm (η g : Qp p) - logEps g • wt η s by rw [zsmul_eq_mul, Algebra.smul_def, Algebra.smul_def]; ring]
  exact h1

theorem fix_char {H : Subgroup (Γ p)} {η : Γ p → (Qp p)ˣ} (ho : IsOpen (H : Set (Γ p))) (h : IsChar H η) :
    ∃ U : Subgroup (Γ p), IsOpen (U : Set (Γ p)) ∧ ∀ g ∈ U, ∀ u ∈ H, g (η u : Qp p) = η u := by
  obtain ⟨ρ, hρ⟩ : ∃ ρ : LRep p 1, ∀ g i j, (ρ g).val i j = (η g : Qp p) :=
    ⟨fun g => ⟨Matrix.of fun _ _ => (η g : Qp p), Matrix.of fun _ _ => ((η g)⁻¹ : (Qp p)ˣ).val,
      by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j], by ext i j; simp [Matrix.mul_apply, Matrix.one_apply, Subsingleton.elim i j]⟩,
      fun _ _ _ => rfl⟩
  have h2 : ∀ a ∈ H, ∀ b ∈ H, ρ (a * b) = ρ a * ρ b := fun a ha b hb =>
    Units.ext (Matrix.ext fun i j => by simp [Matrix.mul_apply, hρ, h.1 a ha b hb])
  have h3 : ContinuousOn (fun g => (ρ g).val) H :=
    continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => h.2.congr fun g _ => hρ g i j
  obtain ⟨U, uo, hU⟩ := PadicHodge.W.fix_fld (H := H) (ρ := ρ) ⟨ho, h2, h3⟩
  exact ⟨U, uo, fun g hg u hu => by simpa [hρ] using congrFun (congrFun (hU g hg u hu) 0) 0⟩

end
end ArtinGaloisProofs.CrystallineDeRhamInclusion
