import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.LocalFields.SelfDuality
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.LF
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] {Ψ Φ : K → ℂ_[p]}

variable (p) in
def ind (b : K) (r : ℝ) : K → ℂ_[p] := Set.indicator {a | ‖a - b‖ ≤ r} 1

theorem ind_apply (b : K) (r : ℝ) (a : K) : ind p b r a = if ‖a - b‖ ≤ r then 1 else 0 := by
  simp [ind, Set.indicator_apply]

theorem isSchwartz_zero : IsSchwartz (0 : K → ℂ_[p]) := ⟨.const 0, .zero⟩
theorem isSchwartz_add (h : IsSchwartz Ψ) (h' : IsSchwartz Φ) : IsSchwartz (Ψ + Φ) := ⟨h.1.add h'.1, h.2.add h'.2⟩
theorem isSchwartz_locallyConstant_mul (h : IsLocallyConstant Ψ) (h' : IsSchwartz Φ) : IsSchwartz (Ψ * Φ) := ⟨h.mul h'.1, h'.2.mul_left⟩
theorem isSchwartz_smul (c : ℂ_[p]) (h : IsSchwartz Ψ) : IsSchwartz (c • Ψ) := isSchwartz_locallyConstant_mul (.const c) h
theorem isSchwartz_comp_homeomorph (h : IsSchwartz Ψ) (e : K ≃ₜ K) : IsSchwartz (Ψ ∘ e) :=
  ⟨h.1.comp_continuous e.continuous, h.2.comp_homeomorph e⟩
theorem isSchwartz_dilate (h : IsSchwartz Ψ) {a : K} (ha : a ≠ 0) : IsSchwartz fun x => Ψ (a * x) :=
  isSchwartz_comp_homeomorph h (.mulLeft₀ a ha)

theorem isSchwartz_uniformly_locally_constant (h : IsSchwartz Ψ) : ∃ δ > 0, ∀ a b, ‖a - b‖ < δ → Ψ a = Ψ b := by
  obtain ⟨δ, h0, hδ⟩ := lebesgue_number_lemma_of_metric h.2 h.1.isOpen_fiber fun x _ => Set.mem_iUnion.2 ⟨Ψ x, rfl⟩
  have key (a b) (hab : ‖a - b‖ < δ) (hb : Ψ b ≠ 0) : Ψ a = Ψ b := by
    obtain ⟨c, hc⟩ := hδ b (subset_tsupport _ hb)
    exact (hc (mem_ball_iff_norm.2 hab)).trans (hc (Metric.mem_ball_self h0)).symm
  refine ⟨δ, h0, fun a b hab => ?_⟩
  have := key a b hab
  have := key b a (by rwa [norm_sub_rev])
  grind

variable [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]

theorem isSchwartz_indicator_ball (b : K) {r : ℝ} (hr : 0 < r) : IsSchwartz (ind p b r) := by
  have := ultra p K
  have := proper p K
  have e : {a | ‖a - b‖ ≤ r} = Metric.closedBall b r := by ext; exact mem_closedBall_iff_norm.symm
  rw [ind, e]
  exact ⟨(LocallyConstant.charFn ℂ_[p] (IsUltrametricDist.isClopen_closedBall b hr.ne')).2,
    .intro (isCompact_closedBall b r) fun _ h => Set.indicator_of_notMem h _⟩

theorem algChar_mul (k : Emb p K → ℤ) (a b : K) : algChar k (a * b) = algChar k a * algChar k b := by
  simp [algChar, mul_zpow, Finset.prod_mul_distrib]

theorem algChar_ne (k : Emb p K → ℤ) {a : K} (h : a ≠ 0) : algChar k a ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun τ _ => zpow_ne_zero _ ((map_ne_zero τ).2 h)

def smoothHom (χ : K →*₀ ℂ_[p]) (k : Emb p K → ℤ) : K →*₀ ℂ_[p] where
  toFun := smooth χ k
  map_zero' := by simp [smooth]
  map_one' := by simp [smooth, algChar]
  map_mul' a b := by simp only [smooth, algChar_mul, map_mul, div_mul_div_comm]

theorem smooth_eventually {χ : K →*₀ ℂ_[p]} {k : Emb p K → ℤ} (h : HasIntegerWeights χ k) {a : K} (ha : a ≠ 0) :
    ∀ᶠ x in 𝓝 a, smooth χ k x = smooth χ k a := by
  filter_upwards [((continuous_id.div_const a).tendsto' a 1 (div_self ha)).eventually h, eventually_ne_nhds ha] with x hx x0
  refine eq_of_div_eq_one ((map_div₀ (smoothHom χ k) x a).symm.trans ?_)
  exact (div_eq_one_iff_eq (algChar_ne k (div_ne_zero x0 ha))).2 hx

theorem isSchwartz_onUnits₂ {η : K → ℂ_[p]} (h : ∀ a ≠ 0, ∀ᶠ x in 𝓝 a, η x = η a) : IsSchwartz (onUnits η) := by
  have := ultra p K
  have := proper p K
  refine ⟨(IsLocallyConstant.iff_eventually_eq _).2 fun a => ?_,
    .intro (isCompact_sphere 0 1) fun a ha => if_neg (by simpa using ha)⟩
  by_cases ha : ‖a‖ = 1
  · filter_upwards [h a (by rintro rfl; simp at ha),
      (IsUltrametricDist.isOpen_sphere (0 : K) one_ne_zero).mem_nhds (mem_sphere_zero_iff_norm.2 ha)] with x hx x1
    simp [onUnits, ha, hx, mem_sphere_zero_iff_norm.1 x1]
  · filter_upwards [continuous_norm.continuousAt.eventually_ne ha] with x hx
    simp [onUnits, ha, hx]

theorem exists_sum (h : IsSchwartz Ψ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ s : Finset K,
    (s : Set K).Pairwise (r < ‖· - ·‖) ∧ Ψ = ∑ b ∈ s, Ψ b • ind p b r := by
  classical
  have := ultra p K
  obtain ⟨δ, h0, hδ⟩ := isSchwartz_uniformly_locally_constant h
  filter_upwards [Ioo_mem_nhdsGT h0] with r ⟨r0, hr⟩
  obtain ⟨t, -, ht⟩ := h.2.elim_nhds_subcover _ fun x _ => Metric.closedBall_mem_nhds x r0
  obtain ⟨s, hs, hst⟩ : ∃ s : Finset K, (s : Set K).Pairwise (r < ‖· - ·‖) ∧ ∀ a ∈ t, ∃ b ∈ s, ‖a - b‖ ≤ r := by
    clear ht
    induction t using Finset.induction with
    | empty => exact ⟨∅, by simp⟩
    | insert a t _ ih =>
      obtain ⟨s, hs, hst⟩ := ih
      by_cases! ha : ∃ b ∈ s, ‖a - b‖ ≤ r
      · exact ⟨s, hs, (Finset.forall_mem_insert ..).2 ⟨ha, hst⟩⟩
      refine ⟨insert a s, ?_, (Finset.forall_mem_insert ..).2 ⟨⟨a, by simp [r0.le]⟩, fun x hx =>
        (hst x hx).imp fun _ => .imp_left Finset.mem_insert_of_mem⟩⟩
      rw [Finset.coe_insert]
      exact hs.insert fun b hb _ => ⟨ha b hb, norm_sub_rev a b ▸ ha b hb⟩
  refine ⟨s, hs, funext fun a => ?_⟩
  simp only [Finset.sum_apply, Pi.smul_apply, ind_apply, smul_eq_mul, mul_boole]
  by_cases! ha : ∃ b ∈ s, ‖a - b‖ ≤ r
  · obtain ⟨b, hb, hab⟩ := ha
    rw [Finset.sum_eq_single_of_mem b hb, if_pos hab, hδ a b (hab.trans_lt hr)]
    exact fun c hc ne => if_neg fun hac => (hs hc hb ne).not_ge
      ((norm_sub_le_max c a b).trans (max_le (by rwa [norm_sub_rev]) hab))
  · rw [Finset.sum_eq_zero fun b hb => if_neg (ha b hb).not_ge]
    by_contra ne
    obtain ⟨c, hc, hac⟩ := Set.mem_iUnion₂.1 (ht (subset_tsupport _ ne))
    obtain ⟨b, hb, hcb⟩ := hst c hc
    exact (ha b hb).not_ge ((norm_sub_le_max a c b).trans (max_le (mem_closedBall_iff_norm.1 hac) hcb))

@[elab_as_elim] theorem isSchwartz_induction (U : Unif p K) {P : (K → ℂ_[p]) → Prop} (h : IsSchwartz Ψ)
    (ball : ∀ b (j : ℤ), P (ind p b (‖U.π‖ ^ j))) (add : ∀ Ψ Φ, P Ψ → P Φ → P (Ψ + Φ))
    (smul : ∀ (c : ℂ_[p]) Ψ, P Ψ → P (c • Ψ)) : P Ψ := by
  obtain ⟨j, s, -, hs⟩ :=
    ((tendsto_pow_atTop_nhdsWithin_zero_of_lt_one (norm_pos_iff.2 U.ne) U.lt).eventually (exists_sum h)).exists
  rw [hs]
  exact Finset.sum_induction _ P add (by simpa using smul 0 _ (ball 0 0)) fun b _ => smul _ _ (by simpa using ball b j)

variable (p K) in
theorem haar_spec : haar p K (Set.indicator {a | ‖a‖ ≤ 1} 1) = 1 ∧
    ∀ Ψ, IsSchwartz Ψ → ∀ b, haar p K (fun a => Ψ (a + b)) = haar p K Ψ := by
  classical
  have := ultra p K
  obtain ⟨U⟩ := nonempty_unif p K
  have t := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one U.lt).norm
  rw [norm_zero] at t
  let N : Submodule ℂ_[p] (K → ℂ_[p]) :=
    { carrier := {Ψ | ∀ᶠ j : ℕ in atTop, HasSum (fun x : K ⧸ B (U.π ^ j) => Ψ x.out) 0}
      zero_mem' := Eventually.of_forall fun _ => hasSum_zero
      add_mem' := fun h k => (Eventually.and h k).mono fun _ h => by simpa using h.1.add h.2
      smul_mem' := fun c _ h => Eventually.mono h fun _ h => by simpa using h.mul_left c }
  have key {Ψ : K → ℂ_[p]} (h : IsSchwartz Ψ) : ∀ᶠ j : ℕ in atTop, (∀ a : K, Ψ (a : K ⧸ B (U.π ^ j)).out = Ψ a) ∧
      ∃ s : Finset (K ⧸ B (U.π ^ j)), ∀ x ∉ s, Ψ x.out = 0 := by
    obtain ⟨δ, h0, hδ⟩ := isSchwartz_uniformly_locally_constant h
    filter_upwards [t.eventually_lt_const h0] with j hj
    obtain ⟨s, -, hs⟩ := h.2.elim_nhds_subcover _ fun x _ =>
      Metric.closedBall_mem_nhds x (norm_pos_iff.2 (pow_ne_zero j U.ne))
    refine ⟨fun a => hδ _ _ (lt_of_le_of_lt (mem_B.1 (QuotientAddGroup.eq_iff_sub_mem.1 (QuotientAddGroup.out_eq' _))) hj),
      s.image (↑), fun x => not_imp_comm.1 fun hx => ?_⟩
    obtain ⟨c, hc, hac⟩ := Set.mem_iUnion₂.1 (hs (subset_tsupport _ hx))
    exact Finset.mem_image.2 ⟨c, hc,
      (QuotientAddGroup.eq_iff_sub_mem.2 (mem_B.2 (mem_closedBall_iff_norm'.1 hac))).trans (QuotientAddGroup.out_eq' x)⟩
  have h1 : ind p (0 : K) 1 ∉ N := fun h => by
    obtain ⟨j, ⟨e, s, hs⟩, h⟩ := ((key (isSchwartz_indicator_ball 0 one_pos)).and h).exists
    have h := (hasSum_sum_of_ne_finset_zero hs).unique h
    have e : ind p 0 1 ((0 : K) : K ⧸ B (U.π ^ j)).out ≠ 0 := by rw [e]; simp [ind_apply]
    simp only [ind_apply, Finset.sum_boole, Nat.cast_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    exact e (by rw [ind_apply, if_neg (h (not_imp_comm.1 (hs _) e))])
  obtain ⟨I, I1, hI⟩ := N.exists_le_ker_of_notMem h1
  refine Classical.epsilon_spec (p := fun I : (K → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p] => I (Set.indicator {a | ‖a‖ ≤ 1} 1) = 1 ∧
    ∀ Ψ, IsSchwartz Ψ → ∀ b, I (fun a => Ψ (a + b)) = I Ψ)
    ⟨(I (ind p 0 1))⁻¹ • I, by simpa [ind] using inv_mul_cancel₀ I1, fun Ψ h b => congrArg ((I (ind p 0 1))⁻¹ * ·) ?_⟩
  refine LinearMap.sub_mem_ker_iff.1 (hI ((key h).mono fun j ⟨e, s, hs⟩ => ?_))
  have h1 : HasSum (fun x : K ⧸ B (U.π ^ j) => Ψ x.out) _ := hasSum_sum_of_ne_finset_zero hs
  have h2 := ((Equiv.addRight (b : K ⧸ B (U.π ^ j))).hasSum_iff.2 h1).sub h1
  rw [sub_self] at h2
  refine h2.congr_fun fun x => ?_
  rw [Pi.sub_apply, ← e (x.out + b), QuotientAddGroup.mk_add, QuotientAddGroup.out_eq']; rfl

theorem haar_add (h : IsSchwartz Ψ) (b : K) : haar p K (fun a => Ψ (a + b)) = haar p K Ψ := (haar_spec p K).2 Ψ h b

variable (U : Unif p K)

theorem rad_pos (j : ℤ) : 0 < ‖U.π‖ ^ j := zpow_pos (norm_pos_iff.2 U.ne) j

theorem q_ne : (p : ℂ_[p]) ^ U.f ≠ 0 := pow_ne_zero _ (p_ne p _)

theorem norm_le_succ {a : K} {j : ℤ} : ‖a‖ ≤ ‖U.π‖ ^ (j + 1) ↔ ‖a‖ < ‖U.π‖ ^ j := by
  rw [zpow_add_one₀ (norm_ne_zero_iff.2 U.ne), ← div_le_iff₀' (rad_pos U j), ← div_lt_one (rad_pos U j), ← norm_zpow,
    ← norm_div]
  exact ⟨fun h => h.trans_lt U.lt, U.max _⟩

theorem haar_ball (b : K) (j : ℤ) : haar p K (ind p b (‖U.π‖ ^ j)) = ((p : ℂ_[p]) ^ U.f) ^ (-j) := by
  have := ultra p K
  have h0 (b : K) (j : ℤ) : haar p K (ind p b (‖U.π‖ ^ j)) = haar p K (ind p 0 (‖U.π‖ ^ j)) := by
    rw [← haar_add (isSchwartz_indicator_ball b (rad_pos U j)) b]
    congr 1; ext; simp [ind_apply]
  have : Finite {t : K // t ^ p ^ U.f = t} :=
    Nat.finite_of_card_ne_zero (by rw [card_digits]; exact pow_ne_zero _ hp.out.ne_zero)
  have := Fintype.ofFinite {t : K // t ^ p ^ U.f = t}
  have h1 (j : ℤ) : haar p K (ind p 0 (‖U.π‖ ^ j)) = p ^ U.f * haar p K (ind p 0 (‖U.π‖ ^ (j + 1))) := by
    have : ind p (0 : K) (‖U.π‖ ^ j) = ∑ t : {t : K // t ^ p ^ U.f = t}, ind p (U.π ^ j * t) (‖U.π‖ ^ (j + 1)) := by
      ext a
      obtain ⟨a, rfl⟩ := mul_left_surjective₀ (zpow_ne_zero j U.ne) a
      simp only [Finset.sum_apply, ind_apply, norm_le_succ]
      simp only [sub_zero, ← mul_sub, norm_mul, norm_zpow, mul_le_iff_le_one_right (rad_pos U j),
        mul_lt_iff_lt_one_right (rad_pos U j)]
      split_ifs with ha
      · obtain ⟨t, ht, hu⟩ := existsUnique_digit U ha
        rw [Fintype.sum_eq_single ⟨t, ht.1⟩, if_pos ht.2]
        exact fun s ne => if_neg fun h => ne (Subtype.ext (hu s ⟨s.2, h⟩))
      · exact (Finset.sum_eq_zero fun t _ => if_neg fun h =>
          ha (norm_le_of_near (norm_digit U t.2) (by rwa [norm_sub_rev]))).symm
    rw [this, map_sum, Finset.sum_congr rfl fun _ _ => h0 _ _, Finset.sum_const, Finset.card_univ,
      Fintype.card_eq_nat_card, card_digits]
    simp
  rw [h0]
  induction j with
  | zero => simpa [ind] using (haar_spec p K).1
  | succ j ih =>
    refine mul_left_cancel₀ (q_ne U) ?_
    rw [← h1, ih, ← zpow_one_add₀ (q_ne U)]; congr 1; ring
  | pred j ih => rw [h1, sub_add_cancel, ih, ← zpow_one_add₀ (q_ne U)]; congr 1; ring

theorem haar_affine (h : IsSchwartz Ψ) {c : K} {j : ℤ} (hc : ‖c‖ = ‖U.π‖ ^ j) (b : K) :
    haar p K (fun a => Ψ (c * a + b)) = ((p : ℂ_[p]) ^ U.f) ^ j * haar p K Ψ := by
  have c0 : c ≠ 0 := norm_pos_iff.1 (hc ▸ rad_pos U j)
  refine isSchwartz_induction U h (fun d i => ?_) (fun Ψ Φ h k => ?_) fun r Ψ h => ?_
  · have : (fun a => ind p d (‖U.π‖ ^ i) (c * a + b)) = ind p ((d - b) / c) (‖U.π‖ ^ (i - j)) := by
      ext a
      have : c * a + b - d = (a - (d - b) / c) * c := by field_simp; ring
      simp only [ind_apply, this, norm_mul, hc, zpow_sub₀ (norm_ne_zero_iff.2 U.ne), le_div_iff₀ (rad_pos U j)]
    rw [this, haar_ball, haar_ball, ← zpow_add₀ (q_ne U)]; congr 1; ring
  · rw [map_add, mul_add, ← h, ← k, ← map_add]; rfl
  · rw [map_smul, mul_smul_comm, ← h, ← map_smul]; rfl

variable (z : P.Roots p)

theorem fourier_add (Ψ Φ : K → ℂ_[p]) : fourier z (Ψ + Φ) = fourier z Ψ + fourier z Φ := by
  ext y; simp only [fourier, Pi.add_apply, add_mul, ← map_add]; rfl

theorem fourier_smul (c : ℂ_[p]) (Ψ : K → ℂ_[p]) : fourier z (c • Ψ) = c • fourier z Ψ := by
  ext y; simp only [fourier, Pi.smul_apply, smul_mul_assoc, ← map_smul]; rfl

theorem fourier_ball (b : K) (j : ℤ) : fourier z (ind p b (‖U.π‖ ^ j)) =
    Set.indicator {y | ∀ a : K, ‖a‖ ≤ ‖U.π‖ ^ j → psi z (a * y) = 1} fun y => ((p : ℂ_[p]) ^ U.f) ^ (-j) * psi z (-(b * y)) := by
  classical
  have := ultra p K
  ext y
  rw [Set.indicator_apply]
  split_ifs with h
  · rw [← haar_ball U b, mul_comm, ← smul_eq_mul, ← map_smul, fourier]
    congr 1; ext x
    simp only [Pi.smul_apply, ind_apply]
    split_ifs with hx
    · rw [show -(b * y) = (x - b) * y + -(x * y) by ring, psi_add, h _ hx]; simp
    · simp
  · refine not_imp_comm.1 (fun h0 a ha => mul_right_cancel₀ h0 ?_) h
    have hs : IsSchwartz fun x => ind p b (‖U.π‖ ^ j) x * psi z (-(x * y)) := by
      simp only [mul_comm (ind ..)]
      exact isSchwartz_locallyConstant_mul ((isLocallyConstant_psi z).comp_continuous (f := fun x => -(x * y)) (by fun_prop)) (isSchwartz_indicator_ball b (rad_pos U j))
    rw [one_mul, fourier]
    nth_rw 1 [← haar_add hs a]
    rw [← smul_eq_mul, ← map_smul]
    congr 1; ext x
    have e : ‖x - b + a‖ ≤ ‖U.π ^ j‖ ↔ ‖x - b‖ ≤ ‖U.π ^ j‖ := (B (U.π ^ j)).add_mem_cancel_right (by simpa using ha)
    rw [norm_zpow, sub_add_eq_add_sub] at e
    simp only [Pi.smul_apply, smul_eq_mul, ind_apply, e]
    rw [mul_left_comm, ← psi_add]; congr 2; ring

theorem exists_fourier_ball : ∃ m : ℕ, rootDisc p K ^ 2 * (p ^ U.f) ^ m = 1 ∧ ∀ (b : K) (j : ℤ),
    fourier z (ind p b (‖U.π‖ ^ j)) =
      ((p : ℂ_[p]) ^ U.f) ^ (-j) • ((fun y => psi z (-(b * y))) * ind p 0 (‖U.π‖ ^ (-(m + j)))) := by
  obtain ⟨m, h, hm⟩ := exists_ann z U
  refine ⟨m, h, fun b j => funext fun y => ?_⟩
  simp only [fourier_ball, hm, Set.indicator_apply, Set.mem_setOf_eq, Pi.smul_apply, Pi.mul_apply, ind_apply, sub_zero]
  split_ifs <;> simp

theorem isSchwartz_fourier (h : IsSchwartz Ψ) : IsSchwartz (fourier z Ψ) := by
  obtain ⟨U⟩ := nonempty_unif p K
  obtain ⟨m, -, hm⟩ := exists_fourier_ball U z
  refine isSchwartz_induction U h (fun b j => ?_) (fun Ψ Φ h k => fourier_add z Ψ Φ ▸ isSchwartz_add h k)
    fun c Ψ h => fourier_smul z c Ψ ▸ isSchwartz_smul c h
  rw [hm]
  exact isSchwartz_smul _ (isSchwartz_locallyConstant_mul ((isLocallyConstant_psi z).comp_continuous (f := fun y => -(b * y)) (by fun_prop))
    (isSchwartz_indicator_ball _ (rad_pos U _)))

theorem fourier_psi_mul (b a : K) (Ψ : K → ℂ_[p]) : fourier z ((fun y => psi z (-(b * y))) * Ψ) a = fourier z Ψ (a + b) := by
  refine congrArg (haar p K) (funext fun x => ?_)
  rw [Pi.mul_apply, mul_add, neg_add, psi_add, mul_comm x b]; ring

theorem fourier_fourier : ∃ m : ℕ, rootDisc p K ^ 2 * (p ^ U.f) ^ m = 1 ∧
    ∀ Ψ : K → ℂ_[p], IsSchwartz Ψ → ∀ a, fourier z (fourier z Ψ) a = (p ^ U.f) ^ m * Ψ (-a) := by
  obtain ⟨m, h, hm⟩ := exists_fourier_ball U z
  refine ⟨m, h, fun Ψ h a => isSchwartz_induction U h (fun b j => ?_) (fun Ψ Φ h k => ?_) fun c Ψ h => ?_⟩
  · rw [hm, fourier_smul, Pi.smul_apply, fourier_psi_mul, hm, Pi.smul_apply, smul_smul, ← zpow_add₀ (q_ne U),
      show -j + - -(m + j) = m by ring, show -(m + -(m + j)) = j by ring]
    have : ‖-a - b‖ = ‖a + b‖ := by rw [← neg_add', norm_neg]
    simp [ind_apply, psi_eq, this]
  · simp only [fourier_add, Pi.add_apply, h, k, mul_add]
  · simp only [fourier_smul, Pi.smul_apply, h, mul_smul_comm]

variable (K) in
theorem exists_fourier_fourier : ∃ c : ℂ_[p], ‖c‖ = rootDisc p K ^ 2 ∧
    ∀ Ψ : K → ℂ_[p], IsSchwartz Ψ → ∀ a, fourier z (fourier z Ψ) a = c * Ψ (-a) := by
  obtain ⟨m, h, hm⟩ := fourier_fourier (nonempty_unif p K).some z
  exact ⟨_, by rw [eq_inv_of_mul_eq_one_left h, norm_pow, norm_pow, norm_p, inv_pow, inv_pow], hm⟩

theorem exists_invGamma_unr : ∃ m : ℕ, rootDisc p K ^ 2 * (p ^ U.f) ^ m = 1 ∧
    ∀ η : K → ℂ_[p], (∀ a, ‖a‖ = 1 → η a = 1) → η U.π ≠ 0 → η U.π ≠ 1 →
      invGamma z U η = (1 - (p ^ U.f * η U.π)⁻¹) / (η U.π ^ m * (1 - η U.π)) := by
  obtain ⟨m, h, hm⟩ := exists_fourier_ball U z
  refine ⟨m, h, fun η hη h0 h1 => ?_⟩
  have h1 := sub_ne_zero.2 h1.symm
  have q0 := q_ne U
  have e : onUnits η⁻¹ + ind p 0 (‖U.π‖ ^ (0 + 1 : ℤ)) = ind p 0 (‖U.π‖ ^ (0 : ℤ)) := by
    ext a
    simp only [Pi.add_apply, ind_apply, norm_le_succ, onUnits, sub_zero, zpow_zero]
    obtain h | h | h := lt_trichotomy ‖a‖ 1
    exacts [by simp [h, h.le, h.ne], by simp [h, hη], by simp [h.not_gt, h.not_ge, h.ne']]
  have hs (j : ℤ) : shell z U η j =
      η U.π ^ j * ((if -m ≤ j then 1 else 0) - ((p : ℂ_[p]) ^ U.f)⁻¹ * if -(m + 1 : ℤ) ≤ j then 1 else 0) := by
    have := congrArg (fourier z · (U.π ^ j)) e
    simp only [fourier_add, hm, Pi.add_apply, Pi.smul_apply, Pi.mul_apply, ind_apply, sub_zero, norm_zpow,
      zpow_le_zpow_iff_right_of_lt_one₀ (norm_pos_iff.2 U.ne) U.lt] at this
    rw [shell, eq_sub_of_add_eq this]
    simp [psi_eq]
  have hz (n : ℕ) : η U.π ^ (-(n + 1 : ℤ)) = (η U.π ^ (n + 1))⁻¹ := by rw [zpow_neg]; norm_cast
  have key (n : ℕ) (hn : n ≤ m) : ∑ j ∈ Finset.range n, shell z U η (-(j + 1)) + shell z U η 0 / (1 - η U.π) =
      (1 - ((p : ℂ_[p]) ^ U.f)⁻¹) / (η U.π ^ n * (1 - η U.π)) := by
    induction n with
    | zero => rw [hs, if_pos (by omega), if_pos (by omega)]; simp
    | succ n ih =>
      rw [Finset.sum_range_succ, add_right_comm, ih (by omega), hs, if_pos (by omega), if_pos (by omega), hz]
      field_simp; ring
  rw [invGamma, finsum_eq_sum_of_support_subset (s := Finset.range (m + 1)), Finset.sum_range_succ, add_right_comm,
    key m le_rfl, hs, if_neg (by omega), if_pos le_rfl, hz]
  · field_simp; ring
  · refine Function.support_subset_iff'.2 fun j hj => ?_
    rw [Finset.mem_coe, Finset.mem_range] at hj
    rw [hs, if_neg (by omega), if_neg (by omega)]; simp

end ArtinSoluble.C.Rec.LF
