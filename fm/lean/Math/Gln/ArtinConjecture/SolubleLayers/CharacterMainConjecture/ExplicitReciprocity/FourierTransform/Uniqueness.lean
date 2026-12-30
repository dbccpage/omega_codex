import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.ExplicitReciprocity.FourierTransform.PureTensors
noncomputable section
open Filter Topology
namespace ArtinSoluble.C.Rec.FT.FourierWeights
open scoped Symb
variable {p : ℕ} [hp : Fact p.Prime] {K : Type} [NormedField K] [NormedAlgebra ℚ_[p] K] [FiniteDimensional ℚ_[p] K]
  {ι κ ν X Y : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν] {z : P.Roots p} {Ψ : K → ℂ_[p]}

variable (p K) in
theorem exists_retraction : ∃ ρ : ℂ_[p] →ₗ[CompletedUnramifiedField p K] ℂ_[p], ρ 1 = 1 ∧ ∀ x, ρ x ∈ CompletedUnramifiedField p K ∧ ‖ρ x‖ ≤ ‖x‖ := by
  obtain ⟨N, -, hN⟩ := zorn_le_nonempty₀ {N : Submodule (CompletedUnramifiedField p K) ℂ_[p] | ∀ x ∈ N, ∀ w ∈ CompletedUnramifiedField p K, ‖w‖ ≤ ‖x + w‖}
    (fun c hc ch y hy => ⟨sSup c, fun x hx => ((Submodule.mem_sSup_of_directed ⟨y, hy⟩ ch.directedOn).1 hx).elim fun _ h => hc h.1 x h.2,
      fun _ => le_sSup⟩) ⊥ (by simp)
  have le {x w} (h : x - w ∈ N) (hw : w ∈ CompletedUnramifiedField p K) : ‖w‖ ≤ ‖x‖ := by simpa using hN.1 _ h w hw
  have cl : N.topologicalClosure ≤ N := hN.2 (fun x hx w hw => closure_minimal (t := {x | ‖w‖ ≤ ‖x + w‖}) (fun x h => hN.1 x h w hw)
    (isClosed_le continuous_const (by fun_prop)) hx) N.le_topologicalClosure
  obtain ⟨ϖ, h0, h1, -, hϖ⟩ := LF.exists_unif_Wf p K
  rw [← norm_pos_iff] at h0
  have step {x : ℂ_[p]} {k : ℤ} (h : ‖x‖ < ‖ϖ‖ ^ k) : ∃ w ∈ CompletedUnramifiedField p K, ∃ n ∈ N, ‖x + n + w‖ < ‖ϖ‖ ^ (k + 1) := by
    by_contra! H
    have : x ∈ N := hN.2 (y := .span _ {x} ⊔ N) (fun y hy w hw => le_of_not_gt fun lt => by
      obtain ⟨u, hu, n, hn, rfl⟩ := Submodule.mem_sup.1 hy
      obtain ⟨⟨c, hc⟩, rfl⟩ := Submodule.mem_span_singleton.1 hu
      simp only [Subring.smul_def, smul_eq_mul] at lt
      have c0 : c ≠ 0 := fun e => (hN.1 n hn w hw).not_gt (by simpa [e] using lt)
      replace lt := mul_lt_mul_of_pos_left lt (norm_pos_iff.2 (inv_ne_zero c0))
      rw [← norm_mul, ← norm_mul, mul_add, mul_add, inv_mul_cancel_left₀ c0] at lt
      replace hw := mul_mem (LF.inv_mem_Wf hc) hw
      replace hn : c⁻¹ * n ∈ N := by simpa only [Subring.smul_def, smul_eq_mul] using N.smul_mem ⟨c⁻¹, LF.inv_mem_Wf hc⟩ hn
      obtain ⟨j, hj⟩ := hϖ _ hw (norm_pos_iff.1 ((norm_nonneg _).trans_lt lt))
      have := (H _ hw _ hn).trans_lt lt
      rw [hj, zpow_lt_zpow_iff_right_of_lt_one₀ h0 h1] at this
      exact (hN.1 _ hn _ hw).not_gt (by
        simpa only [add_assoc, add_sub_cancel_left] using Ser.sub_lt' lt (h.trans_le ((zpow_le_zpow_right_of_le_one₀ h0 h1.le (Int.lt_add_one_iff.1 this)).trans hj.ge))))
      le_sup_right (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x))
    exact (H 0 (zero_mem _) _ (neg_mem this)).not_gt (by simpa using zpow_pos h0 _)
  have ex (x : ℂ_[p]) : ∃ w ∈ CompletedUnramifiedField p K, x - w ∈ N := by
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ‖x‖ ((one_lt_inv₀ h0).2 h1)
    have h (i : ℕ) : ∃ w ∈ CompletedUnramifiedField p K, ∃ n ∈ N, ‖x + n + w‖ < ‖ϖ‖ ^ (-k + i : ℤ) := by
      induction i with
      | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simpa using hk⟩
      | succ i ih =>
        obtain ⟨w, hw, n, hn, h⟩ := ih
        obtain ⟨w', hw', n', hn', h⟩ := step h
        exact ⟨_, add_mem hw hw', _, add_mem hn hn', by simpa only [Nat.cast_succ, add_assoc, add_left_comm w n'] using h⟩
    choose w hw n hn h using h
    have t : Tendsto (fun i => x + n i + w i) atTop (𝓝 0) := squeeze_zero_norm (fun i => (h i).le) (by
      simpa [zpow_add₀ h0.ne'] using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).const_mul (‖ϖ‖ ^ (-k : ℤ)))
    obtain ⟨l, hl⟩ := cauchySeq_tendsto_of_complete (u := w) (Metric.cauchySeq_iff'.2 fun ε hε =>
      (Metric.cauchySeq_iff'.1 t.cauchySeq ε hε).imp fun i h j hj => lt_of_le_of_lt (by
        rw [dist_eq_norm, dist_eq_norm]
        exact (hN.1 _ (sub_mem (hn j) (hn i)) _ (sub_mem (hw j) (hw i))).trans_eq (congrArg norm (by ring))) (h j hj))
    refine ⟨0 - l, sub_mem (zero_mem _) (LF.isClosed_Wf.mem_of_tendsto hl (.of_forall hw)),
      cl (mem_closure_of_tendsto ((t.sub hl).const_sub x) (.of_forall fun i => by simpa using hn i))⟩
  choose ρ a b using ex
  have uq {x w} (hw : w ∈ CompletedUnramifiedField p K) (h : x - w ∈ N) : ρ x = w :=
    eq_of_norm_sub_le_zero ((le (x := 0) (by simpa using sub_mem (b x) h) (sub_mem (a x) hw)).trans norm_zero.le)
  exact ⟨⟨⟨ρ, fun x y => uq (add_mem (a x) (a y)) (by rw [add_sub_add_comm]; exact add_mem (b x) (b y))⟩,
    fun c x => uq (w := c • ρ x) (mul_mem c.2 (a x)) (by rw [← smul_sub]; exact N.smul_mem c (b x))⟩, uq (one_mem _) (by simp), fun x => ⟨a x, le (b x) (a x)⟩⟩

theorem smul_tmul (c : ℂ_[p]) (α : M p ι) (β : M p κ) : (c • α).tmul β = c • α.tmul β := (Symb.tmulRightFactor β).map_smul c α
theorem tmul_at (α : M p ι) (β : M p κ) (a b) : α.tmul β (Symb.poleEquiv.symm (a, b)) = α a * β b := M.tmul_apply ..

theorem tmul_cancel {α α' : M p ι} {β : M p κ} (h : β ≠ 0) (e : α.tmul β = α'.tmul β) : α = α' := by
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 h
  exact DFunLike.ext _ _ fun a => mul_right_cancel₀ hb (by rw [← tmul_at, e, tmul_at])

variable (ν) in
theorem exists_map_tmul_left (F : M p ι →L[ℂ_[p]] M p κ) : ∃ L : M p (ι ⊕ ν) →L[ℂ_[p]] M p (κ ⊕ ν), ∀ (α : M p ι) β, L (α.tmul β) = (F α).tmul β :=
  exists_lift (C := ‖F‖) _ (fun β => ⟨Symb.tmulRightFactor β ∘L F, fun _ => rfl⟩) (fun α => ⟨Symb.tmulLeftFactor (F α), fun _ => rfl⟩)
    fun _ _ a b => (Symb.norm_tmul _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) b).trans (F.unit_le_opNorm _ a))

def lT (F : M p ι →L[ℂ_[p]] M p κ) : M p (ι ⊕ ν) →L[ℂ_[p]] M p (κ ⊕ ν) := (exists_map_tmul_left ν F).choose
@[simp] theorem leftTensor_tmul (F : M p ι →L[ℂ_[p]] M p κ) (α : M p ι) (β : M p ν) : lT F (α.tmul β) = (F α).tmul β := (exists_map_tmul_left ν F).choose_spec α β

theorem exists_swap_tmul : ∃ L : M p (ι ⊕ κ) →L[ℂ_[p]] M p (κ ⊕ ι), ∀ (α : M p ι) β, L (α.tmul β) = β.tmul α :=
  exists_lift (C := 1) _ (fun β => ⟨Symb.tmulLeftFactor β, fun _ => rfl⟩) (fun α => ⟨Symb.tmulRightFactor α, fun _ => rfl⟩)
    fun _ _ a b => (Symb.norm_tmul _ _).trans (mul_le_one₀ b (norm_nonneg _) a)

def swapTensorFactors : M p (ι ⊕ κ) →L[ℂ_[p]] M p (κ ⊕ ι) := exists_swap_tmul.choose
@[simp] theorem swap_tmul₂ (α : M p ι) (β : M p κ) : swapTensorFactors (α.tmul β) = β.tmul α := exists_swap_tmul.choose_spec α β

theorem exists_tmul (c : Pole p (ι ⊕ κ)) : ∃ a b, M.single c = (M.single a).tmul (.single b) := by
  obtain ⟨⟨a, b⟩, rfl⟩ := Symb.poleEquiv.symm.surjective c
  exact ⟨a, b, (Symb.single_tmul a b).symm⟩

theorem tmul_ext (L L' : M p (ι ⊕ κ) →L[ℂ_[p]] M p ν) (h : ∀ (α : M p ι) β, L (α.tmul β) = L' (α.tmul β)) (θ) : L θ = L' θ :=
  Symb.clm_ext L L' (fun c => by obtain ⟨a, b, e⟩ := exists_tmul c; rw [e, h]) θ

theorem ind_le {b y : K} {r : ℝ} (h : LF.ind p b r y ≠ 0) : ‖y - b‖ ≤ r := by simpa [LF.ind_apply] using h
theorem ev_small (C : ℝ) {δ : ℝ} (h : 0 < δ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ C * r < δ :=
  eventually_mem_nhdsWithin.and (((tendsto_id.mono_left nhdsWithin_le_nhds).const_mul C).eventually_lt_const (by simpa))

variable (z) in
theorem isSchwartz_psi_mul (h : IsSchwartz Ψ) (b : K) : IsSchwartz fun x => psi z (x * b) * Ψ x :=
  LF.isSchwartz_locallyConstant_mul ((LF.isLocallyConstant_psi (z := z)).comp_continuous (continuous_id.mul continuous_const)) h

variable (z) in
theorem psi_ball (h : IsSchwartz Ψ) (a : K) : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ ∀ b x y,
    psi z (x * (a * y)) * (Ψ x * LF.ind p b r y) = psi z (x * (a * b)) * Ψ x * LF.ind p b r y := by
  obtain ⟨R, R0, hR⟩ := h.2.exists_pos_le_norm
  refine (ev_small (R * ‖a‖) one_pos).mono fun r hr => ⟨hr.1, fun b x y => ?_⟩
  obtain hx | hx := le_total R ‖x‖; · simp [hR x hx]
  by_cases hy : LF.ind p b r y = 0; · simp [hy]
  have := ind_le hy
  rw [show x * (a * y) = x * a * (y - b) + x * (a * b) by ring, psi_add, psi_eq_one (le_trans (by simp only [norm_mul]; gcongr) hr.2.le)]; ring

variable (A : Side p K ι)

theorem shear_ball (h : IsSchwartz Ψ) (a : K) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b,
    A.shear a ((A.S Ψ).tmul (A.S (LF.ind p b r))) = (A.S fun x => Ψ (x + a * b)).tmul (A.S (LF.ind p b r)) := by
  obtain ⟨δ, d0, hδ⟩ := LF.isSchwartz_uniformly_locally_constant h
  refine (ev_small ‖a‖ d0).mono fun r hr b => A.shear_S (Φ' := fun x => Ψ (x + a * b)) h (LF.isSchwartz_comp_homeomorph h (.addRight _)) (LF.isSchwartz_indicator_ball b hr.1) fun x y hy => hδ _ _ ?_
  rw [add_sub_add_left_eq_sub, ← mul_sub, norm_mul]
  exact (mul_le_mul_of_nonneg_left (ind_le hy) (norm_nonneg _)).trans_lt hr.2

variable [Nonempty ι] [Nonempty κ]

theorem rotation : ∃ n : M p ι →L[ℂ_[p]] M p ι, (∃ β, n β ≠ 0) ∧ (∀ θ, A.shear 1 (swapTensorFactors (A.shear (-1) (swapTensorFactors (A.shear 1 θ)))) = lT n (swapTensorFactors θ)) ∧
    ∀ θ, A.shear (-1) (swapTensorFactors (A.shear 1 (swapTensorFactors (A.shear (-1) θ)))) = swapTensorFactors (lT n θ) := by
  have := LF.ultra p K
  obtain ⟨n, hn⟩ : ∃ n : M p ι →L[ℂ_[p]] M p ι, ∀ r > 0, ∀ b, n (A.S (LF.ind p b r)) = A.S (LF.ind p (-b) r) :=
    ⟨(∏ i, A.I i (-1)) • A.G.act (-1), fun r hr b => by
      rw [ContinuousLinearMap.smul_apply, A.act_S (LF.isSchwartz_indicator_ball b hr) (by simp), smul_inv_smul₀ (by simp)]
      congr 1; ext x; simp only [LF.ind_apply, show -1 * x - b = -(x - -b) by ring, norm_neg]⟩
  have sh {r} (hr : 0 < r) (a : K) (ha : ‖a‖ = 1) (b c) : A.shear a ((A.S (LF.ind p b r)).tmul (A.S (LF.ind p c r))) =
      (A.S (LF.ind p (b - a * c) r)).tmul (A.S (LF.ind p c r)) := A.shear_S (LF.isSchwartz_indicator_ball _ hr) (LF.isSchwartz_indicator_ball _ hr) (LF.isSchwartz_indicator_ball _ hr) fun x y hy => by
    have k : ‖a * (y - c)‖ ≤ r := by simpa [ha] using ind_le hy
    simp only [LF.ind_apply]
    exact if_congr ⟨fun h => le_of_eq_of_le (congrArg norm (by ring)) (Symb.ultra_sub h k), fun h => le_of_eq_of_le (congrArg norm (by ring)) (Symb.ultra h k)⟩ rfl rfl
  have ex (L L' : M p (ι ⊕ ι) →L[ℂ_[p]] M p (ι ⊕ ι)) (h : ∀ r > 0, ∀ b c,
      L ((A.S (LF.ind p b r)).tmul (A.S (LF.ind p c r))) = L' ((A.S (LF.ind p b r)).tmul (A.S (LF.ind p c r)))) := A.ext₂ A L L' fun Ψ hΨ => by
    filter_upwards [LF.exists_sum hΨ, self_mem_nhdsWithin] with r ⟨s, _, e⟩ hr c
    rw [e, ← Symb.tmulRightFactor_apply]
    simp only [map_sum, map_smul]
    simp only [Symb.tmulRightFactor_apply, h r hr]
  refine ⟨n, ⟨_, (hn 1 one_pos 0).trans_ne (A.S_ne (LF.isSchwartz_indicator_ball _ one_pos) (a := 0) (by simp [LF.ind_apply]))⟩,
    ex (A.shear 1 ∘L swapTensorFactors ∘L A.shear (-1) ∘L swapTensorFactors ∘L A.shear 1) (lT n ∘L swapTensorFactors) ?_, ex (A.shear (-1) ∘L swapTensorFactors ∘L A.shear 1 ∘L swapTensorFactors ∘L A.shear (-1)) (swapTensorFactors ∘L lT n) ?_⟩ <;>
    exact fun r hr b c => by simp [sh hr 1 norm_one, sh hr (-1) (by simp), hn r hr]

variable {A} {B : Side p K κ} (E : Pair z A B) {F F' : M p ι →L[ℂ_[p]] M p κ} {C : ℂ_[p]}

variable (F) in
structure Inter : Prop where
  W : ∀ a θ, lT F (E.W a θ) = B.shear (-a) (lT F θ)
  shear : ∀ a θ, lT F (A.shear a θ) = E.symm.W a (lT F θ)

theorem W_ball (h : IsSchwartz Ψ) (a : K) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ b,
    E.W a ((A.S Ψ).tmul (B.S (LF.ind p b r))) = (A.S fun x => psi z (x * (a * b)) * Ψ x).tmul (B.S (LF.ind p b r)) :=
  (psi_ball z h a).mono fun _ k b => E.W_S h (isSchwartz_psi_mul z h _) (LF.isSchwartz_indicator_ball _ k.1) (LF.isSchwartz_indicator_ball _ k.1) (k.2 b)

theorem inter (hF : ∀ Ψ, IsSchwartz Ψ → F (A.S Ψ) = C • B.S (fourier z Ψ)) : Inter E F := by
  refine ⟨fun a => A.ext₂ B (lT F ∘L E.W a) (B.shear (-a) ∘L lT F) fun Ψ h => ?_, fun a => A.ext₂ A (lT F ∘L A.shear a) (E.symm.W a ∘L lT F) fun Ψ h => ?_⟩
  · filter_upwards [W_ball E h a, shear_ball B (h.fourier (z := z)) (-a)] with r h1 h2 b
    have : fourier z (fun x => psi z (x * (a * b)) * Ψ x) = fun y => fourier z Ψ (y + -a * b) :=
      funext fun y => congrArg (haar p K) (funext fun x => by rw [mul_right_comm, ← psi_add]; ring_nf)
    simp only [ContinuousLinearMap.comp_apply, h1, h2, leftTensor_tmul, hF _ h, hF _ (isSchwartz_psi_mul z h _), smul_tmul, map_smul, this]
  · filter_upwards [W_ball E.symm (h.fourier (z := z)) a, shear_ball A h a] with r h1 h2 b
    have : fourier z (fun x => Ψ (x + a * b)) = fun y => psi z (y * (a * b)) * fourier z Ψ y := funext fun y => by
      rw [fourier, fourier, ← LF.haar_add (Ψ := fun x => Ψ x * psi z (-(x * y))) (by simpa [mul_comm] using isSchwartz_psi_mul z h (-y)) (a * b), ← smul_eq_mul (psi z _), ← map_smul]
      exact congrArg (haar p K) (funext fun x => by rw [Pi.smul_apply, smul_eq_mul, mul_left_comm, ← psi_add]; ring_nf)
    simp only [ContinuousLinearMap.comp_apply, h1, h2, leftTensor_tmul, hF _ h, hF (fun x => Ψ (x + a * b)) (LF.isSchwartz_comp_homeomorph h (.addRight _)), smul_tmul, map_smul, this]

theorem swap_symm_W (a : K) (θ) : swapTensorFactors (E.symm.W a θ) = E.W a (swapTensorFactors θ) := B.ext₂ A (swapTensorFactors ∘L E.symm.W a) (E.W a ∘L swapTensorFactors) (fun Ψ h => by
  filter_upwards [W_ball E.symm h a, psi_ball z h a] with r h1 k b
  simp only [ContinuousLinearMap.comp_apply, h1, swap_tmul₂]
  exact (E.W_S (LF.isSchwartz_indicator_ball _ k.1) (LF.isSchwartz_indicator_ball _ k.1) h (isSchwartz_psi_mul z h _) fun x y => by
    rw [show x * (a * y) = y * (a * x) by ring]; linear_combination k.2 b y x).symm) θ

theorem W_over (a : K) : M.IsOver (CompletedUnramifiedIntegers p K) (E.W a) := fun b c =>
  (IsRingOfIntegersOfClosed.closed (R := CompletedUnramifiedIntegers p K)).mem_of_tendsto (Disc.hasSum_mul (Disc.holIn_mono IsRingOfIntegersOfClosed.le (E.mem_smul a)) (.single b) c)
    (.of_forall fun _ => sum_mem fun _ _ => mul_mem (Disc.coeff_mem IsRingOfIntegersOfClosed.closed (E.mem_smul a) _) (Symb.single_mem ..))

variable {E}

theorem Inter.unique (h : Inter E F) (h' : Inter E F') (hF : ∀ α, F α = 0 → α = 0) : ∃ c, ∀ α a, F' α a = F α a * c := by
  have h1 {F F'} (h : Inter E F) (h' : Inter E F') a θ : lT F' (swapTensorFactors (lT F (A.shear a θ))) = B.shear (-a) (lT F' (swapTensorFactors (lT F θ))) := by rw [h.shear, swap_symm_W, h'.W]
  have h2 (F F' : M p ι →L[ℂ_[p]] M p κ) θ : lT F' (swapTensorFactors (lT F (swapTensorFactors θ))) = swapTensorFactors (lT F (swapTensorFactors (lT F' θ))) :=
    tmul_ext (lT F' ∘L swapTensorFactors ∘L lT F ∘L swapTensorFactors) (swapTensorFactors ∘L lT F ∘L swapTensorFactors ∘L lT F') (by simp) θ
  obtain ⟨n, ⟨β, hβ⟩, r, -⟩ := rotation A
  obtain ⟨n', -, -, r'⟩ := rotation B
  obtain ⟨b, hb⟩ := DFunLike.ne_iff.1 (mt (hF _) hβ)
  refine ⟨n' (F' β) b / F (n β) b, fun α a => ?_⟩
  have := congrArg (fun θ => lT F' (swapTensorFactors (lT F θ))) (r (α.tmul β))
  simp only [h1 h h', h1 h' h, h2, neg_neg, r', leftTensor_tmul, swap_tmul₂] at this
  rw [mul_div, eq_div_iff hb, ← tmul_at, ← this, tmul_at]

theorem Inter.isOver (h : Inter E F) (hF : ∀ α, ‖F α‖ = ‖α‖) {a b} (h1 : F (.single a) b = 1) : M.IsOver (CompletedUnramifiedIntegers p K) F := by
  obtain ⟨ρ, ρ1, hρ⟩ := exists_retraction p K
  have ρc : Continuous ρ := AddMonoidHomClass.continuous_of_bound ρ 1 fun x => by simpa using (hρ x).2
  have ρl {w} (h : w ∈ CompletedUnramifiedIntegers p K) x : ρ (w * x) = w * ρ x := ρ.map_smul (⟨w, h.1⟩ : CompletedUnramifiedField p K) x
  have ρr {w} (h : w ∈ CompletedUnramifiedIntegers p K) x : ρ (x * w) = ρ x * w := by rw [mul_comm, ρl h, mul_comm]
  have le a b : ‖F (.single a) b‖ ≤ 1 := (Symb.apply_le _ _).trans ((hF _).trans_le (Symb.norm_single a))
  have e a := M.ofFun_apply (c := fun b => ρ (F (.single a) b)) (squeeze_zero_norm (fun _ => (hρ _).2) (by simpa using (M.tendsto (F (.single a))).norm))
  obtain ⟨F', hF', -⟩ := M.exists_clm (fun a => M.ofFun fun b => ρ (F (.single a) b)) (B := 1)
    fun a => M.norm_le_iff.2 fun b => by rw [e]; exact (hρ _).2.trans (le a b)
  have sum {ι κ : Type} (L : M p ι →L[ℂ_[p]] M p κ) (α : M p ι) b : HasSum (fun a => α a * L (.single a) b) (L α b) := by
    simpa using (M.hasSum_single α).mapL (Symb.ev b ∘L L)
  have key {ν : Type} [Fintype ν] [DecidableEq ν] {L : M p (ι ⊕ ν) →L[ℂ_[p]] M p (ι ⊕ ν)} {L' : M p (κ ⊕ ν) →L[ℂ_[p]] M p (κ ⊕ ν)}
      (o : M.IsOver (CompletedUnramifiedIntegers p K) L) (o' : M.IsOver (CompletedUnramifiedIntegers p K) L') (h : ∀ θ, lT F (L θ) = L' (lT F θ)) : ∀ θ, lT F' (L θ) = L' (lT F' θ) := by
    have k (c : Pole p (ι ⊕ ν)) d : lT F' (.single c) d = ρ (lT F (.single c) d) := by
      obtain ⟨a, b, q⟩ := exists_tmul c
      simp only [q, leftTensor_tmul, M.tmul_apply, hF', e, ρr (Symb.single_mem _ b _)]
    refine Symb.clm_ext (lT F' ∘L L) (L' ∘L lT F') fun a => DFunLike.ext _ _ fun b => ?_
    have s := (sum (lT F) (L (.single a)) b).map ρ ρc
    have s' := (sum L' (lT F (.single a)) b).map ρ ρc
    simp only [Function.comp_def, ρl (o _ _), ρr (o' _ _), ← k, h] at s s'
    exact ((sum (lT F') _ b).unique s).trans (s'.unique (sum L' _ b))
  obtain ⟨c, hc⟩ := h.unique (F' := F') ⟨fun a => key (W_over E a) ((B.shear_adic _).isOver (B.shear_mor _)) (h.W a),
    fun a => key ((A.shear_adic _).isOver (A.shear_mor _)) (W_over E.symm a) (h.shear a)⟩ fun α q => by rw [← norm_eq_zero, ← hF, q, norm_zero]
  replace hc a b := hc (.single a) b
  simp only [hF', e] at hc
  obtain rfl : 1 = c := by simpa [h1, ρ1] using hc a b
  exact fun a b => ⟨((hc a b).trans (mul_one _)).subst (motive := (· ∈ CompletedUnramifiedField p K)) (hρ _).1, le a b⟩
end ArtinSoluble.C.Rec.FT.FourierWeights
