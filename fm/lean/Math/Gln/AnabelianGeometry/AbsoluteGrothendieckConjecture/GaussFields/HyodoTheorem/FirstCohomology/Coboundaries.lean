import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.FirstCohomology.Statement
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.CommutatorCochain
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.HyodoTheorem.LogDerivative.AlgebraicCase

noncomputable section

namespace AbsoluteGrothendieck.GaussFields.HyodoTheorem

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem isometricAut_cocycle_apply_one {K : Subfield CC} {b : isometricAutFixing K → CC}
    (hb : ∀ σ τ, b (σ * τ) = σ.1 (b τ) + b σ) : b 1 = 0 := by
  have h := hb 1 1
  rw [mul_one] at h
  have : (1 : isometricAutFixing K).1 (b 1) = b 1 := rfl
  rw [this] at h
  linear_combination -h

theorem isKrullContinuous_cob (S : gaussFieldSetting p CC) (X : CC) :
    isKrullContinuous S.FF (fun σ (_ : Unit) => σ.1 X - X) := by
  intro σ e he
  have hmem : X ∈ closure {s | isAlgebraicOverSubfield S.FF s} := by rw [S.dense]; trivial
  obtain ⟨a, ha, hd⟩ := Metric.mem_closure_iff.1 hmem e he
  refine ⟨{a}, fun s hs => by rw [Finset.mem_singleton] at hs; rw [hs]; exact ha, fun τ hτ _ => ?_⟩
  have h1 := hτ a (Finset.mem_singleton_self a)
  have e1 : τ.1 X - X - (σ.1 X - X) = τ.1 (X - a) - σ.1 (X - a) := by
    rw [map_sub, map_sub, h1]; ring
  rw [e1]
  have h2 : ‖X - a‖ ≤ e := by rw [← dist_eq_norm]; exact hd.le
  exact norm_sub_le_of_le_of_le_ultrametric (by rw [isometricAutFixing_norm]; exact h2) (by rw [isometricAutFixing_norm]; exact h2)

theorem isKrullContinuous_sub {K : Subfield CC} {b c : isometricAutFixing K → CC}
    (hb : isKrullContinuous K (fun σ (_ : Unit) => b σ)) (hc : isKrullContinuous K (fun σ (_ : Unit) => c σ)) :
    isKrullContinuous K (fun σ (_ : Unit) => b σ - c σ) := by
  classical
  intro σ e he
  obtain ⟨T1, hT1, h1⟩ := hb σ e he
  obtain ⟨T2, hT2, h2⟩ := hc σ e he
  refine ⟨T1 ∪ T2, fun s hs => ?_, fun τ hτ i => ?_⟩
  · rcases Finset.mem_union.1 hs with hs | hs
    · exact hT1 s hs
    · exact hT2 s hs
  · have a1 := h1 τ (fun s hs => hτ s (Finset.mem_union_left _ hs)) i
    have a2 := h2 τ (fun s hs => hτ s (Finset.mem_union_right _ hs)) i
    have e1 : b τ - c τ - (b σ - c σ) = (b τ - b σ) - (c τ - c σ) := by ring
    rw [e1]
    exact norm_sub_le_of_le_of_le_ultrametric a1 a2


section goo

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem isKummerData_kappa_one [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC} {r : Fin S.g → ℕ → CC}
    {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ) (i : Fin S.g) : κ i 1 = 0 := by
  have hy0 : S.y i ≠ 0 := by
    intro h; have := norm_gaussVariable_eq_one S i; rw [h, norm_zero] at this; exact zero_ne_one this
  have h := kummer_add S hK.1 (isCompatiblePowRoots_ne_zero (hK.2 i).1 hy0) (hK.2 i).2 1 1
  rw [mul_one] at h
  linear_combination -h

theorem isKummerData_kappa_mul [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC}
    {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ)
    (i : Fin S.g) (σ τ : isometricAutFixing S.FF) : κ i (σ * τ) = κ i σ + κ i τ := by
  have hy0 : S.y i ≠ 0 := by
    intro h; have := norm_gaussVariable_eq_one S i; rw [h, norm_zero] at this; exact zero_ne_one this
  exact kummer_add S hK.1 (isCompatiblePowRoots_ne_zero (hK.2 i).1 hy0) (hK.2 i).2 σ τ

theorem isKummerData_kappa_inv [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC}
    {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ)
    (i : Fin S.g) (σ : isometricAutFixing S.FF) : κ i σ⁻¹ = -κ i σ := by
  have h := isKummerData_kappa_mul S hK i σ⁻¹ σ
  rw [inv_mul_cancel, isKummerData_kappa_one S hK] at h
  linear_combination -h

theorem kummerKernel_mul_mem [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC}
    {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ)
    {σ τ : isometricAutFixing S.FF} (hσ : σ ∈ kummerKernel S κ) (hτ : τ ∈ kummerKernel S κ) :
    σ * τ ∈ kummerKernel S κ := fun i => by rw [isKummerData_kappa_mul S hK, hσ i, hτ i, add_zero]

theorem kummerKernel_inv_mem [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC}
    {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ)
    {σ : isometricAutFixing S.FF} (hσ : σ ∈ kummerKernel S κ) : σ⁻¹ ∈ kummerKernel S κ :=
  fun i => by rw [isKummerData_kappa_inv S hK, hσ i, neg_zero]

end goo

section KummerKernelApproxCoboundary

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem exists_approx_coboundary_on_kummerKernel [CharZero CC] (S : gaussFieldSetting p CC) {ε : ℕ → CC}
    {r : Fin S.g → ℕ → CC} {κ : Fin S.g → isometricAutFixing S.FF → ℤ_[p]} (hK : isKummerData S ε r κ)
    (hU : hasAlmostSurjectiveTrace S κ) (b : isometricAutFixing S.FF → CC) (hbc : isKrullContinuous S.FF (fun σ (_ : Unit) => b σ))
    (hb : ∀ σ τ, b (σ * τ) = σ.1 (b τ) + b σ) (t : ℝ) (ht : 0 < t)
    (hbt : ∀ σ ∈ kummerKernel S κ, ‖b σ‖ ≤ t) :
    ∃ x : CC, ‖x‖ ≤ (p : ℝ) * t ∧ ∀ σ ∈ kummerKernel S κ, ‖b σ - (σ.1 x - x)‖ ≤ t / p := by
  classical
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have hδ : (0 : ℝ) < t / (p : ℝ) ^ 2 := by positivity
  obtain ⟨T, hT, hcont⟩ := hbc 1 _ hδ
  obtain ⟨H, Sg, bb, hHGoo, hHnorm, hPointStabilizer, hSgGoo, hrep, hbbH, hbb1, hc0⟩ := hU T hT
  have hb1 := isometricAut_cocycle_apply_one hb
  have hbH : ∀ h ∈ H, ‖b h‖ ≤ t / (p : ℝ) ^ 2 := by
    intro h hh
    have := hcont h (fun s hs => by rw [hPointStabilizer h hh s hs]; rfl) ()
    simpa [hb1] using this
  set c0 : CC := ∑ τ ∈ Sg, τ.1 bb with hyp372
  have hc0pos : (p : ℝ)⁻¹ ≤ ‖c0‖ := hc0
  have hc0p : 0 < ‖c0‖ := lt_of_lt_of_le (inv_pos.2 hp0) hc0pos
  have hc00 : c0 ≠ 0 := norm_pos_iff.1 hc0p
  have hr : ∀ g, g ∈ kummerKernel S κ → ∃ τ', τ' ∈ Sg ∧ τ'⁻¹ * g ∈ H :=
    fun g hg => (hrep g hg).exists.imp fun τ' h => h
  choose! R hRS hRH using hr
  set x : CC := ∑ τ ∈ Sg, τ.1 bb * b τ with hxdef
  have hxle : ‖x‖ ≤ t := by
    apply norm_sum_le_of_forall_le_ultrametric₂ _ _ ht.le
    intro τ hτ
    exact norm_mul_le_of_le_one_of_le₂ (by rw [isometricAutFixing_norm]; exact hbb1) (hbt τ (hSgGoo τ hτ)) ht.le
  refine ⟨-x / c0, ?_, fun σ hσ => ?_⟩
  · rw [norm_div, norm_neg, div_le_iff₀ hc0p]
    calc ‖x‖ ≤ t := hxle
      _ = (p : ℝ) * t * (p : ℝ)⁻¹ := by field_simp
      _ ≤ (p : ℝ) * t * ‖c0‖ := mul_le_mul_of_nonneg_left hc0pos (by positivity)
  have hbij : ∀ F : isometricAutFixing S.FF → CC, ∑ τ ∈ Sg, F (R (σ * τ)) = ∑ τ ∈ Sg, F τ := by
    intro F
    refine Finset.sum_bij (fun τ _ => R (σ * τ)) (fun τ hτ => ?_) (fun τ1 h1 τ2 h2 he => ?_)
      (fun τ'' h'' => ?_) (fun τ _ => rfl)
    · exact hRS _ (kummerKernel_mul_mem S hK hσ (hSgGoo τ hτ))
    · have a1 := hRH _ (kummerKernel_mul_mem S hK hσ (hSgGoo τ1 h1))
      have a2 := hRH _ (kummerKernel_mul_mem S hK hσ (hSgGoo τ2 h2))
      rw [show R (σ * τ1) = R (σ * τ2) from he] at a1
      have h12 : τ1⁻¹ * τ2 ∈ H := by
        have := H.mul_mem (H.inv_mem a1) a2
        simpa [mul_assoc] using this
      exact ((hrep τ2 (hSgGoo τ2 h2)).unique ⟨h1, h12⟩ ⟨h2, by simp [H.one_mem]⟩)
    · have hg : σ⁻¹ * τ'' ∈ kummerKernel S κ := kummerKernel_mul_mem S hK (kummerKernel_inv_mem S hK hσ) (hSgGoo τ'' h'')
      refine ⟨R (σ⁻¹ * τ''), hRS _ hg, ?_⟩
      have hστ : σ * R (σ⁻¹ * τ'') ∈ kummerKernel S κ := kummerKernel_mul_mem S hK hσ (hSgGoo _ (hRS _ hg))
      have a1 := hRH _ hg
      have a2 : τ''⁻¹ * (σ * R (σ⁻¹ * τ'')) ∈ H := by
        have := H.inv_mem a1
        simpa [mul_assoc] using this
      exact ((hrep _ hστ).unique ⟨hRS _ hστ, hRH _ hστ⟩ ⟨h'', a2⟩)
  have hterm : ∀ τ ∈ Sg, (σ * τ).1 bb = (R (σ * τ)).1 bb ∧
      b (σ * τ) = (R (σ * τ)).1 (b ((R (σ * τ))⁻¹ * (σ * τ))) + b (R (σ * τ)) := by
    intro τ hτ
    have hg := kummerKernel_mul_mem S hK hσ (hSgGoo τ hτ)
    set τ' := R (σ * τ)
    have hh := hRH _ hg
    have hsplit : σ * τ = τ' * (τ'⁻¹ * (σ * τ)) := by group
    constructor
    · conv_lhs => rw [hsplit]
      rw [isometricAutFixing_mul_apply, hbbH _ hh]
    · conv_lhs => rw [hsplit]
      rw [hb]
  have hσc0 : σ.1 c0 = c0 := by
    rw [hyp372, map_sum]
    have : ∀ τ ∈ Sg, σ.1 (τ.1 bb) = (R (σ * τ)).1 bb := fun τ hτ => by
      rw [← (hterm τ hτ).1, isometricAutFixing_mul_apply]
    rw [Finset.sum_congr rfl this, hbij (fun τ => τ.1 bb)]
  set E : CC := ∑ τ ∈ Sg, (R (σ * τ)).1 bb * (R (σ * τ)).1 (b ((R (σ * τ))⁻¹ * (σ * τ))) with hE
  have le_preimage_slice_box : ‖E‖ ≤ t / (p : ℝ) ^ 2 := by
    apply norm_sum_le_of_forall_le_ultrametric₂ _ _ hδ.le
    intro τ hτ
    have hg := kummerKernel_mul_mem S hK hσ (hSgGoo τ hτ)
    refine norm_mul_le_of_le_one_of_le₂ (by rw [isometricAutFixing_norm]; exact hbb1) ?_ hδ.le
    rw [isometricAutFixing_norm]
    exact hbH _ (hRH _ hg)
  have hσx : σ.1 x = x + E - b σ * c0 := by
    rw [hxdef, map_sum]
    have : ∀ τ ∈ Sg, σ.1 (τ.1 bb * b τ) = (R (σ * τ)).1 bb * b (R (σ * τ)) +
        (R (σ * τ)).1 bb * (R (σ * τ)).1 (b ((R (σ * τ))⁻¹ * (σ * τ))) -
        b σ * (R (σ * τ)).1 bb := by
      intro τ hτ
      have h1 := hb σ τ
      rw [map_mul, ← isometricAutFixing_mul_apply, (hterm τ hτ).1]
      have h2 : σ.1 (b τ) = b (σ * τ) - b σ := by rw [h1]; ring
      rw [h2, (hterm τ hτ).2]
      ring
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      hbij (fun τ => τ.1 bb * b τ), ← Finset.mul_sum, hbij (fun τ => τ.1 bb)]
  have key : b σ - (σ.1 (-x / c0) - -x / c0) = E / c0 := by
    rw [map_div₀, map_neg, hσc0, hσx]
    field_simp
    ring
  rw [key, norm_div, div_le_iff₀ hc0p]
  calc ‖E‖ ≤ t / (p : ℝ) ^ 2 := le_preimage_slice_box
    _ = t / p * (p : ℝ)⁻¹ := by field_simp
    _ ≤ t / p * ‖c0‖ := mul_le_mul_of_nonneg_left hc0pos (by positivity)

end KummerKernelApproxCoboundary

universe u

section KummerKernelIteration

variable {p : ℕ} [Fact p.Prime] {CC : Type*} [NontriviallyNormedField CC] [IsUltrametricDist CC]

theorem kummerKernelCoboundaryAt_of [CharZero CC] [CompleteSpace CC] (S : gaussFieldSetting p CC)
    (hU : ∀ ε r κ, isKummerData S ε r κ → hasAlmostSurjectiveTrace S κ) : kummerKernelCoboundaryAt S := by
  classical
  intro ε r κ hK b t ht0 hbt hbc hb
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  rcases ht0.lt_or_eq with ht | ht
  swap
  · refine ⟨0, by simp [← ht], fun σ hσ => ?_⟩
    have := hbt σ hσ
    rw [← ht, norm_le_zero_iff] at this
    simp [this]
  let inv : ℕ → CC → Prop := fun n X =>
    ∀ σ ∈ kummerKernel S κ, ‖b σ - (σ.1 X - X)‖ ≤ t / (p : ℝ) ^ n
  have step : ∀ n X, inv n X → ∃ X', ‖X' - X‖ ≤ (p : ℝ) * (t / (p : ℝ) ^ n) ∧ inv (n + 1) X' := by
    intro n X hX
    have htn : 0 < t / (p : ℝ) ^ n := by positivity
    obtain ⟨x, hx, hxe⟩ := exists_approx_coboundary_on_kummerKernel S hK (hU ε r κ hK) (fun σ => b σ - (σ.1 X - X))
      (isKrullContinuous_sub hbc (isKrullContinuous_cob S X))
      (fun σ τ => by rw [hb σ τ, map_sub, isometricAutFixing_mul_apply, map_sub]; ring) _ htn hX
    refine ⟨X + x, by rw [add_sub_cancel_left]; exact hx, fun σ hσ => ?_⟩
    have := hxe σ hσ
    have e : b σ - (σ.1 (X + x) - (X + x)) = b σ - (σ.1 X - X) - (σ.1 x - x) := by
      rw [map_add]; ring
    rw [e, pow_succ, ← div_div]
    exact this
  choose! F hF1 hF2 using step
  let X : ℕ → CC := fun n => Nat.rec 0 (fun k Y => F k Y) n
  have hinv : ∀ n, inv n (X n) := by
    intro n
    induction n with
    | zero =>
      intro σ hσ
      have h0 : X 0 = 0 := rfl
      rw [h0, map_zero, sub_zero, sub_zero, pow_zero, div_one]
      exact hbt σ hσ
    | succ n ih => exact hF2 n (X n) ih
  have hstep : ∀ n, ‖X (n + 1) - X n‖ ≤ (p : ℝ) * t * (p : ℝ)⁻¹ ^ n := by
    intro n
    have := hF1 n (X n) (hinv n)
    rw [inv_pow, ← div_eq_mul_inv, mul_div_assoc]
    exact this
  have hbound : ∀ n, ‖X n‖ ≤ (p : ℝ) * t := by
    intro n
    induction n with
    | zero =>
      have h0 : X 0 = 0 := rfl
      rw [h0, norm_zero]; positivity
    | succ n ih =>
      have e : X (n + 1) = X n + (X (n + 1) - X n) := by ring
      rw [e]
      refine norm_add_le_of_le_of_le_ultrametric ih ((hstep n).trans ?_)
      have : (p : ℝ)⁻¹ ^ n ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hp1.le)
      nlinarith [mul_pos hp0 ht]
  have hcs : CauchySeq X := by
    refine cauchySeq_of_le_geometric (p : ℝ)⁻¹ ((p : ℝ) * t) (inv_lt_one_of_one_lt₀ hp1) fun n => ?_
    rw [dist_comm, dist_eq_norm]
    exact hstep n
  obtain ⟨X0, hX0⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨X0, ?_, fun σ hσ => ?_⟩
  · exact le_of_tendsto' ((continuous_norm.tendsto X0).comp hX0) hbound
  · have hlim : Filter.Tendsto (fun n => b σ - (σ.1 (X n) - X n)) Filter.atTop
        (nhds (b σ - (σ.1 X0 - X0))) :=
      tendsto_const_nhds.sub (((isometricAutFixing_cont σ).tendsto X0).comp hX0 |>.sub hX0)
    have hzero : Filter.Tendsto (fun n => b σ - (σ.1 (X n) - X n)) Filter.atTop (nhds 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ => t * (p : ℝ)⁻¹ ^ n) (fun n => norm_nonneg _)
        (fun n => ?_) ?_
      · have := hinv n σ hσ
        rw [inv_pow, ← div_eq_mul_inv]
        exact this
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.2 hp0.le)
          (inv_lt_one_of_one_lt₀ hp1)).const_mul t
    have := tendsto_nhds_unique hlim hzero
    rw [sub_eq_zero] at this
    exact this

theorem kummerKernelCoboundaryOfAlmostTrace_thm : KummerKernelCoboundaryOfAlmostTrace.{u} := by
  intro p _ CC _ _ _ _ _ S hU
  exact kummerKernelCoboundaryAt_of S hU

end KummerKernelIteration

end AbsoluteGrothendieck.GaussFields.HyodoTheorem

end
