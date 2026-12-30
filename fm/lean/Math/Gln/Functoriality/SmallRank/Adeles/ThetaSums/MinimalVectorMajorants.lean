import Gln.Functoriality.SmallRank.Adeles.ThetaSums.AdelicVectors
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace RankinSelbergTheory
open AutomorphicRepresentationsGL
open LocalHarmonicAnalysis.FlathNumberField (ArchimedeanCompletionProduct AdeleRingProduct φK adelicMatrixHom₂ jG ideleToAdele)
open LocalHarmonicAnalysis.StrongMultiplicityOne₂ (χK psK finiteAdeleAddChar trI)
variable {K : Type} [Field K] [NumberField K] {ι : Type} [Fintype ι] [DecidableEq ι]
theorem pack {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {r : ℝ}
    (hr : (Module.finrank ℝ E : ℝ) < r) : ∃ c ≥ (0 : ℝ), ∀ (J : Type) (p : J → E), (∀ i j, i ≠ j → 1 ≤ ‖p i - p j‖) →
      ∀ s : Finset J, ∑ j ∈ s, (1 + ‖p j‖) ^ (-r) ≤ c := by
  borelize E
  let μ : Measure E := Measure.addHaar
  have hi := integrable_one_add_norm (μ := μ) hr
  have r0 : 0 ≤ r := (Nat.cast_nonneg _).trans hr.le
  have v0 : 0 < μ.real (Metric.ball 0 (1 / 2)) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos μ _ (by norm_num)).ne' measure_ball_lt_top.ne
  have n0 : ∀ x : E, 0 ≤ (1 + ‖x‖) ^ (-r) := fun x => by positivity
  refine ⟨2 ^ r * (∫ x, (1 + ‖x‖) ^ (-r) ∂μ) / μ.real (Metric.ball 0 (1 / 2)),
    div_nonneg (mul_nonneg (by positivity) (integral_nonneg n0)) v0.le, fun J p hp s => ?_⟩
  rw [le_div_iff₀ v0, Finset.sum_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (setIntegral_le_integral
    (s := ⋃ j ∈ s, Metric.ball (p j) (1 / 2)) hi (.of_forall n0)) (by positivity))
  rw [integral_biUnion_finset s (fun _ _ => measurableSet_ball) (fun i _ j _ h => Metric.ball_disjoint_ball (by
    rw [dist_eq_norm]; linarith [hp i j h])) fun _ _ => hi.integrableOn, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← integral_const_mul, show μ.real (Metric.ball 0 (1 / 2)) = μ.real (Metric.ball (p j) (1 / 2)) by
    simp only [Measure.real, Measure.addHaar_ball_center μ (p j)]]
  refine setIntegral_ge_of_const_le_real measurableSet_ball measure_ball_lt_top.ne (fun x hx => ?_)
    (hi.const_mul _).integrableOn
  have : 1 + ‖x‖ ≤ 2 * (1 + ‖p j‖) := by
    have := norm_le_norm_add_norm_sub' x (p j)
    have := mem_ball_iff_norm.1 hx
    linarith [norm_nonneg (p j)]
  have h := Real.rpow_le_rpow_of_nonpos (by positivity) this (neg_nonpos.2 r0)
  rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_neg (by norm_num), inv_mul_le_iff₀ (by positivity)] at h
  exact h
theorem finrank_archimedeanAlgebra : Module.finrank ℝ (ArchimedeanCompletionProduct K) = dK K := by
  simp [Module.finrank_prod, Module.finrank_pi_fintype, dK, mul_comm]
theorem finrank_archimedeanRowVector : (Module.finrank ℝ (ArchimedeanRowVector K ι) : ℝ) = nd K ι := by
  rw [Module.finrank_pi_fintype, nd]; simp only [finrank_archimedeanAlgebra]; simp
theorem zero_le_nd : 0 ≤ nd K ι := by unfold nd; positivity
theorem archimedeanDimension_pos [Nonempty ι] : 0 < nd K ι := by have := dK_pos (K := K); unfold nd; positivity
def wt (N : ℕ) (k : ℝ) (x : AdelicRowVector K ι) : ℝ := if Lev N x then (1 + ‖inf x‖) ^ (-k) else 0
theorem wt_nonneg (N k) (x : AdelicRowVector K ι) : 0 ≤ wt N k x := by unfold wt; split_ifs <;> positivity
variable {N : ℕ} {k C : ℝ} {Φ : AdelicRowVector K ι → ℂ}
theorem Bd.nonneg (h : Bd N k C Φ) : 0 ≤ C :=
  nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (h 0).1) (by positivity)
theorem Bd.le (h : Bd N k C Φ) (x) : ‖Φ x‖ ≤ C * wt N k x := by
  unfold wt; split_ifs with e
  · exact (h x).1
  · rw [not_not.1 (mt (h x).2 e)]; simp
theorem bd_of (hC : 0 ≤ C) (h : ∀ x, ‖Φ x‖ ≤ C * wt N k x) : Bd N k C Φ := fun x => by
  have := h x
  unfold wt at this; split_ifs at this with e
  · exact ⟨this, fun _ => e⟩
  · have : Φ x = 0 := by simpa using this
    exact ⟨by rw [this, norm_zero]; positivity, fun h => (h this).elim⟩
theorem Bd.mono (h : Bd N k C Φ) {k' C'} (hk : k' ≤ k) (hC : C ≤ C') (M : ℕ) : Bd (N * M) k' C' Φ := fun x =>
  ⟨(h x).1.trans (mul_le_mul hC (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg (inf x)]) (neg_le_neg hk))
    (by positivity) (h.nonneg.trans hC)), fun e => ((h x).2 e).mul M⟩
theorem Bd.mono' (h : Bd N k C Φ) {k'} (hk : k' ≤ k) : Bd N k' C Φ := by simpa using h.mono hk le_rfl 1
theorem Bd.add {Ψ C'} (h : Bd N k C Φ) (h' : Bd N k C' Ψ) : Bd N k (C + C') (Φ + Ψ) :=
  bd_of (add_nonneg h.nonneg h'.nonneg) fun x => (norm_add_le _ _).trans (by rw [add_mul]; exact add_le_add (h.le x) (h'.le x))
theorem Bd.of_le {Ψ : AdelicRowVector K ι → ℂ} {a : ℝ} (h : Bd N k C Φ) (ha : 0 ≤ a) (h' : ∀ x, ‖Ψ x‖ ≤ a * ‖Φ x‖) : Bd N k (a * C) Ψ :=
  bd_of (mul_nonneg ha h.nonneg) fun x => (h' x).trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h.le x) ha)
theorem Bd.neg (h : Bd N k C Φ) : Bd N k C fun x => Φ (-x) := fun x =>
  ⟨by simpa [inf_neg] using (h (-x)).1, fun e => by simpa using ((h (-x)).2 e).neg⟩
theorem bd_wt (N k) : Bd N k 1 fun x : AdelicRowVector K ι => (wt N k x : ℂ) :=
  bd_of zero_le_one fun x => by simp [abs_of_nonneg (wt_nonneg N k x)]
theorem bd_tr {S : Set (GA K ι)} (hS : IsCompact S) {T : Set (AdelicRowVector K ι)} (hT : IsCompact T) : ∃ (A : ℝ) (M : ℕ), 1 ≤ A ∧ 0 < M ∧
    ∀ g ∈ S, ∀ x ∈ T, ∀ N k C (Φ : AdelicRowVector K ι → ℂ), 0 ≤ k → Bd N k C Φ → Bd (N * M) k (C * A ^ k) fun y => Φ (x + act y g) := by
  obtain ⟨c, M, c1, M0, h⟩ := act_bd hS.inv
  obtain ⟨M', M0', h'⟩ := lev_cpt hT
  obtain ⟨b, hb⟩ := hT.bddAbove_image inf_cont.norm.continuousOn
  have A1 : 1 ≤ 1 + c * (1 + |b|) := le_add_of_nonneg_right (by positivity)
  refine ⟨_, M' * M, A1, by positivity, fun g hg x hx N k C Φ k0 hΦ y => ?_⟩
  obtain ⟨h1, h2⟩ := h g⁻¹ (inv_mem_inv.2 hg) (x + act y g - x)
  rw [add_sub_cancel_left, act_inv] at h1 h2
  set z := x + act y g with hz
  have e : act y g = z - x := by rw [hz, add_sub_cancel_left]
  refine ⟨(hΦ z).1.trans ?_, fun e' => ?_⟩
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hΦ.nonneg
    have : 1 + ‖inf y‖ ≤ (1 + c * (1 + |b|)) * (1 + ‖inf z‖) := by
      rw [e, inf_sub] at h1
      have a := norm_sub_le (inf z) (inf x)
      have a' : ‖inf x‖ ≤ |b| := (hb ⟨x, hx, rfl⟩).trans (le_abs_self b)
      have := norm_nonneg (inf z)
      have : c * ‖inf z - inf x‖ ≤ c * (‖inf z‖ + |b|) := by gcongr; linarith
      have : 0 ≤ c * |b| * ‖inf z‖ := by positivity
      nlinarith
    have h := Real.rpow_le_rpow_of_nonpos (by positivity) this (neg_nonpos.2 k0)
    rw [Real.mul_rpow (by positivity) (by positivity), Real.rpow_neg (by positivity), inv_mul_le_iff₀ (by positivity)] at h
    exact h
  · rw [← mul_assoc]
    refine h2 _ ?_
    rw [e]
    exact (((hΦ z).2 e').mul M').sub (mul_comm M' N ▸ (h' x hx).mul N)
theorem sum_core {r : ℝ} (hr : nd K ι < r) : ∃ c ≥ (0 : ℝ), ∀ (N : ℕ) (g : GA K ι) (ρ : ℝ), 0 < ρ →
    (∀ ξ : ι → K, ξ ≠ 0 → Lev N (act (rv ξ) g) → ρ ≤ ‖inf (act (rv ξ) g)‖) →
    Summable (fun ξ : {ξ : ι → K // ξ ≠ 0} => wt N r (act (rv ξ.1) g)) ∧
      ∑' ξ : {ξ : ι → K // ξ ≠ 0}, wt N r (act (rv ξ.1) g) ≤ c * ρ ^ (-r) := by
  have r0 : 0 ≤ r := zero_le_nd.trans hr.le
  obtain ⟨c, c0, hc⟩ := pack (finrank_archimedeanRowVector (K := K) (ι := ι) ▸ hr)
  refine ⟨2 ^ r * c, by positivity, fun N g ρ ρ0 h => ?_⟩
  have n1 : ∀ ξ : ι → K, ξ ≠ 0 → Lev N (act (rv ξ) g) → 1 ≤ ‖ρ⁻¹ • inf (act (rv ξ) g)‖ := fun ξ a b => by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg ρ0.le, le_inv_mul_iff₀ ρ0, mul_one]; exact h ξ a b
  have key : ∀ s : Finset {ξ : ι → K // ξ ≠ 0}, ∑ ξ ∈ s, wt N r (act (rv ξ.1) g) ≤ 2 ^ r * c * ρ ^ (-r) := fun s => by
    have := hc {ξ : {ξ : ι → K // ξ ≠ 0} // Lev N (act (rv ξ.1) g)} (fun ξ => ρ⁻¹ • inf (act (rv ξ.1.1) g)) (fun i j e => by
      rw [← smul_sub, ← inf_sub, ← act_sub, ← rationalVector_sub₃]
      exact n1 _ (sub_ne_zero.2 fun e' => e (Subtype.ext (Subtype.ext e'))) (by
        rw [rationalVector_sub₃, act_sub]; exact i.2.sub j.2)) (s.subtype _)
    rw [Finset.sum_subtype_eq_sum_filter (f := fun ξ : {ξ : ι → K // ξ ≠ 0} => (1 + ‖ρ⁻¹ • inf (act (rv ξ.1) g)‖) ^ (-r)),
      Finset.sum_filter] at this
    rw [mul_right_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ξ _ => ?_
    unfold wt; split_ifs with e
    · have a := n1 _ ξ.2 e
      have b : 2⁻¹ * ρ * (1 + ‖ρ⁻¹ • inf (act (rv ξ.1) g)‖) ≤ 1 + ‖inf (act (rv ξ.1) g)‖ := by
        have := h _ ξ.2 e
        rw [norm_smul, norm_inv, Real.norm_of_nonneg ρ0.le, mul_add, mul_assoc, mul_assoc, mul_inv_cancel_left₀ ρ0.ne']
        linarith
      have h := Real.rpow_le_rpow_of_nonpos (by positivity) b (neg_nonpos.2 r0)
      rwa [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) ρ0.le,
        Real.inv_rpow (by norm_num), Real.rpow_neg (x := 2) (by norm_num), inv_inv] at h
    · simp
  exact ⟨summable_of_sum_le (fun _ => wt_nonneg _ _ _) key, Real.tsum_le_of_sum_le (fun _ => wt_nonneg _ _ _) key⟩
theorem wt_sum (hN : 0 < N) (hk : nd K ι < k) : Summable fun ξ : ι → K => wt N k (rv ξ) := by
  obtain ⟨c, -, h⟩ := sum_core hk
  obtain ⟨δ, h0, hδ⟩ := norm_inf_rationalVector_lower_bound (K := K) (ι := ι) hN
  have := (h N 1 δ h0 (by simpa only [act_one] using hδ)).1
  simp only [act_one] at this
  refine (Set.Finite.summable_compl_iff (f := fun ξ : ι → K => wt N k (rv ξ)) (finite_singleton 0)).1 ?_
  exact this
def mvS (g : GA K ι) : Set ℝ := {r | ∃ ξ : ι → K, ξ ≠ 0 ∧ ∃ t ∈ I1 K, Lev 1 (act (rv ξ) (scA t * g)) ∧
  r = ‖inf (act (rv ξ) (scA t * g))‖}
theorem bddBelow_minimalVectorSet (g : GA K ι) : BddBelow (mvS g) := ⟨0, by rintro _ ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _⟩
theorem mv_le {g : GA K ι} {ξ : ι → K} (h : ξ ≠ 0) {t} (ht : t ∈ I1 K) (hl : Lev 1 (act (rv ξ) (scA t * g))) :
    mv g ≤ ‖inf (act (rv ξ) (scA t * g))‖ := csInf_le (bddBelow_minimalVectorSet g) ⟨ξ, h, t, ht, hl, rfl⟩
theorem mv_le' (hN : 0 < N) {g : GA K ι} {ξ : ι → K} (h : ξ ≠ 0) {t} (ht : t ∈ I1 K) (hl : Lev N (act (rv ξ) (scA t * g))) :
    mv g ≤ N * ‖inf (act (rv ξ) (scA t * g))‖ := by
  have := mv_le (g := g) (smul_ne_zero (Nat.cast_ne_zero.2 hN.ne' : (N : K) ≠ 0) h) ht (by
    rwa [rationalVector_smul, act_smul, lev_nat])
  rwa [rationalVector_smul, act_smul, inf_nat, norm_smul, Real.norm_natCast] at this
theorem mv_nonneg (g : GA K ι) : 0 ≤ mv g := Real.sInf_nonneg (by rintro _ ⟨_, _, _, _, _, rfl⟩; exact norm_nonneg _)
theorem minimalVectorSet_nonempty [Nonempty ι] (g : GA K ι) : (mvS g).Nonempty := by
  obtain ⟨N, h0, h⟩ := lev_cpt (isCompact_singleton (x := act (rv 1) (scA 1 * g)))
  exact ⟨_, (N : K) • 1, smul_ne_zero (Nat.cast_ne_zero.2 h0.ne') one_ne_zero, 1, one_mem _, by
    rw [rationalVector_smul, act_smul, lev_nat]; exact h _ rfl, rfl⟩
theorem le_mv [Nonempty ι] {g : GA K ι} {b : ℝ} (h : ∀ ξ : ι → K, ξ ≠ 0 → ∀ t ∈ I1 K, Lev 1 (act (rv ξ) (scA t * g)) →
    b ≤ ‖inf (act (rv ξ) (scA t * g))‖) : b ≤ mv g :=
  le_csInf (minimalVectorSet_nonempty g) (by rintro _ ⟨ξ, a, t, b, c, rfl⟩; exact h ξ a t b c)
theorem mv_rat (γ : GL ι K) (g : GA K ι) : mv (rationalToAdelicGL₄ K ι γ * g) = mv g := by
  have k : ∀ (γ : GL ι K) (g : GA K ι), mvS (rationalToAdelicGL₄ K ι γ * g) ⊆ mvS g := by
    rintro γ g _ ⟨ξ, a, t, b, c, rfl⟩
    rw [← mul_assoc, adelicScalar_comm, mul_assoc, act_mul, act_rat] at c ⊢
    exact ⟨_, fun e => a (by simpa using congrArg (· ᵥ* (γ⁻¹).val) e), t, b, c, rfl⟩
  refine congrArg sInf ((k γ g).antisymm ?_)
  simpa [← mul_assoc, ← map_mul] using k γ⁻¹ (rationalToAdelicGL₄ K ι γ * g)
theorem mv_I1 {c} (hc : c ∈ I1 K) (g : GA K ι) : mv (scA c * g) = mv g := by
  have k : ∀ c ∈ I1 K, ∀ g : GA K ι, mvS (scA c * g) ⊆ mvS g := by
    rintro c hc g _ ⟨ξ, a, t, b, d, rfl⟩
    rw [← mul_assoc, ← adelicScalar_mul] at d ⊢
    exact ⟨_, a, _, mul_mem b hc, d, rfl⟩
  refine congrArg sInf ((k c hc g).antisymm ?_)
  have := k c⁻¹ (inv_mem hc) (scA c * g)
  rwa [adelicScalar_inv, inv_mul_cancel_left] at this
theorem mv_a (τ : ℝ) (g : GA K ι) : mv (scA (aI τ) * g) = Real.exp τ * mv g := by
  have e : ∀ (ξ : ι → K) t, act (rv ξ) (scA t * (scA (aI τ) * g)) = ideleToAdele (aI τ : IdeleGroup₃ K) • act (rv ξ) (scA t * g) := fun ξ t => by
    rw [← act_sc_mul, ← mul_assoc, adelicScalar_comm t, mul_assoc]
  rw [← smul_eq_mul (Real.exp τ), mv, mv, ← Real.sInf_smul_of_nonneg (Real.exp_pos _).le]
  congr 1; ext r
  simp only [e, lev_a, inf_a, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mem_smul_set, mem_setOf_eq]
  exact ⟨fun ⟨ξ, a, t, b, c, d⟩ => ⟨_, ⟨ξ, a, t, b, c, rfl⟩, d.symm⟩, fun ⟨_, ⟨ξ, a, t, b, c, rfl⟩, d⟩ => ⟨ξ, a, t, b, c, d.symm⟩⟩
theorem mv_cpt [Nonempty ι] {S : Set (GA K ι)} (hS : IsCompact S) : ∃ A ≥ (1 : ℝ), ∀ k ∈ S, ∀ g, mv (g * k) ≤ A * mv g := by
  obtain ⟨c, M, c1, M0, h⟩ := act_bd hS
  have M1 : (1 : ℝ) ≤ M := by exact_mod_cast M0
  refine ⟨M * c, one_le_mul_of_one_le_of_one_le M1 c1, fun k hk g => ?_⟩
  rw [← inv_mul_le_iff₀ (by positivity)]
  refine le_mv fun ξ a t b d => ?_
  rw [inv_mul_le_iff₀ (by positivity)]
  obtain ⟨h1, h2⟩ := h k hk (act (rv ξ) (scA t * g))
  rw [← act_mul, mul_assoc] at h1 h2
  refine (mv_le' M0 a b (by simpa using h2 1 d)).trans ?_
  rw [mul_assoc]; gcongr
theorem mv_one [Nonempty ι] : 0 < mv (1 : GA K ι) := by
  obtain ⟨C, hC, -, h⟩ := idele1_cpt (K := K)
  obtain ⟨c, M, c1, M0, h'⟩ := act_bd (hC.image (continuous_adelicScalar (ι := ι))).inv
  obtain ⟨δ, h0, hδ⟩ := norm_inf_rationalVector_lower_bound (K := K) (ι := ι) M0
  refine lt_of_lt_of_le (div_pos h0 (one_pos.trans_le c1)) (le_mv fun ξ a t b d => ?_)
  obtain ⟨q, hq⟩ := h t b
  obtain ⟨h1, h2⟩ := h' _ (inv_mem_inv.2 ⟨_, hq, rfl⟩) (act (rv ξ) (scA t * 1))
  have e : act (act (rv ξ) (scA t * 1)) (scA (principalIdele₂ K q * t))⁻¹ = rv ((q⁻¹).val • ξ) := by
    rw [← act_mul, mul_one, ← adelicScalar_inv, ← adelicScalar_mul, _root_.mul_inv_rev, mul_inv_cancel_left, act_scalarIdele, ← map_inv,
      LocalHarmonicAnalysis.FlathNumberField.vI_ratI_eq, rationalVector_smul]
  rw [e] at h1 h2
  rw [div_le_iff₀' (one_pos.trans_le c1)]
  exact (hδ _ (smul_ne_zero (q⁻¹).ne_zero a) (by simpa using h2 1 d)).trans h1
theorem mv_low [Nonempty ι] {S : Set (GA K ι)} (hS : IsCompact S) : ∃ δ > (0 : ℝ), ∀ g ∈ S, δ ≤ mv g := by
  obtain ⟨A, A1, h⟩ := mv_cpt hS.inv
  refine ⟨mv (1 : GA K ι) / A, div_pos mv_one (one_pos.trans_le A1), fun g hg => ?_⟩
  rw [div_le_iff₀' (one_pos.trans_le A1)]
  simpa using h g⁻¹ (inv_mem_inv.2 hg) g
theorem mv_pos [Nonempty ι] (g : GA K ι) : 0 < mv g :=
  let ⟨_, h0, h⟩ := mv_low (isCompact_singleton (x := g)); h0.trans_le (h g rfl)
theorem normalizedMinimalVector_eq (g : GA K ι) : dd g = Real.exp (-tG g) * mv g := mv_a _ _
theorem normalizedMinimalVector_pos [Nonempty ι] (g : GA K ι) : 0 < dd g := mv_pos _
theorem dd'_pos [Nonempty ι] (g : GA K ι) : 0 < dd' g := mv_pos _
theorem dd_ratG_mul (γ : GL ι K) (g : GA K ι) : dd (rationalToAdelicGL₄ K ι γ * g) = dd g := by
  rw [normalizedMinimalVector_eq, normalizedMinimalVector_eq, mv_rat, logNormDet_mul, tG_eq_zero_of_ad_eq_one (ad_rat γ), zero_add]
theorem dd'_rat (γ : GL ι K) (g : GA K ι) : dd' (rationalToAdelicGL₄ K ι γ * g) = dd' g := by rw [dd', adelicInvTranspose_mul, iT_ratG, dd_ratG_mul, dd']
theorem normalizedMinimalVector_lower_bound_of_isCompact [Nonempty ι] {S : Set (GA K ι)} (hS : IsCompact S) : ∃ δ > (0 : ℝ), ∀ g ∈ S, δ ≤ dd g :=
  let ⟨δ, h0, h⟩ := mv_low (hS.image (continuous_subtype_val.comp continuous_normOneProj)); ⟨δ, h0, fun g hg => h _ ⟨g, hg, rfl⟩⟩
theorem th_bd [Nonempty ι] {r : ℝ} (hr : nd K ι < r) : ∃ c ≥ (0 : ℝ), ∀ (N : ℕ) (C : ℝ) (Φ : AdelicRowVector K ι → ℂ) (g : GA K ι), 0 < N →
    Bd N r C Φ → Summable (fun ξ : {ξ : ι → K // ξ ≠ 0} => ‖Φ (act (rv ξ.1) g)‖) ∧
      ∑' ξ : {ξ : ι → K // ξ ≠ 0}, ‖Φ (act (rv ξ.1) g)‖ ≤ c * C * N ^ r * mv g ^ (-r) ∧
      ‖th Φ g‖ ≤ c * C * N ^ r * mv g ^ (-r) := by
  obtain ⟨c, c0, h⟩ := sum_core hr
  refine ⟨c, c0, fun N C Φ g hN hΦ => ?_⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨h1, h2⟩ := h N g (mv g / N) (div_pos (mv_pos g) N0) fun ξ a b => by
    rw [div_le_iff₀' N0]
    simpa [adelicScalar_one] using mv_le' (g := g) hN a (one_mem _) (by simpa [adelicScalar_one] using b)
  have s := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ξ => hΦ.le _) (h1.mul_left C)
  have b : ∑' ξ : {ξ : ι → K // ξ ≠ 0}, ‖Φ (act (rv ξ.1) g)‖ ≤ c * C * N ^ r * mv g ^ (-r) := by
    refine (s.tsum_le_tsum (fun ξ => hΦ.le _) (h1.mul_left C)).trans ?_
    rw [tsum_mul_left]
    refine (mul_le_mul_of_nonneg_left h2 hΦ.nonneg).trans_eq ?_
    rw [Real.div_rpow (mv_nonneg g) N0.le, Real.rpow_neg N0.le, div_inv_eq_mul]; ring
  exact ⟨s, b, (norm_tsum_le_tsum_norm s).trans b⟩
end RankinSelbergTheory
