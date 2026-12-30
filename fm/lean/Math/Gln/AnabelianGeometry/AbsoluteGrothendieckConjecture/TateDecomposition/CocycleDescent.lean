import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TateDecompositionStatement

open Filter Topology

namespace AbsoluteGrothendieck

section
variable {G : Type} [Group G] [TopologicalSpace G]
  {M : Type} [NormedRing M] [NormOneClass M] [IsUltrametricDist M]
  [MulSemiringAction G M]

def cocycleTwistByUnit (U : G → M) (P : Mˣ) (σ : G) : M := ((P⁻¹ : Mˣ) : M) * U σ * σ • (P : M)

def isTwistedCocycleApprox (U : G → M) (C₁ ε : ℝ) (k : ℕ) (P : Mˣ) : Prop :=
  Continuous (cocycleTwistByUnit U P) ∧
    (∀ σ τ, cocycleTwistByUnit U P (σ * τ) = cocycleTwistByUnit U P σ * σ • cocycleTwistByUnit U P τ) ∧
    (∀ σ, ‖cocycleTwistByUnit U P σ - 1‖ ≤ ε / 2 ^ k) ∧ ‖(P : M) - 1‖ ≤ C₁ * ε

theorem norm_le_one_of_norm_sub_one_le {x : M} {ε : ℝ} (h : ‖x - 1‖ ≤ ε) (hε : ε ≤ 1) : ‖x‖ ≤ 1 := by
  calc ‖x‖ = ‖(x - 1) + 1‖ := by rw [sub_add_cancel]
    _ ≤ max ‖x - 1‖ ‖(1 : M)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ 1 := max_le (h.trans hε) (by rw [norm_one])

theorem norm_units_inv_le_one_of_norm_sub_one_lt (N : Mˣ) (h : ‖(N : M) - 1‖ < 1) : ‖((N⁻¹ : Mˣ) : M)‖ ≤ 1 := by
  have hy : ((N⁻¹ : Mˣ) : M) = 1 + (1 - (N : M)) * ((N⁻¹ : Mˣ) : M) := by
    rw [sub_mul, one_mul, Units.mul_inv]; abel
  refine le_of_not_gt fun hlt => ?_
  have h1 : ‖((N⁻¹ : Mˣ) : M)‖ ≤ max ‖(1 : M)‖ ‖(1 - (N : M)) * ((N⁻¹ : Mˣ) : M)‖ := by
    conv_lhs => rw [hy]
    exact IsUltrametricDist.norm_add_le_max _ _
  have h2 : ‖(1 - (N : M)) * ((N⁻¹ : Mˣ) : M)‖ ≤ ‖(N : M) - 1‖ * ‖((N⁻¹ : Mˣ) : M)‖ := by
    exact (norm_mul_le _ _).trans_eq (by rw [norm_sub_rev])
  rw [norm_one] at h1
  rcases le_max_iff.mp h1 with h3 | h3
  · linarith
  · have : ‖(N : M) - 1‖ * ‖((N⁻¹ : Mˣ) : M)‖ < ‖((N⁻¹ : Mˣ) : M)‖ :=
      mul_lt_of_lt_one_left (by linarith) h
    linarith

theorem mul_smul_comm_of_mem_center {g : G} {α : M} (hα : α ∈ Subring.center M) (x : M) :
    x * g • α = g • α * x := by
  have h := Subring.mem_center_iff.mp hα (g⁻¹ • x)
  have h2 := congrArg (fun y => g • y) h
  simpa [smul_mul', smul_inv_smul] using h2

theorem continuous_smul_of_norm_smul_eq (hiso : ∀ (g : G) (x : M), ‖g • x‖ = ‖x‖) (g : G) :
    Continuous (fun x : M => g • x) :=
  (Isometry.of_dist_eq fun x y => by rw [dist_eq_norm, dist_eq_norm, ← smul_sub, hiso]).continuous

end

section
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
  {M : Type} [NormedRing M] [NormOneClass M] [IsUltrametricDist M] [CompleteSpace M]
  [MulSemiringAction G M]

theorem exists_open_normal_norm_cocycle_sub_one_le {U : G → M} (hc : Continuous U)
    (hcoc : ∀ σ τ, U (σ * τ) = U σ * σ • U τ) (h1 : ∀ σ, ‖U σ - 1‖ < 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ H : Subgroup G, IsOpen (H : Set G) ∧ H.Normal ∧ ∀ g ∈ H, ‖U g - 1‖ ≤ δ := by
  have h11 : U 1 = 1 := by
    have hsq : U 1 = U 1 * U 1 := by simpa using hcoc 1 1
    have e : (U 1 - 1) * (U 1 - 1) = U 1 * U 1 - U 1 - U 1 + 1 := by noncomm_ring
    rw [← hsq] at e
    have e2 : (U 1 - 1) * (U 1 - 1) = -(U 1 - 1) := by rw [e]; abel
    have hn : ‖U 1 - 1‖ ≤ ‖U 1 - 1‖ * ‖U 1 - 1‖ := by
      calc ‖U 1 - 1‖ = ‖(U 1 - 1) * (U 1 - 1)‖ := by rw [e2, norm_neg]
        _ ≤ _ := norm_mul_le _ _
    have hlt := h1 1
    have h0 : ‖U 1 - 1‖ = 0 := by nlinarith [norm_nonneg (U 1 - 1)]
    exact sub_eq_zero.mp (norm_eq_zero.mp h0)
  have hS : IsOpen {g : G | ‖U g - 1‖ < δ} :=
    isOpen_lt ((hc.sub continuous_const).norm) continuous_const
  have h1S : (1 : G) ∈ {g : G | ‖U g - 1‖ < δ} := by
    simp only [Set.mem_ofPred_eq, h11, sub_self, norm_zero]; exact hδ
  obtain ⟨H, hH⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hS h1S
  exact ⟨H.toSubgroup, H.isOpen', H.isNormal', fun g hg => (hH hg).le⟩

theorem cocycle_averaging_step (hiso : ∀ (g : G) (x : M), ‖g • x‖ = ‖x‖) {C₁ ε : ℝ}
    (hT : ∀ H : Subgroup G, IsOpen (H : Set G) → H.Normal →
      ∃ α : M, α ∈ Subring.center M ∧ (∀ h ∈ H, h • α = α) ∧ ‖α‖ ≤ C₁ ∧
        ∃ Q : Finset G, (∀ g : G, ∃! q, q ∈ Q ∧ q⁻¹ * g ∈ H) ∧ ∑ q ∈ Q, q • α = 1)
    {U : G → M} (hc : Continuous U) (hcoc : ∀ σ τ, U (σ * τ) = U σ * σ • U τ)
    (hU : ∀ σ, ‖U σ - 1‖ ≤ ε) (hε : 0 < ε) (hC : C₁ * ε < 1) :
    ∃ N : Mˣ, ‖(N : M) - 1‖ ≤ C₁ * ε ∧
      Continuous (fun σ => ((N⁻¹ : Mˣ) : M) * U σ * σ • (N : M)) ∧
      (∀ σ τ, ((N⁻¹ : Mˣ) : M) * U (σ * τ) * (σ * τ) • (N : M) =
        (((N⁻¹ : Mˣ) : M) * U σ * σ • (N : M)) *
          σ • (((N⁻¹ : Mˣ) : M) * U τ * τ • (N : M))) ∧
      ∀ σ, ‖((N⁻¹ : Mˣ) : M) * U σ * σ • (N : M) - 1‖ ≤ ε / 2 := by
  have hC1 : 1 ≤ C₁ := by
    obtain ⟨α0, -, -, hα0, Q0, -, hs0⟩ := hT ⊤ (by simp) (by infer_instance)
    have h0 : 0 ≤ C₁ := (norm_nonneg _).trans hα0
    have := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (s := Q0)
      (f := fun q => q • α0) h0 (fun q _ => by rw [hiso]; exact hα0)
    rwa [hs0, norm_one] at this
  have hC0 : 0 < C₁ := by linarith
  have hε1 : ε < 1 := by nlinarith
  obtain ⟨H, hHo, hHn, hH⟩ := exists_open_normal_norm_cocycle_sub_one_le hc hcoc (fun σ => (hU σ).trans_lt hε1)
    (δ := ε / (2 * C₁)) (div_pos hε (by linarith))
  obtain ⟨α, hαc, hαH, hαC, Q, hQ, hsum⟩ := hT H hHo hHn
  choose rep hrep using fun g => (hQ g).exists
  have huniq : ∀ g q, q ∈ Q → q⁻¹ * g ∈ H → q = rep g :=
    fun g q hq hqg => (hQ g).unique ⟨hq, hqg⟩ (hrep g)
  have hUle : ∀ σ, ‖U σ‖ ≤ 1 := fun σ => norm_le_one_of_norm_sub_one_le (hU σ) hε1.le
  have hsmulα : ∀ g h, h ∈ H → (g * h) • α = g • α := fun g h hh => by rw [mul_smul, hαH h hh]
  have hαcont : Continuous (fun g : G => g • α) := by
    rw [continuous_iff_continuousAt]
    intro g
    have hopen : IsOpen {x : G | g⁻¹ * x ∈ H} :=
      (continuous_const.mul continuous_id).isOpen_preimage _ hHo
    have hmem : g ∈ {x : G | g⁻¹ * x ∈ H} := by
      simp only [Set.mem_ofPred_eq, inv_mul_cancel]; exact H.one_mem
    refine (continuousAt_const (y := g • α)).congr ?_
    filter_upwards [hopen.mem_nhds hmem] with x hx
    have : x = g * (g⁻¹ * x) := by group
    rw [this, hsmulα g _ hx]
  obtain ⟨N0, hN0⟩ : ∃ N0 : M, N0 = ∑ q ∈ Q, (q • α) * U q := ⟨_, rfl⟩
  have hN0sub : N0 - 1 = ∑ q ∈ Q, (q • α) * (U q - 1) := by
    rw [hN0]
    simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hsum]
  have hN0le : ‖N0 - 1‖ ≤ C₁ * ε := by
    rw [hN0sub]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => ?_
    calc ‖q • α * (U q - 1)‖ ≤ ‖q • α‖ * ‖U q - 1‖ := norm_mul_le _ _
      _ ≤ C₁ * ε := by rw [hiso]; exact mul_le_mul hαC (hU q) (norm_nonneg _) hC0.le
  have hN0lt : ‖1 - N0‖ < 1 := by rw [norm_sub_rev]; linarith
  obtain ⟨N, hNval⟩ : ∃ N : Mˣ, (N : M) = N0 := ⟨Units.oneSub (1 - N0) hN0lt, by simp⟩
  have hτ : ∀ τ, U τ * τ • N0 = ∑ q ∈ Q, ((τ * q) • α) * U (τ * q) := by
    intro τ
    rw [hN0, Finset.smul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [smul_mul', smul_smul, ← mul_assoc, mul_smul_comm_of_mem_center (g := τ * q) hαc (U τ), mul_assoc,
      hcoc τ q]
  have hperm : ∀ τ, N0 = ∑ q ∈ Q, (rep (τ * q) • α) * U (rep (τ * q)) := by
    intro τ
    rw [hN0]
    symm
    refine Finset.sum_nbij' (fun q => rep (τ * q)) (fun q => rep (τ⁻¹ * q))
      (fun q _ => (hrep _).1) (fun q _ => (hrep _).1) ?_ ?_ (fun q _ => rfl)
    · intro q hq
      symm
      apply huniq _ _ hq
      have e : q⁻¹ * (τ⁻¹ * rep (τ * q)) = ((rep (τ * q))⁻¹ * (τ * q))⁻¹ := by group
      rw [e]; exact H.inv_mem (hrep _).2
    · intro q hq
      symm
      apply huniq _ _ hq
      have e : q⁻¹ * (τ * rep (τ⁻¹ * q)) = ((rep (τ⁻¹ * q))⁻¹ * (τ⁻¹ * q))⁻¹ := by group
      rw [e]; exact H.inv_mem (hrep _).2
  have hdiff : ∀ τ, ‖U τ * τ • N0 - N0‖ ≤ ε / 2 := by
    intro τ
    rw [hτ τ, hperm τ, ← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun q _ => ?_
    have hq' := hrep (τ * q)
    generalize rep (τ * q) = q' at hq' ⊢
    obtain ⟨k, hk, e⟩ : ∃ k ∈ H, τ * q = q' * k := ⟨_, hq'.2, by group⟩
    rw [e, hsmulα q' k hk, hcoc q' k, ← mul_sub]
    have e2 : U q' * q' • U k - U q' = U q' * q' • (U k - 1) := by
      rw [smul_sub, smul_one, mul_sub, mul_one]
    rw [e2]
    have h1 : ‖U q' * q' • (U k - 1)‖ ≤ ε / (2 * C₁) := by
      calc _ ≤ ‖U q'‖ * ‖q' • (U k - 1)‖ := norm_mul_le _ _
        _ ≤ 1 * (ε / (2 * C₁)) := by
          rw [hiso]; exact mul_le_mul (hUle _) (hH k hk) (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    have hC0' := hC0.ne'
    calc _ ≤ ‖q' • α‖ * ‖U q' * q' • (U k - 1)‖ := norm_mul_le _ _
      _ ≤ C₁ * (ε / (2 * C₁)) := by rw [hiso]; exact mul_le_mul hαC h1 (norm_nonneg _) hC0.le
      _ = ε / 2 := by field_simp
  refine ⟨N, by rw [hNval]; exact hN0le, ?_, ?_, ?_⟩
  · have hform : (fun σ => ((N⁻¹ : Mˣ) : M) * U σ * σ • (N : M)) =
        fun σ => ((N⁻¹ : Mˣ) : M) * ∑ q ∈ Q, ((σ * q) • α) * U (σ * q) := by
      funext σ; rw [hNval, mul_assoc, hτ σ]
    rw [hform]
    refine continuous_const.mul (continuous_finsetSum _ fun q _ => ?_)
    exact (hαcont.comp (continuous_mul_const q)).mul (hc.comp (continuous_mul_const q))
  · intro σ τ
    have hinv : σ • (N : M) * σ • ((N⁻¹ : Mˣ) : M) = 1 := by
      rw [← smul_mul', Units.mul_inv, smul_one]
    have key : ∀ a b c d e f : M, c * d = 1 → a * (b * e) * f = a * b * c * (d * e * f) := by
      intro a b c d e f h
      rw [show a * b * c * (d * e * f) = a * b * (c * d) * e * f by noncomm_ring, h]
      noncomm_ring
    rw [hcoc σ τ, mul_smul, smul_mul', smul_mul']
    exact key _ _ _ _ _ _ hinv
  · intro σ
    have e : ((N⁻¹ : Mˣ) : M) * U σ * σ • (N : M) - 1 =
        ((N⁻¹ : Mˣ) : M) * (U σ * σ • (N : M) - N) := by
      rw [mul_sub, Units.inv_mul, mul_assoc]
    rw [e]
    calc _ ≤ ‖((N⁻¹ : Mˣ) : M)‖ * ‖U σ * σ • (N : M) - N‖ := norm_mul_le _ _
      _ ≤ 1 * (ε / 2) :=
          mul_le_mul (norm_units_inv_le_one_of_norm_sub_one_lt N (by rw [hNval]; linarith))
            (by rw [hNval]; exact hdiff σ) (norm_nonneg _) zero_le_one
      _ = ε / 2 := one_mul _

end

theorem cocycleNearOneCoboundary_holds : cocycleNearOneCoboundary := by
  intro G _ _ _ _ _ M _ _ _ _ _ C₁ ε U hiso hT hc hcoc hU hε hC
  rcases hε.eq_or_lt with h0 | hpos
  · refine ⟨1, by simp [← h0], fun σ => ?_⟩
    have : U σ = 1 := by
      have := hU σ
      rw [← h0] at this
      exact sub_eq_zero.mp (norm_le_zero_iff.mp this)
    simp [this]
  have hC1 : 0 ≤ C₁ := by
    obtain ⟨α, -, -, hα, -⟩ := hT ⊤ (by simp) (by infer_instance)
    exact (norm_nonneg _).trans hα
  have hk : ∀ k : ℕ, ε / 2 ^ k ≤ ε := fun k => div_le_self hpos.le (one_le_pow₀ (by norm_num))
  have hg : ∀ k : ℕ, ε / 2 ^ k = ε * (1 / 2) ^ k := fun k => by
    rw [one_div_pow, ← div_eq_mul_one_div]
  have hstep : ∀ (k : ℕ) (P : Mˣ), isTwistedCocycleApprox U C₁ ε k P →
      ∃ N : Mˣ, ‖(N : M) - 1‖ ≤ C₁ * (ε / 2 ^ k) ∧ isTwistedCocycleApprox U C₁ ε (k + 1) (P * N) := by
    rintro k P ⟨hcP, hcocP, hbP, hP1⟩
    obtain ⟨N, hN1, hcN, hcocN, hbN⟩ := cocycle_averaging_step hiso hT hcP hcocP hbP
      (div_pos hpos (by positivity)) ((mul_le_mul_of_nonneg_left (hk k) hC1).trans_lt hC)
    have hVPN : cocycleTwistByUnit U (P * N) =
        fun σ => ((N⁻¹ : Mˣ) : M) * cocycleTwistByUnit U P σ * σ • (N : M) := by
      funext σ
      simp only [cocycleTwistByUnit, mul_inv_rev, Units.val_mul, smul_mul', mul_assoc]
    refine ⟨N, hN1, ?_⟩
    unfold isTwistedCocycleApprox
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hVPN]; exact hcN
    · rw [hVPN]; exact hcocN
    · intro σ
      rw [hVPN, pow_succ, ← div_div]
      exact hbN σ
    · have e : ((P * N : Mˣ) : M) - 1 = (P : M) * ((N : M) - 1) + ((P : M) - 1) := by
        rw [Units.val_mul]; noncomm_ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hP1)
      calc ‖(P : M) * ((N : M) - 1)‖ ≤ ‖(P : M)‖ * ‖(N : M) - 1‖ := norm_mul_le _ _
        _ ≤ 1 * (C₁ * ε) :=
            mul_le_mul (norm_le_one_of_norm_sub_one_le hP1 hC.le)
              (hN1.trans (mul_le_mul_of_nonneg_left (hk k) hC1)) (norm_nonneg _) zero_le_one
        _ = C₁ * ε := one_mul _
  choose! Nf hNf using hstep
  obtain ⟨P, hP0, hPs⟩ : ∃ P : ℕ → Mˣ, P 0 = 1 ∧ ∀ k, P (k + 1) = P k * Nf k (P k) :=
    ⟨fun k => Nat.rec (motive := fun _ => Mˣ) (1 : Mˣ) (fun k Pk => Pk * Nf k Pk) k, rfl,
      fun k => rfl⟩
  have htw1 : cocycleTwistByUnit U 1 = U := by funext σ; simp [cocycleTwistByUnit]
  have hI : ∀ k, isTwistedCocycleApprox U C₁ ε k (P k) := by
    intro k
    induction k with
    | zero =>
      rw [hP0]
      unfold isTwistedCocycleApprox
      rw [htw1]
      refine ⟨hc, hcoc, by simpa using hU, ?_⟩
      simp only [Units.val_one, sub_self, norm_zero]
      exact mul_nonneg hC1 hε
    | succ k ih =>
      rw [hPs]; exact (hNf k _ ih).2
  have hN : ∀ k, ‖(Nf k (P k) : M) - 1‖ ≤ C₁ * (ε / 2 ^ k) := fun k => (hNf k _ (hI k)).1
  have hPle : ∀ k, ‖(P k : M)‖ ≤ 1 := fun k => norm_le_one_of_norm_sub_one_le (hI k).2.2.2 hC.le
  have hdist : ∀ k, dist (P k : M) (P (k + 1) : M) ≤ (C₁ * ε) * (1 / 2) ^ k := by
    intro k
    rw [dist_eq_norm, hPs, Units.val_mul]
    have e : (P k : M) - P k * Nf k (P k) = -((P k : M) * ((Nf k (P k) : M) - 1)) := by
      noncomm_ring
    rw [e, norm_neg]
    calc _ ≤ ‖(P k : M)‖ * ‖(Nf k (P k) : M) - 1‖ := norm_mul_le _ _
      _ ≤ 1 * (C₁ * (ε / 2 ^ k)) := mul_le_mul (hPle k) (hN k) (norm_nonneg _) zero_le_one
      _ = C₁ * ε * (1 / 2) ^ k := by rw [one_mul, hg, mul_assoc]
  have hcs : CauchySeq (fun k => (P k : M)) :=
    cauchySeq_of_le_geometric (1 / 2) (C₁ * ε) (by norm_num) hdist
  obtain ⟨B0, hB0⟩ := cauchySeq_tendsto_of_complete hcs
  have hB01 : ‖B0 - 1‖ ≤ C₁ * ε :=
    le_of_tendsto' ((hB0.sub_const 1).norm) (fun k => (hI k).2.2.2)
  have hB0lt : ‖1 - B0‖ < 1 := by rw [norm_sub_rev]; linarith
  obtain ⟨B, hBv⟩ : ∃ B : Mˣ, (B : M) = B0 := ⟨Units.oneSub (1 - B0) hB0lt, by simp⟩
  refine ⟨B, by rw [hBv]; exact hB01, fun σ => ?_⟩
  have hbd : ∀ k, ‖U σ * σ • (P k : M) - P k‖ ≤ ε * (1 / 2) ^ k := by
    intro k
    have e : U σ * σ • (P k : M) - P k = P k * (cocycleTwistByUnit U (P k) σ - 1) := by
      simp only [cocycleTwistByUnit, mul_sub, mul_one, ← mul_assoc, Units.mul_inv, one_mul]
    rw [e, ← hg]
    calc _ ≤ ‖(P k : M)‖ * ‖cocycleTwistByUnit U (P k) σ - 1‖ := norm_mul_le _ _
      _ ≤ 1 * (ε / 2 ^ k) := mul_le_mul (hPle k) ((hI k).2.2.1 σ) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  have hlim : U σ * σ • B0 = B0 := by
    have hcont : Continuous (fun x : M => U σ * σ • x) :=
      continuous_const.mul (continuous_smul_of_norm_smul_eq hiso σ)
    have h1 : Tendsto (fun k => U σ * σ • (P k : M)) atTop (𝓝 (U σ * σ • B0)) :=
      (hcont.tendsto B0).comp hB0
    have h2 : Tendsto (fun k => U σ * σ • (P k : M) - P k) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) hbd ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num)).const_mul ε
    exact sub_eq_zero.mp (tendsto_nhds_unique (h1.sub hB0) h2)
  have hinv : σ • B0 * σ • ((B⁻¹ : Mˣ) : M) = 1 := by
    rw [← smul_mul', ← hBv, Units.mul_inv, smul_one]
  calc U σ = U σ * (σ • B0 * σ • ((B⁻¹ : Mˣ) : M)) := by rw [hinv, mul_one]
    _ = (U σ * σ • B0) * σ • ((B⁻¹ : Mˣ) : M) := by rw [mul_assoc]
    _ = (B : M) * σ • ((B⁻¹ : Mˣ) : M) := by rw [hlim, hBv]

end AbsoluteGrothendieck
