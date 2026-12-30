import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.SingleCluster
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.NewtonIdempotentLifting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.RootSplittingLemmas

open Polynomial

namespace AbsoluteGrothendieck

noncomputable section

open Classical

variable {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]

def prodXSubC {K : Type*} [Field K] (S : Multiset K) : K[X] := (S.map (fun a => X - C a)).prod

def nearRoots {K : Type*} [NormedField K] (P : K[X]) (a1 : K) (μ : ℝ) : Multiset K :=
  P.roots.filter (fun a => ‖a - a1‖ < μ)

def farRoots {K : Type*} [NormedField K] (P : K[X]) (a1 : K) (μ : ℝ) : Multiset K :=
  P.roots.filter (fun a => μ ≤ ‖a - a1‖)

theorem prod_near_far [IsAlgClosed K] {P : K[X]} (hP : P.Monic) (a1 : K) (μ : ℝ) :
    prodXSubC (nearRoots P a1 μ) * prodXSubC (farRoots P a1 μ) = P := by
  have hfar : farRoots P a1 μ = P.roots.filter (fun a => ¬ ‖a - a1‖ < μ) :=
    Multiset.filter_congr (fun a _ => not_lt.symm)
  unfold prodXSubC
  rw [← Multiset.prod_add, ← Multiset.map_add, hfar, nearRoots, Multiset.filter_add_not]
  exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq hP IsAlgClosed.card_roots_eq_natDegree


theorem prodX_monic (S : Multiset K) : (prodXSubC S).Monic :=
  monic_multiset_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)

theorem prodX_deg (S : Multiset K) : (prodXSubC S).natDegree = Multiset.card S :=
  natDegree_multiset_prod_X_sub_C_eq_card S

theorem norm_aeval_prodXSubC {a1 : K} {μ : ℝ} (s : Multiset K) (h : ∀ a ∈ s, ‖a - a1‖ = μ) :
    ‖aeval a1 (prodXSubC s)‖ = μ ^ Multiset.card s := by
  induction s using Multiset.induction_on with
  | empty => simp [prodXSubC]
  | cons a s ih =>
    have ha : ‖a - a1‖ = μ := h a (by simp)
    have hs := ih (fun b hb => h b (by simp [hb]))
    unfold prodXSubC at hs ⊢
    rw [Multiset.map_cons, Multiset.prod_cons, map_mul, norm_mul, hs, Multiset.card_cons,
      pow_succ']
    congr 1
    rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, norm_sub_rev, ha]

theorem nearRoots_farRoots_spec [IsAlgClosed K] {P : K[X]} (hP : P.Monic) {ε : ℝ} (hε0 : 0 ≤ ε) {a1 aj : K}
    (h1 : a1 ∈ P.roots) (hmax : ∀ a ∈ P.roots, ‖a - a1‖ ≤ ‖aj - a1‖)
    (hsplit : ε < ‖aj - a1‖ ^ P.natDegree) :
    0 < P.natDegree ∧ 0 < ‖aj - a1‖ ∧ a1 ∈ nearRoots P a1 ‖aj - a1‖ ∧
      (∀ a ∈ nearRoots P a1 ‖aj - a1‖, ‖a - a1‖ < ‖aj - a1‖) ∧
      (∀ a ∈ farRoots P a1 ‖aj - a1‖, ‖a - a1‖ = ‖aj - a1‖) ∧
      Multiset.card (nearRoots P a1 ‖aj - a1‖) + Multiset.card (farRoots P a1 ‖aj - a1‖) =
        P.natDegree := by
  have hm : 0 < P.natDegree :=
    lt_of_lt_of_le (Multiset.card_pos_iff_exists_mem.mpr ⟨a1, h1⟩) (card_roots' P)
  have hμ : 0 < ‖aj - a1‖ := by
    by_contra hc
    have h0 : ‖aj - a1‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
    rw [h0, zero_pow hm.ne'] at hsplit
    linarith
  refine ⟨hm, hμ, Multiset.mem_filter.mpr ⟨h1, by simpa using hμ⟩,
    fun a ha => (Multiset.mem_filter.mp ha).2,
    fun a ha => le_antisymm (hmax a (Multiset.mem_filter.mp ha).1) (Multiset.mem_filter.mp ha).2,
    ?_⟩
  have := congrArg natDegree (prod_near_far hP a1 ‖aj - a1‖)
  rwa [Monic.natDegree_mul (prodX_monic _) (prodX_monic _), prodX_deg,
    prodX_deg] at this

theorem weightedCoeffBound_root_splitting [IsUltrametricDist K] [IsAlgClosed K] {S1 S2 : Multiset K} {a1 : K} {μ : ℝ}
    (hμ : 0 < μ) (h1 : a1 ∈ S1) (hS1 : ∀ a ∈ S1, ‖a - a1‖ < μ)
    (hS2 : ∀ a ∈ S2, ‖a - a1‖ = μ) :
    ∃ (hT nq : K[X]) (θ0 : ℝ), 0 ≤ θ0 ∧ θ0 < 1 ∧
      1 - C (aeval a1 (prodXSubC S2))⁻¹ * (prodXSubC S2).comp (X + C a1) = X * hT ∧
      (prodXSubC S1).comp (X + C a1) = X ^ Multiset.card S1 + nq ∧
      weightedCoeffBound (C (aeval a1 (prodXSubC S2))⁻¹ * (prodXSubC S2).comp (X + C a1)) 1 μ ∧
      weightedCoeffBound hT μ⁻¹ μ ∧ weightedCoeffBound nq (θ0 * μ ^ Multiset.card S1) μ := by
  have hr : ‖aeval a1 (prodXSubC S2)‖ = μ ^ Multiset.card S2 := norm_aeval_prodXSubC S2 hS2
  have hr0 : aeval a1 (prodXSubC S2) ≠ 0 := by
    intro h
    rw [h, norm_zero] at hr
    exact (pow_ne_zero _ hμ.ne') hr.symm
  have hre : eval a1 (prodXSubC S2) = aeval a1 (prodXSubC S2) := by rw [coe_aeval_eq_eval]
  generalize aeval a1 (prodXSubC S2) = r at hr hr0 hre ⊢
  have hwbR : weightedCoeffBound ((prodXSubC S2).comp (X + C a1)) (μ ^ Multiset.card S2) μ := by
    have hRs : (prodXSubC S2).comp (X + C a1) = (S2.map (fun a => X + C (a1 - a))).prod := by
      rw [prodXSubC, multiset_prod_comp, Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro a _
      simp only [Function.comp_apply]
      rw [sub_comp, X_comp, C_comp, C_sub]
      ring
    rw [hRs]
    have := weightedCoeffBound_prod hμ.le (S2.map (fun a => X + C (a1 - a))) (A := μ) (by
      intro p hp
      obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hp
      exact weightedCoeffBound_X_add_C hμ.le (by rw [norm_sub_rev, hS2 a ha]))
    simpa using this
  have hR0 : ((prodXSubC S2).comp (X + C a1)).coeff 0 = r := by
    rw [coeff_zero_eq_eval_zero, eval_comp]
    simp only [eval_add, eval_X, eval_C, zero_add]
    exact hre
  generalize (prodXSubC S2).comp (X + C a1) = Rs at hwbR hR0 ⊢
  have hwbF : weightedCoeffBound (C r⁻¹ * Rs) 1 μ := by
    refine weightedCoeffBound_mono (weightedCoeffBound_C_mul r⁻¹ hwbR) (le_of_eq ?_)
    rw [norm_inv, hr, inv_mul_cancel₀ (pow_ne_zero _ hμ.ne')]
  have hX : 1 - C r⁻¹ * Rs = X * divX (1 - C r⁻¹ * Rs) := by
    have h0 : (1 - C r⁻¹ * Rs).coeff 0 = 0 := by
      rw [coeff_sub, coeff_one_zero, coeff_C_mul, hR0, inv_mul_cancel₀ hr0, sub_self]
    have := X_mul_divX_add (1 - C r⁻¹ * Rs)
    rw [h0, C_0, add_zero] at this
    exact this.symm
  have hwbH : weightedCoeffBound (divX (1 - C r⁻¹ * Rs)) μ⁻¹ μ := by
    intro i
    rw [coeff_divX, coeff_sub, coeff_one, if_neg (Nat.succ_ne_zero i), zero_sub, norm_neg,
      show μ⁻¹ = 1 / μ from inv_eq_one_div μ, le_div_iff₀ hμ]
    calc ‖(C r⁻¹ * Rs).coeff (i + 1)‖ * μ ^ i * μ = ‖(C r⁻¹ * Rs).coeff (i + 1)‖ * μ ^ (i + 1) := by
          ring
      _ ≤ 1 := hwbF (i + 1)
  have hQm := prodX_monic S1
  have hQroots : (prodXSubC S1).roots = S1 := roots_multiset_prod_X_sub_C S1
  have hQdeg := prodX_deg S1
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image S1.toFinset (fun a => ‖a - a1‖)
    ⟨a1, Multiset.mem_toFinset.mpr h1⟩
  have hν : ‖b - a1‖ < μ := hS1 b (Multiset.mem_toFinset.mp hb)
  have hroots : ∀ c ∈ (prodXSubC S1).roots, ‖c - a1‖ ≤ ‖b - a1‖ := by
    intro c hc
    rw [hQroots] at hc
    exact hbmax c (Multiset.mem_toFinset.mpr hc)
  have hθ0 : 0 ≤ ‖b - a1‖ / μ := div_nonneg (norm_nonneg _) hμ.le
  have hθ1 : ‖b - a1‖ / μ < 1 := (div_lt_one hμ).mpr hν
  have hqm : ((prodXSubC S1).comp (X + C a1)).Monic := hQm.comp_X_add_C a1
  have hqdeg : ((prodXSubC S1).comp (X + C a1)).natDegree = Multiset.card S1 := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hQdeg]
  refine ⟨divX (1 - C r⁻¹ * Rs), (prodXSubC S1).comp (X + C a1) - X ^ Multiset.card S1,
    ‖b - a1‖ / μ, hθ0, hθ1, hX, by ring, hwbF, hwbH, ?_⟩
  intro i
  rcases lt_or_ge i (Multiset.card S1) with hik | hik
  · have hj := norm_coeff_comp_X_add_C_le hQm a1 hroots (k := Multiset.card S1 - i) (by omega)
    rw [hQdeg, Nat.sub_sub_self hik.le] at hj
    have hμk : μ ^ Multiset.card S1 = μ ^ (Multiset.card S1 - i) * μ ^ i := by
      rw [← pow_add, Nat.sub_add_cancel hik.le]
    calc ‖((prodXSubC S1).comp (X + C a1) - X ^ Multiset.card S1).coeff i‖ * μ ^ i
        = ‖((prodXSubC S1).comp (X + C a1)).coeff i‖ * μ ^ i := by
          rw [coeff_sub, coeff_X_pow, if_neg (by omega), sub_zero]
      _ ≤ ‖b - a1‖ ^ (Multiset.card S1 - i) * μ ^ i :=
          mul_le_mul_of_nonneg_right hj (pow_nonneg hμ.le _)
      _ = (‖b - a1‖ / μ) ^ (Multiset.card S1 - i) * μ ^ Multiset.card S1 := by
          rw [hμk, div_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hμ.ne')]
      _ ≤ ‖b - a1‖ / μ * μ ^ Multiset.card S1 :=
          mul_le_mul_of_nonneg_right (pow_le_of_le_one hθ0 hθ1.le (by omega))
            (pow_nonneg hμ.le _)
  · have h0 : ((prodXSubC S1).comp (X + C a1) - X ^ Multiset.card S1).coeff i = 0 := by
      rcases hik.eq_or_lt with h | h
      · rw [← h, coeff_sub, coeff_X_pow_self, ← hqdeg, hqm.coeff_natDegree, sub_self]
      · rw [coeff_sub, coeff_X_pow, if_neg (by omega), sub_zero]
        exact coeff_eq_zero_of_natDegree_lt (by omega)
    rw [h0, norm_zero, zero_mul]
    exact mul_nonneg hθ0 (pow_nonneg hμ.le _)

section step

variable [IsUltrametricDist K] [IsAlgClosed K] [IsUltrametricDist B] [CompleteSpace B]

theorem farFactor_powerBounded_and_approx_idempotent {U e0 : B →L[K] B} (hU : ‖U‖ ≤ 1) (he0 : IsIdempotentElem e0)
    (hUe0 : Commute U e0) {P : K[X]} (hP : P.Monic) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hgr : hasPowerGrowthLe (aeval U P * e0) ε) {a1 aj : K} (h1 : a1 ∈ P.roots) (hj : aj ∈ P.roots)
    (hmax : ∀ a ∈ P.roots, ‖a - a1‖ ≤ ‖aj - a1‖) (hsplit : ε < ‖aj - a1‖ ^ P.natDegree) :
    hasPowerGrowthLe ((aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹ •
        aeval U (prodXSubC (farRoots P a1 ‖aj - a1‖)) * e0) 1 ∧
      ∃ θ : ℝ, θ < 1 ∧ hasPowerGrowthLe ((aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹ •
          aeval U (prodXSubC (farRoots P a1 ‖aj - a1‖)) *
        (1 - (aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹ •
          aeval U (prodXSubC (farRoots P a1 ‖aj - a1‖))) * e0) θ := by
  obtain ⟨hm, hμ, h1n, hnear, hfar, hkl⟩ := nearRoots_farRoots_spec hP hε0 h1 hmax hsplit
  obtain ⟨hT, nq, θ0, hθ0, hθ1, hX, hq, hwbF, hwbH, hwbN⟩ := weightedCoeffBound_root_splitting hμ h1n hnear hfar
  have hr := norm_aeval_prodXSubC _ hfar
  have hTe : hasPowerGrowthLe (subScalarContinuousLinearMap U a1 * e0) ‖aj - a1‖ :=
    powerGrowth_sub_of_one_cluster he0 hUe0 hP hm a1 hmax hμ le_rfl hε0 hsplit hgr
  have hcT : Commute (subScalarContinuousLinearMap U a1) e0 := (isInBicommutant_sub' hUe0 a1).2.1
  have hk0 : 0 < Multiset.card (nearRoots P a1 ‖aj - a1‖) :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨a1, h1n⟩
  have hPs : P.comp (X + C a1) = (prodXSubC (nearRoots P a1 ‖aj - a1‖)).comp (X + C a1) *
      (prodXSubC (farRoots P a1 ‖aj - a1‖)).comp (X + C a1) := by
    rw [← mul_comp, prod_near_far hP]
  have hFop : (aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹ •
      aeval U (prodXSubC (farRoots P a1 ‖aj - a1‖)) =
      aeval (subScalarContinuousLinearMap U a1) (C (aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹ *
        (prodXSubC (farRoots P a1 ‖aj - a1‖)).comp (X + C a1)) := by
    rw [map_mul, aeval_C, aeval_subScalar_comp_X_add_C, Algebra.smul_def]
  rw [hFop]
  generalize hfT : C (aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹ *
      (prodXSubC (farRoots P a1 ‖aj - a1‖)).comp (X + C a1) = fT at hX hwbF
  rw [hq] at hPs
  generalize (prodXSubC (farRoots P a1 ‖aj - a1‖)).comp (X + C a1) = Rs at hPs hfT
  generalize aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)) = r at hr hfT
  generalize Multiset.card (farRoots P a1 ‖aj - a1‖) = l at hr hkl
  generalize Multiset.card (nearRoots P a1 ‖aj - a1‖) = k at hk0 hkl hPs hwbN
  generalize ‖aj - a1‖ = μ at hμ hTe hsplit hr hwbF hwbH hwbN
  subst hfT
  refine ⟨gr_poly he0 hcT hμ.le hTe hwbF, ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hX0 : (C r⁻¹ * Rs : K[X]) * (1 - C r⁻¹ * Rs) = C r⁻¹ * Rs * (X * hT) := by rw [hX]
  have hwbX : weightedCoeffBound (C r⁻¹ * Rs * (1 - C r⁻¹ * Rs)) 1 μ := by
    rw [hX0]
    have := weightedCoeffBound_mul hμ.le hwbF (weightedCoeffBound_mul hμ.le (weightedCoeffBound_X hμ.le) hwbH)
    rwa [mul_inv_cancel₀ hμ.ne', one_mul] at this
  rw [show ∀ f : K[X], aeval (subScalarContinuousLinearMap U a1) f * (1 - aeval (subScalarContinuousLinearMap U a1) f) =
      aeval (subScalarContinuousLinearMap U a1) (f * (1 - f)) from fun f => by rw [map_mul, map_sub, map_one]]
  have hgX := gr_poly he0 hcT hμ.le hTe hwbX
  have hid : (C r⁻¹ * Rs * (1 - C r⁻¹ * Rs)) ^ (k' + 1) =
      C r⁻¹ * ((C r⁻¹ * Rs) ^ k' * hT ^ (k' + 1)) * P.comp (X + C a1) +
        -((C r⁻¹ * Rs) ^ k' * hT ^ (k' + 1) * (C r⁻¹ * Rs) * nq) := by
    rw [hX, hPs]
    ring
  have hcP : Commute e0 (aeval U P) := commute_aeval_of_commute₃ hUe0.symm P
  have hXk : (aeval (subScalarContinuousLinearMap U a1) (C r⁻¹ * Rs * (1 - C r⁻¹ * Rs)) * e0) ^ (k' + 1) =
      aeval (subScalarContinuousLinearMap U a1) (C r⁻¹ * ((C r⁻¹ * Rs) ^ k' * hT ^ (k' + 1))) * e0 *
          (aeval U P * e0) +
        (-1 : K) • (aeval (subScalarContinuousLinearMap U a1) ((C r⁻¹ * Rs) ^ k' * hT ^ (k' + 1) * (C r⁻¹ * Rs) * nq) *
          e0) := by
    rw [mul_idem_pow he0 (commute_aeval_of_commute₃ hcT.symm _).symm, ← map_pow, hid, map_add,
      map_mul, aeval_subScalar_comp_X_add_C, map_neg, add_mul, neg_mul, neg_one_smul]
    congr 1
    simp only [mul_assoc]
    rw [← mul_assoc e0 (aeval U P) e0, hcP.eq, mul_assoc, he0.eq]
  have hGT := isInBicommutant_sub' hUe0 a1
  have hG0 := isInBicommutant_e0 hUe0
  have hA := gr_poly he0 hcT hμ.le hTe (weightedCoeffBound_C_mul r⁻¹ (weightedCoeffBound_mul hμ.le
    (weightedCoeffBound_pow hμ.le hwbF k') (weightedCoeffBound_pow hμ.le hwbH (k' + 1))))
  have hB := gr_poly he0 hcT hμ.le hTe (weightedCoeffBound_mul hμ.le (weightedCoeffBound_mul hμ.le
    (weightedCoeffBound_mul hμ.le (weightedCoeffBound_pow hμ.le hwbF k') (weightedCoeffBound_pow hμ.le hwbH (k' + 1))) hwbF)
    hwbN)
  have hμi : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ.le
  have hs1 := hasPowerGrowthLe_mul (isInBicommutant_comm (isInBicommutant_mul (isInBicommutant_aeval hGT _) hG0)
    (isInBicommutant_mul (isInBicommutant_aeval (isInBicommutant_U hUe0) P) hG0)) hA hgr
    (mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg zero_le_one _) (pow_nonneg hμi _))) hε0
  have hs2 := hasPowerGrowthLe_smul (-1 : K) hB
  have hsum := hasPowerGrowthLe_add (isInBicommutant_comm (isInBicommutant_mul (isInBicommutant_mul (isInBicommutant_aeval hGT _) hG0)
    (isInBicommutant_mul (isInBicommutant_aeval (isInBicommutant_U hUe0) P) hG0))
    (isInBicommutant_smul _ (isInBicommutant_mul (isInBicommutant_aeval hGT _) hG0))) hs1 hs2
    (mul_nonneg (mul_nonneg (norm_nonneg _) (mul_nonneg (pow_nonneg zero_le_one _)
      (pow_nonneg hμi _))) hε0)
    (mul_nonneg (norm_nonneg _) (weightedCoeffBound_nonneg hμ.le (weightedCoeffBound_mul hμ.le (weightedCoeffBound_mul hμ.le
      (weightedCoeffBound_mul hμ.le (weightedCoeffBound_pow hμ.le hwbF k') (weightedCoeffBound_pow hμ.le hwbH (k' + 1))) hwbF)
      hwbN)))
  rw [← hXk] at hsum
  have hlt1 : ‖r⁻¹‖ * (1 ^ k' * μ⁻¹ ^ (k' + 1)) * ε < 1 := by
    rw [norm_inv, hr, one_pow, one_mul, inv_pow, ← mul_inv, ← pow_add,
      show l + (k' + 1) = P.natDegree by omega, inv_mul_eq_div]
    exact (div_lt_one (pow_pos hμ _)).mpr hsplit
  have hlt2 : ‖(-1 : K)‖ * (1 ^ k' * μ⁻¹ ^ (k' + 1) * 1 * (θ0 * μ ^ (k' + 1))) < 1 := by
    rw [norm_neg, norm_one, one_mul, one_pow, one_mul, mul_one, inv_pow, mul_comm θ0,
      ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hμ.ne'), one_mul]
    exact hθ1
  set t := max (max (‖r⁻¹‖ * (1 ^ k' * μ⁻¹ ^ (k' + 1)) * ε)
    (‖(-1 : K)‖ * (1 ^ k' * μ⁻¹ ^ (k' + 1) * 1 * (θ0 * μ ^ (k' + 1))))) (1 / 2) with ht
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have ht1 : t < 1 := max_lt (max_lt hlt1 hlt2) (by norm_num)
  refine ⟨t ^ ((1 : ℝ) / ((k' + 1 : ℕ) : ℝ)), Real.rpow_lt_one ht0.le ht1 (by positivity), ?_⟩
  exact hasPowerGrowthLe_of_pow (Nat.succ_pos k') hgX
    (hasPowerGrowthLe_mono hsum (le_trans (mul_nonneg (mul_nonneg (norm_nonneg _)
      (mul_nonneg (pow_nonneg zero_le_one _) (pow_nonneg hμi _))) hε0) (le_max_left _ _))
      (le_max_left _ _)) ht0


theorem exists_idempotent_splitting_near_far_roots {U e0 : B →L[K] B} (hU : ‖U‖ ≤ 1) (he0 : IsIdempotentElem e0)
    (hUe0 : Commute U e0) {P : K[X]} (hP : P.Monic) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hgr : hasPowerGrowthLe (aeval U P * e0) ε) {a1 aj : K} (h1 : a1 ∈ P.roots) (hj : aj ∈ P.roots)
    (hmax : ∀ a ∈ P.roots, ‖a - a1‖ ≤ ‖aj - a1‖) (hsplit : ε < ‖aj - a1‖ ^ P.natDegree) :
    ∃ e : B →L[K] B, IsIdempotentElem e ∧ e * e0 = e ∧
      (∀ T : B →L[K] B, Commute T U → Commute T e0 → Commute T e) ∧
      hasPowerGrowthLe (aeval U (prodXSubC (nearRoots P a1 ‖aj - a1‖)) * e)
        (ε / ‖aj - a1‖ ^ Multiset.card (farRoots P a1 ‖aj - a1‖)) ∧
      hasPowerGrowthLe (aeval U (prodXSubC (farRoots P a1 ‖aj - a1‖)) * (e0 - e))
        (ε / ‖aj - a1‖ ^ Multiset.card (nearRoots P a1 ‖aj - a1‖)) := by
  obtain ⟨hF1, θ, hθ, hFt⟩ := farFactor_powerBounded_and_approx_idempotent hU he0 hUe0 hP hε0 hgr h1 hj hmax hsplit
  obtain ⟨hm, hμ, h1n, hnear, hfar, hkl⟩ := nearRoots_farRoots_spec hP hε0 h1 hmax hsplit
  obtain ⟨hT, nq, θ0, hθ0, hθ1, hX, hq, hwbF, hwbH, hwbN⟩ := weightedCoeffBound_root_splitting hμ h1n hnear hfar
  have hr := norm_aeval_prodXSubC _ hfar
  have hTe : hasPowerGrowthLe (subScalarContinuousLinearMap U a1 * e0) ‖aj - a1‖ :=
    powerGrowth_sub_of_one_cluster he0 hUe0 hP hm a1 hmax hμ le_rfl hε0 hsplit hgr
  have hk0 : 0 < Multiset.card (nearRoots P a1 ‖aj - a1‖) :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨a1, h1n⟩
  have hGU := isInBicommutant_U hUe0
  have hG0 := isInBicommutant_e0 hUe0
  have hGT := isInBicommutant_sub' hUe0 a1
  have hcT : Commute (subScalarContinuousLinearMap U a1) e0 := hGT.2.1
  have hPQR : aeval U P = aeval U (prodXSubC (nearRoots P a1 ‖aj - a1‖)) *
      aeval U (prodXSubC (farRoots P a1 ‖aj - a1‖)) := by
    rw [← map_mul, prod_near_far hP]
  have hFop : (aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹ •
      aeval U (prodXSubC (farRoots P a1 ‖aj - a1‖)) =
      aeval (subScalarContinuousLinearMap U a1) (C (aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹ *
        (prodXSubC (farRoots P a1 ‖aj - a1‖)).comp (X + C a1)) := by
    rw [map_mul, aeval_C, aeval_subScalar_comp_X_add_C, Algebra.smul_def]
  have hQo : aeval U (prodXSubC (nearRoots P a1 ‖aj - a1‖)) =
      subScalarContinuousLinearMap U a1 ^ Multiset.card (nearRoots P a1 ‖aj - a1‖) + aeval (subScalarContinuousLinearMap U a1) nq := by
    rw [← aeval_subScalar_comp_X_add_C U a1, hq, map_add, map_pow, aeval_X]
  have h1F : 1 - (aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹ •
      aeval U (prodXSubC (farRoots P a1 ‖aj - a1‖)) =
      subScalarContinuousLinearMap U a1 * aeval (subScalarContinuousLinearMap U a1) hT := by
    rw [hFop, ← map_one (aeval (R := K) (subScalarContinuousLinearMap U a1)), ← map_sub, hX, map_mul, aeval_X]
  have hGF := isInBicommutant_smul (aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹
    (isInBicommutant_aeval hGU (prodXSubC (farRoots P a1 ‖aj - a1‖)))
  have hGQ := isInBicommutant_aeval hGU (prodXSubC (nearRoots P a1 ‖aj - a1‖))
  have hGR := isInBicommutant_aeval hGU (prodXSubC (farRoots P a1 ‖aj - a1‖))
  have hGP := isInBicommutant_aeval hGU P
  have hGH := isInBicommutant_aeval hGT hT
  have hGN := isInBicommutant_aeval hGT nq
  obtain ⟨e, he, hee0, hcomm, ⟨Y1, hY1c, hY1, hY1g⟩, ⟨Y2, hY2c, hY2, hY2g⟩⟩ :=
    exists_idempotent_lift_newton he0 (isInBicommutant_comm hGF hG0) hF1 hθ hFt
  have hGe := isInBicommutant_of hGF hG0 hcomm
  have hGY1 := isInBicommutant_of hGF hG0 hY1c
  have hGY2 := isInBicommutant_of hGF hG0 hY2c
  have he0e : e0 * e = e := by rw [(isInBicommutant_comm hG0 hGe).eq, hee0]
  refine ⟨e, he, hee0, fun S h1' h2' => (hGe.2.2 S h1' h2').symm, ?_, ?_⟩
  · have h3 : Y1 * ((aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹ •
        aeval U (prodXSubC (farRoots P a1 ‖aj - a1‖)) * e) = e := by
      rw [← mul_assoc]; exact hY1
    have hid : aeval U (prodXSubC (nearRoots P a1 ‖aj - a1‖)) * e =
        (aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹ • (Y1 * aeval U P * e) := by
      rw [hPQR]
      simp only [mul_assoc]
      rw [(isInBicommutant_comm hGY1 hGQ).left_comm, ← mul_smul_comm, ← mul_smul_comm, ← smul_mul_assoc,
        h3]
    rw [hid, show ε / ‖aj - a1‖ ^ Multiset.card (farRoots P a1 ‖aj - a1‖) =
      ‖(aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)))⁻¹‖ * (1 * ε) by
        rw [norm_inv, hr, one_mul, div_eq_inv_mul]]
    exact hasPowerGrowthLe_smul _ (hasPowerGrowthLe_mul_mul_idempotent he (isInBicommutant_comm hGY1 hGe) (isInBicommutant_comm hGP hGe)
      (isInBicommutant_comm hGY1 hGP) hY1g
      (gr_restrict he he0 he0e (isInBicommutant_comm hGP hG0) (isInBicommutant_comm hGP hGe) hε0 hgr)
      zero_le_one hε0)
  · generalize aeval a1 (prodXSubC (farRoots P a1 ‖aj - a1‖)) = r at h1F hY2 hGF
    generalize aeval U (prodXSubC (farRoots P a1 ‖aj - a1‖)) = Ro at h1F hY2 hGF hGR hPQR ⊢
    generalize aeval U (prodXSubC (nearRoots P a1 ‖aj - a1‖)) = Qo at hPQR hQo hGQ
    generalize aeval U P = Po at hPQR hgr hGP
    generalize Multiset.card (nearRoots P a1 ‖aj - a1‖) = k at hQo hk0 hwbN ⊢
    generalize ‖aj - a1‖ = μ at hμ hTe hwbH hwbN ⊢
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    set e' := e0 - e with he'def
    have hGe' : isInBicommutant U e0 e' := isInBicommutant_sub hG0 hGe
    have he' : IsIdempotentElem e' := by
      show (e0 - e) * (e0 - e) = e0 - e
      rw [sub_mul, mul_sub, mul_sub, he0.eq, he.eq, hee0, he0e, sub_self, sub_zero]
    have he'e0 : e0 * e' = e' := by rw [he'def, mul_sub, he0.eq, he0e]
    have hGF1 := isInBicommutant_sub isInBicommutant_one hGF
    have hA : ∀ j : ℕ, (Y2 * (1 - r⁻¹ • Ro)) ^ j * e' = e' := by
      intro j
      induction j with
      | zero => rw [pow_zero, one_mul]
      | succ j ih => rw [pow_succ, mul_assoc, hY2, ih]
    have hMT : Y2 ^ (k' + 1) * aeval (subScalarContinuousLinearMap U a1) hT ^ (k' + 1) * subScalarContinuousLinearMap U a1 ^ (k' + 1) =
        (Y2 * (1 - r⁻¹ • Ro)) ^ (k' + 1) := by
      rw [(isInBicommutant_comm hGY2 hGF1).mul_pow, h1F, (isInBicommutant_comm hGT hGH).mul_pow, mul_assoc,
        (isInBicommutant_comm (isInBicommutant_pow hGH _) (isInBicommutant_pow hGT _)).eq]
    have hMQ : Y2 ^ (k' + 1) * aeval (subScalarContinuousLinearMap U a1) hT ^ (k' + 1) * Qo * e' =
        (1 - -(Y2 ^ (k' + 1) * aeval (subScalarContinuousLinearMap U a1) hT ^ (k' + 1) *
          aeval (subScalarContinuousLinearMap U a1) nq)) * e' := by
      rw [hQo, mul_add, add_mul, hMT, hA, sub_neg_eq_add, add_mul, one_mul]
    have hGM := isInBicommutant_mul (isInBicommutant_pow hGY2 (k' + 1)) (isInBicommutant_pow hGH (k' + 1))
    have hGZ := isInBicommutant_neg (isInBicommutant_mul hGM hGN)
    have hY2e' : hasPowerGrowthLe (Y2 ^ (k' + 1) * e') 1 := by
      have := hasPowerGrowthLe_pow hY2g (k' + 1)
      rwa [one_pow, mul_idem_pow he' (isInBicommutant_comm hGY2 hGe')] at this
    have hHN : hasPowerGrowthLe (aeval (subScalarContinuousLinearMap U a1) hT ^ (k' + 1) * aeval (subScalarContinuousLinearMap U a1) nq * e0)
        θ0 := by
      have := gr_poly he0 hcT hμ.le hTe (weightedCoeffBound_mono (weightedCoeffBound_mul hμ.le
        (weightedCoeffBound_pow hμ.le hwbH (k' + 1)) hwbN) (le_of_eq (by
          rw [inv_pow, mul_comm θ0, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hμ.ne'),
            one_mul])))
      rwa [map_mul, map_pow] at this
    have hGHN := isInBicommutant_mul (isInBicommutant_pow hGH (k' + 1)) hGN
    have hZg : hasPowerGrowthLe (-(Y2 ^ (k' + 1) * aeval (subScalarContinuousLinearMap U a1) hT ^ (k' + 1) *
        aeval (subScalarContinuousLinearMap U a1) nq) * e') θ0 := by
      have := hasPowerGrowthLe_smul (-1 : K) (hasPowerGrowthLe_mul_mul_idempotent he' (isInBicommutant_comm (isInBicommutant_pow hGY2 _) hGe')
        (isInBicommutant_comm hGHN hGe') (isInBicommutant_comm (isInBicommutant_pow hGY2 _) hGHN) hY2e'
        (gr_restrict he' he0 he'e0 (isInBicommutant_comm hGHN hG0) (isInBicommutant_comm hGHN hGe') hθ0
          hHN) zero_le_one hθ0)
      rwa [norm_neg, norm_one, one_mul, one_mul, neg_one_smul, ← neg_mul, ← mul_assoc] at this
    obtain ⟨Y3, hY3c, hY3, hY3g⟩ := exists_neumann_series_on_idempotent he' (isInBicommutant_comm hGZ hGe') hθ1 hZg
    have hGY3 := isInBicommutant_of hGZ hGe' hY3c
    have hY3' : Y3 * (Y2 ^ (k' + 1) * (aeval (subScalarContinuousLinearMap U a1) hT ^ (k' + 1) * (Qo * e'))) =
        e' := by
      rw [mul_assoc Y3, ← hMQ] at hY3
      simpa only [mul_assoc] using hY3
    have hfin : Ro * e' = Y3 * Y2 ^ (k' + 1) * aeval (subScalarContinuousLinearMap U a1) hT ^ (k' + 1) * Po * e' := by
      conv_lhs => rw [← hY3']
      rw [hPQR]
      simp only [mul_assoc]
      rw [(isInBicommutant_comm hGR hGY3).left_comm, (isInBicommutant_comm hGR (isInBicommutant_pow hGY2 _)).left_comm,
        (isInBicommutant_comm hGR (isInBicommutant_pow hGH _)).left_comm, (isInBicommutant_comm hGR hGQ).left_comm]
    rw [hfin, show ε / μ ^ (k' + 1) = 1 * 1 * μ⁻¹ ^ (k' + 1) * ε by
      rw [inv_pow, one_mul, one_mul, div_eq_inv_mul]]
    have hHk : hasPowerGrowthLe (aeval (subScalarContinuousLinearMap U a1) hT ^ (k' + 1) * e0) (μ⁻¹ ^ (k' + 1)) := by
      have := gr_poly he0 hcT hμ.le hTe (weightedCoeffBound_pow hμ.le hwbH (k' + 1))
      rwa [map_pow] at this
    have hGY2k := isInBicommutant_pow hGY2 (k' + 1)
    have hGHk := isInBicommutant_pow hGH (k' + 1)
    have hμi : 0 ≤ μ⁻¹ ^ (k' + 1) := pow_nonneg (inv_nonneg.mpr hμ.le) _
    exact hasPowerGrowthLe_mul_mul_idempotent he' (isInBicommutant_comm (isInBicommutant_mul (isInBicommutant_mul hGY3 hGY2k) hGHk) hGe')
      (isInBicommutant_comm hGP hGe') (isInBicommutant_comm (isInBicommutant_mul (isInBicommutant_mul hGY3 hGY2k) hGHk) hGP)
      (hasPowerGrowthLe_mul_mul_idempotent he' (isInBicommutant_comm (isInBicommutant_mul hGY3 hGY2k) hGe') (isInBicommutant_comm hGHk hGe')
        (isInBicommutant_comm (isInBicommutant_mul hGY3 hGY2k) hGHk)
        (hasPowerGrowthLe_mul_mul_idempotent he' (isInBicommutant_comm hGY3 hGe') (isInBicommutant_comm hGY2k hGe')
          (isInBicommutant_comm hGY3 hGY2k) hY3g hY2e' zero_le_one zero_le_one)
        (gr_restrict he' he0 he'e0 (isInBicommutant_comm hGHk hG0) (isInBicommutant_comm hGHk hGe') hμi
          hHk)
        (by norm_num) hμi)
      (gr_restrict he' he0 he'e0 (isInBicommutant_comm hGP hG0) (isInBicommutant_comm hGP hGe') hε0 hgr)
      (mul_nonneg (by norm_num) hμi) hε0

end step

end

end AbsoluteGrothendieck
