import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.RootClusterSplitting.Basic

open Polynomial

namespace AbsoluteGrothendieck

noncomputable section

variable {K B : Type*} [NontriviallyNormedField K] [NormedAddCommGroup B] [NormedSpace K B]

theorem norm_multiset_prod_le_pow_card {t : Multiset K} {μ : ℝ} (hμ : 0 ≤ μ) (h : ∀ b ∈ t, ‖b‖ ≤ μ) :
    ‖t.prod‖ ≤ μ ^ Multiset.card t := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ']
    exact mul_le_mul (h b (Multiset.mem_cons_self b t))
      (ih fun c hc => h c (Multiset.mem_cons_of_mem hc)) (norm_nonneg _) hμ

theorem norm_esymm_le_pow [IsUltrametricDist K] (s : Multiset K) {μ : ℝ} (hμ : 0 ≤ μ)
    (hs : ∀ b ∈ s, ‖b‖ ≤ μ) (k : ℕ) : ‖s.esymm k‖ ≤ μ ^ k := by
  unfold Multiset.esymm
  refine Multiset.sum_induction (fun x => ‖x‖ ≤ μ ^ k) _
    (fun x y hx hy => (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy))
    (by simpa using pow_nonneg hμ k) ?_
  intro x hx
  obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨hts, htk⟩ := Multiset.mem_powersetCard.mp ht
  rw [← htk]
  exact norm_multiset_prod_le_pow_card hμ fun b hb => hs b (Multiset.mem_of_le hts hb)

theorem norm_coeff_comp_X_add_C_le [IsUltrametricDist K] [IsAlgClosed K] {P : K[X]} (hP : P.Monic) (a : K)
    {μ : ℝ} (h : ∀ b ∈ P.roots, ‖b - a‖ ≤ μ) {k : ℕ} (hk : k ≤ P.natDegree) :
    ‖(P.comp (X + C a)).coeff (P.natDegree - k)‖ ≤ μ ^ k := by
  have hQ : (P.comp (X + C a)).Monic := hP.comp_X_add_C a
  have hdeg : (P.comp (X + C a)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [Nat.sub_zero, ← hdeg, hQ.coeff_natDegree]; simp
  have hμ : 0 ≤ μ := by
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_root P (by
      rw [degree_eq_natDegree hP.ne_zero]; exact_mod_cast (hk0.trans_le hk).ne')
    exact (norm_nonneg _).trans (h b ((mem_roots hP.ne_zero).mpr hb))
  have hroots : ∀ b ∈ (P.comp (X + C a)).roots, ‖b‖ ≤ μ := by
    intro b hb
    have hb' := (mem_roots hQ.ne_zero).mp hb
    rw [IsRoot, eval_comp, eval_add, eval_X, eval_C] at hb'
    have := h (b + a) ((mem_roots hP.ne_zero).mpr hb')
    rwa [add_sub_cancel_right] at this
  rw [coeff_eq_esymm_roots_of_card IsAlgClosed.card_roots_eq_natDegree
    (by rw [hdeg]; exact Nat.sub_le _ _), hQ.leadingCoeff, hdeg,
    Nat.sub_sub_self hk, one_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  exact norm_esymm_le_pow _ hμ hroots k

theorem commute_aeval_of_commute₂ {T U : B →L[K] B} (h : Commute T U) (p : K[X]) :
    Commute T (aeval U p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add_right hq
  | monomial n c =>
    rw [aeval_monomial]
    exact (Algebra.commute_algebraMap_left c T).symm.mul_right (h.pow_right n)

theorem hasPowerGrowthLe_of_mul_idem {T e : B →L[K] B} (he : IsIdempotentElem e) (hTe : Commute T e)
    {C s : ℝ} (hs : 0 ≤ s) (h : ∀ n : ℕ, ‖T ^ n * e‖ ≤ C * s ^ n) : hasPowerGrowthLe (T * e) s := by
  refine ⟨max C 1, fun n => ?_⟩
  cases n with
  | zero => rw [pow_zero, pow_zero, mul_one]; exact opNorm_one_le_one.trans (le_max_right _ _)
  | succ n =>
    rw [hTe.mul_pow, he.pow_succ_eq]
    exact (h _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hs _))

theorem exists_norm_pow_mul_le_const_mul_pow [IsUltrametricDist B] {X e : B →L[K] B} (he : IsIdempotentElem e)
    (hXe : Commute X e) {Q : K[X]} (hQ : Q.Monic) (hm : 0 < Q.natDegree) {μ s : ℝ} (hs : 0 < s)
    (hμs : μ ≤ s) (hc : ∀ k ≤ Q.natDegree, ‖Q.coeff (Q.natDegree - k)‖ ≤ μ ^ k)
    (hZ : ‖aeval X Q * e‖ ≤ s ^ Q.natDegree) : ∃ C : ℝ, ∀ n : ℕ, ‖X ^ n * e‖ ≤ C * s ^ n := by
  set m := Q.natDegree with hmdef
  have hμ : 0 ≤ μ := by
    have := hc 1 hm
    rw [pow_one] at this
    exact (norm_nonneg _).trans this
  have hQ' : aeval X Q = X ^ m + ∑ i ∈ Finset.range m, Q.coeff i • X ^ i := by
    conv_lhs => rw [hQ.as_sum]
    simp only [map_add, map_sum, map_mul, map_pow, aeval_X, aeval_C, Algebra.smul_def]
    rfl
  set C := ∑ j ∈ Finset.range m, ‖X ^ j * e‖ / s ^ j with hC
  have hC0 : 0 ≤ C := Finset.sum_nonneg fun j _ => div_nonneg (norm_nonneg _) (pow_nonneg hs.le _)
  refine ⟨C, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases lt_or_ge n m with hn | hn
  · have hle : ‖X ^ n * e‖ / s ^ n ≤ C :=
      Finset.single_le_sum (f := fun j => ‖X ^ j * e‖ / s ^ j)
        (fun j _ => div_nonneg (norm_nonneg _) (pow_nonneg hs.le _)) (Finset.mem_range.mpr hn)
    calc ‖X ^ n * e‖ = ‖X ^ n * e‖ / s ^ n * s ^ n := by
          rw [div_mul_cancel₀ _ (pow_ne_zero _ hs.ne')]
      _ ≤ C * s ^ n := mul_le_mul_of_nonneg_right hle (pow_nonneg hs.le _)
  · have hid : X ^ n * e = (X ^ (n - m) * e) * (aeval X Q * e) -
        ∑ i ∈ Finset.range m, Q.coeff i • (X ^ (n - m + i) * e) := by
      rw [hQ']
      have h1 : (X ^ (n - m) * e) * ((X ^ m + ∑ i ∈ Finset.range m, Q.coeff i • X ^ i) * e) =
          X ^ (n - m) * (X ^ m + ∑ i ∈ Finset.range m, Q.coeff i • X ^ i) * e := by
        have hc' : Commute e (X ^ m + ∑ i ∈ Finset.range m, Q.coeff i • X ^ i) :=
          ((hXe.pow_left m).add_left
            (Commute.sum_left _ _ _ fun i _ => (hXe.pow_left i).smul_left _)).symm
        rw [mul_assoc, ← mul_assoc e, hc'.eq, mul_assoc _ e e, he.eq, ← mul_assoc]
      rw [h1, mul_add, add_mul, Finset.mul_sum, Finset.sum_mul, ← pow_add,
        Nat.sub_add_cancel hn]
      have hs' : ∑ i ∈ Finset.range m, X ^ (n - m) * Q.coeff i • X ^ i * e =
          ∑ i ∈ Finset.range m, Q.coeff i • (X ^ (n - m + i) * e) :=
        Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc, ← pow_add]
      rw [hs', add_sub_cancel_right]
    rw [hid, sub_eq_add_neg]
    have hCs : 0 ≤ C * s ^ n := mul_nonneg hC0 (pow_nonneg hs.le _)
    refine (opNorm_add_le_max _ _).trans (max_le ?_ ?_)
    · calc ‖(X ^ (n - m) * e) * (aeval X Q * e)‖ ≤ ‖X ^ (n - m) * e‖ * ‖aeval X Q * e‖ :=
            norm_mul_le _ _
        _ ≤ (C * s ^ (n - m)) * s ^ m :=
          mul_le_mul (ih _ (Nat.sub_lt (hm.trans_le hn) hm)) hZ (norm_nonneg _)
            (mul_nonneg hC0 (pow_nonneg hs.le _))
        _ = C * s ^ n := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hn]
    · rw [norm_neg]
      refine opNorm_sum_le_of_forall_le _ _ hCs fun i hi => ?_
      have hi' : i < m := Finset.mem_range.mp hi
      have hk : m - i ≤ m := Nat.sub_le _ _
      have hcoef : ‖Q.coeff i‖ ≤ s ^ (m - i) := by
        have := hc (m - i) hk
        rw [Nat.sub_sub_self hi'.le] at this
        exact this.trans (pow_le_pow_left₀ hμ hμs _)
      rw [norm_smul]
      calc ‖Q.coeff i‖ * ‖X ^ (n - m + i) * e‖ ≤ s ^ (m - i) * (C * s ^ (n - m + i)) :=
            mul_le_mul hcoef (ih _ (by omega)) (norm_nonneg _) (pow_nonneg hs.le _)
        _ = C * s ^ n := by
          rw [mul_left_comm, ← pow_add]
          congr 2
          omega

theorem powerGrowth_sub_of_one_cluster [IsUltrametricDist K] [IsAlgClosed K] [IsUltrametricDist B]
    {U e : B →L[K] B} (he : IsIdempotentElem e) (hUe : Commute U e) {P : K[X]} (hP : P.Monic)
    (hm : 0 < P.natDegree) (a : K) {μ ε s : ℝ} (hroots : ∀ b ∈ P.roots, ‖b - a‖ ≤ μ)
    (hs : 0 < s) (hμs : μ ≤ s) (hε0 : 0 ≤ ε) (hε : ε < s ^ P.natDegree)
    (hgr : hasPowerGrowthLe (aeval U P * e) ε) : hasPowerGrowthLe (subScalarContinuousLinearMap U a * e) s := by
  obtain ⟨CP, hCP⟩ := hgr
  have hCP0 := const_nonneg_of_norm_pow_le hCP
  set m := P.natDegree with hmdef
  have hsm : 0 < s ^ m := pow_pos hs m
  set q := ε / s ^ m with hq
  have hq0 : 0 ≤ q := div_nonneg hε0 hsm.le
  have hq1 : q < 1 := (div_lt_one hsm).mpr hε
  obtain ⟨N0, hN0⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (CP + 1)) hq1
  set N := N0 + 1 with hN
  have hqN : CP * q ^ N ≤ 1 := by
    have h1 : q ^ N ≤ q ^ N0 := pow_le_pow_of_le_one hq0 hq1.le (Nat.le_succ _)
    have h2 : CP * q ^ N ≤ CP * (1 / (CP + 1)) :=
      mul_le_mul_of_nonneg_left (h1.trans hN0.le) hCP0
    refine h2.trans ?_
    rw [mul_one_div, div_le_one (by linarith)]
    linarith
  have hεN : CP * ε ^ N ≤ s ^ (m * N) := by
    have : ε = q * s ^ m := by rw [hq, div_mul_cancel₀ _ hsm.ne']
    rw [this, mul_pow, ← mul_assoc, pow_mul]
    exact mul_le_of_le_one_left (pow_nonneg hsm.le _) hqN
  have hPN : (P ^ N).Monic := hP.pow N
  have hdegN : (P ^ N).natDegree = m * N := by rw [hP.natDegree_pow, mul_comm]
  have hrootsN : ∀ b ∈ (P ^ N).roots, ‖b - a‖ ≤ μ := by
    intro b hb
    rw [roots_pow] at hb
    exact hroots b (Multiset.mem_of_mem_nsmul hb)
  have hQdeg : ((P ^ N).comp (X + C a)).natDegree = m * N := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one, hdegN]
  have hsub : Commute (subScalarContinuousLinearMap U a) e :=
    hUe.sub_left (Algebra.commutes a e)
  have haev : aeval (subScalarContinuousLinearMap U a) ((P ^ N).comp (X + C a)) = (aeval U P) ^ N := by
    rw [aeval_comp, map_pow]
    simp [subScalarContinuousLinearMap]
  have hZ : ‖aeval (subScalarContinuousLinearMap U a) ((P ^ N).comp (X + C a)) * e‖ ≤
      s ^ ((P ^ N).comp (X + C a)).natDegree := by
    rw [haev, hQdeg]
    have hc : Commute (aeval U P) e := (commute_aeval_of_commute₂ hUe.symm P).symm
    have hpow : (aeval U P) ^ N * e = (aeval U P * e) ^ N := by
      rw [hc.mul_pow, he.pow_succ_eq]
    rw [hpow]
    exact (hCP N).trans hεN
  obtain ⟨C, hC⟩ := exists_norm_pow_mul_le_const_mul_pow he hsub (hP.pow N |>.comp_X_add_C a)
    (by rw [hQdeg]; exact Nat.mul_pos hm (Nat.succ_pos _)) hs hμs
    (fun k hk => by
      have := norm_coeff_comp_X_add_C_le hPN a hrootsN (k := k) (by rw [hdegN, ← hQdeg]; exact hk)
      rwa [hdegN, ← hQdeg] at this) hZ
  exact hasPowerGrowthLe_of_mul_idem he hsub hs.le hC

theorem hasPowerGrowthLe_sub_of_roots_near [IsUltrametricDist K] [IsAlgClosed K] [IsUltrametricDist B]
    {U : B →L[K] B} {P : K[X]} (hP : P.Monic) (hm : 0 < P.natDegree) (a : K) {s : ℝ}
    (hroots : ∀ b ∈ P.roots, ‖b - a‖ ≤ s) (hs : 0 < s) (hZ : ‖aeval U P‖ ≤ s ^ P.natDegree) :
    hasPowerGrowthLe (subScalarContinuousLinearMap U a) s := by
  have hdeg : (P.comp (X + C a)).natDegree = P.natDegree := by
    rw [natDegree_comp, natDegree_X_add_C, mul_one]
  have haev : aeval (subScalarContinuousLinearMap U a) (P.comp (X + C a)) = aeval U P := by
    rw [aeval_comp]; simp [subScalarContinuousLinearMap]
  obtain ⟨C, hC⟩ := exists_norm_pow_mul_le_const_mul_pow (X := subScalarContinuousLinearMap U a) (e := 1) IsIdempotentElem.one
    (Commute.one_right _) (hP.comp_X_add_C a) (by rwa [hdeg]) hs le_rfl
    (fun k hk => by
      have := norm_coeff_comp_X_add_C_le hP a hroots (k := k) (by rw [← hdeg]; exact hk)
      rwa [← hdeg] at this)
    (by rw [haev, mul_one, hdeg]; exact hZ)
  exact ⟨C, fun n => by simpa using hC n⟩

end

end AbsoluteGrothendieck
