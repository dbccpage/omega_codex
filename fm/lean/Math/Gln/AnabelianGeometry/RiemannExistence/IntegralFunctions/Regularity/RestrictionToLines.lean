import Mathlib

noncomputable section

namespace NonPolarizableAndCovers

open scoped Classical
open Polynomial

theorem eq_of_eval_eq_of_eval_ne_zero {σ : Type*} {A B F : MvPolynomial σ ℂ} (hF : F ≠ 0)
    (h : ∀ s, MvPolynomial.eval s F ≠ 0 → MvPolynomial.eval s A = MvPolynomial.eval s B) : A = B := by
  have h0 : (A - B) * F = 0 := by
    apply MvPolynomial.funext; intro s
    simp only [map_mul, map_sub, map_zero]
    by_cases hs : MvPolynomial.eval s F = 0
    · simp [hs]
    · rw [h s hs, sub_self, zero_mul]
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd h1 hF

theorem eval_finSuccEquiv_C_eq_eval_cons {n : ℕ} (h' : MvPolynomial (Fin (n + 1)) ℂ) (y : ℂ) (t' : Fin n → ℂ) :
    MvPolynomial.eval t' (Polynomial.eval (MvPolynomial.C y) (MvPolynomial.finSuccEquiv ℂ n h'))
      = MvPolynomial.eval (Fin.cons y t' : Fin (n + 1) → ℂ) h' := by
  rw [MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map]
  have := Polynomial.eval₂_hom (p := MvPolynomial.finSuccEquiv ℂ n h') (MvPolynomial.eval t') (MvPolynomial.C y)
  rw [MvPolynomial.eval_C] at this
  exact this.symm

theorem exists_mvPolynomial_of_polynomial_on_lines (M : ℕ) : ∀ (n : ℕ) (h' : MvPolynomial (Fin n) ℂ) (g : (Fin n → ℂ) → ℂ),
    (∀ t, MvPolynomial.eval t h' ≠ 0 → ∀ i, ∃ p : ℂ[X], p.natDegree ≤ M ∧
      ∀ z, MvPolynomial.eval (Function.update t i z) h' ≠ 0 → g (Function.update t i z) = p.eval z) →
    ∃ Q : MvPolynomial (Fin n) ℂ, ∀ t, MvPolynomial.eval t h' ≠ 0 → g t = MvPolynomial.eval t Q
  | 0, h', g, _ => ⟨MvPolynomial.C (g Fin.elim0), fun t _ => by
      rw [MvPolynomial.eval_C]; congr 1; funext i; exact Fin.elim0 i⟩
  | n + 1, h', g, hl => by
    set hs : ℂ → MvPolynomial (Fin n) ℂ :=
      fun y => Polynomial.eval (MvPolynomial.C y) (MvPolynomial.finSuccEquiv ℂ n h') with hs_def
    have hs_eval : ∀ y t', MvPolynomial.eval t' (hs y) = MvPolynomial.eval (Fin.cons y t' : Fin (n + 1) → ℂ) h' :=
      fun y t' => eval_finSuccEquiv_C_eq_eval_cons h' y t'
    have IH : ∀ y, ∃ P : MvPolynomial (Fin n) ℂ, ∀ t', MvPolynomial.eval (Fin.cons y t' : Fin (n + 1) → ℂ) h' ≠ 0 →
        g (Fin.cons y t') = MvPolynomial.eval t' P := by
      intro y
      obtain ⟨P, hP⟩ := exists_mvPolynomial_of_polynomial_on_lines M n (hs y) (fun t' => g (Fin.cons y t')) (by
        intro t' ht' i
        rw [hs_eval] at ht'
        obtain ⟨p, hpd, hp⟩ := hl _ ht' i.succ
        refine ⟨p, hpd, fun z hz => ?_⟩
        rw [hs_eval, Fin.cons_update] at hz
        rw [Fin.cons_update]; exact hp z hz)
      exact ⟨P, fun t' ht' => hP t' (by rwa [hs_eval])⟩
    choose P hP using IH
    let L : (Fin (M + 1) → ℂ) → Fin (M + 1) → ℂ[X] := fun Z j => Lagrange.basis Finset.univ Z j
    let QZ : (Fin (M + 1) → ℂ) → MvPolynomial (Fin (n + 1)) ℂ := fun Z =>
      ∑ j, MvPolynomial.rename Fin.succ (P (Z j)) * Polynomial.aeval (MvPolynomial.X 0) (L Z j)
    let FZ : (Fin (M + 1) → ℂ) → MvPolynomial (Fin (n + 1)) ℂ := fun Z =>
      ∏ j, MvPolynomial.rename Fin.succ (hs (Z j))
    have evalFZ : ∀ Z t, MvPolynomial.eval t (FZ Z)
        = ∏ j, MvPolynomial.eval (Fin.cons (Z j) (Fin.tail t) : Fin (n + 1) → ℂ) h' := by
      intro Z t
      simp only [FZ, map_prod, MvPolynomial.eval_rename]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [← hs_eval]; rfl
    have evalAe : ∀ (t : Fin (n + 1) → ℂ) (q : ℂ[X]),
        MvPolynomial.eval t (Polynomial.aeval (MvPolynomial.X 0) q) = q.eval (t 0) := by
      intro t q
      have := Polynomial.aeval_algHom_apply (MvPolynomial.aeval t) (MvPolynomial.X 0) q
      rw [MvPolynomial.aeval_X, Polynomial.coe_aeval_eq_eval] at this
      rw [this, ← MvPolynomial.coe_aeval_eq_eval]; rfl
    have hcons : ∀ (t : Fin (n + 1) → ℂ) y, Function.update t 0 y = Fin.cons y (Fin.tail t) := by
      intro t y
      conv_lhs => rw [← Fin.cons_self_tail t]
      exact Fin.update_cons_zero _ _ _
    have claimA : ∀ Z, Function.Injective Z → ∀ t, MvPolynomial.eval t h' ≠ 0 →
        MvPolynomial.eval t (FZ Z) ≠ 0 → g t = MvPolynomial.eval t (QZ Z) := by
      intro Z hZ t ht hF
      obtain ⟨p, hpd, hp⟩ := hl t ht 0
      have hnode : ∀ j, MvPolynomial.eval (Fin.cons (Z j) (Fin.tail t) : Fin (n + 1) → ℂ) h' ≠ 0 := by
        intro j; rw [evalFZ] at hF; exact Finset.prod_ne_zero_iff.1 hF j (Finset.mem_univ _)
      have hpj : ∀ j, p.eval (Z j) = MvPolynomial.eval (Fin.tail t) (P (Z j)) := by
        intro j
        rw [← hP _ _ (hnode j), ← hcons]
        exact (hp _ (by rw [hcons]; exact hnode j)).symm
      have hgt : g t = p.eval (t 0) := by
        have := hp (t 0) (by rw [Function.update_eq_self]; exact ht)
        rwa [Function.update_eq_self] at this
      have hdeg : p.degree < ((Finset.univ : Finset (Fin (M + 1))).card : WithBot ℕ) := by
        rw [Finset.card_univ, Fintype.card_fin]
        exact lt_of_le_of_lt (Polynomial.degree_le_natDegree) (by exact_mod_cast Nat.lt_succ_of_le hpd)
      have hinterp := Lagrange.eq_interpolate (s := Finset.univ) (v := Z) (f := p) (hZ.injOn) hdeg
      rw [hgt, hinterp, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
      simp only [QZ, map_sum, map_mul, MvPolynomial.eval_rename, evalAe, Polynomial.eval_mul, Polynomial.eval_C]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hpj j]; rfl
    have claimB : ∀ t, MvPolynomial.eval t h' ≠ 0 → ∃ Z, Function.Injective Z ∧ MvPolynomial.eval t (FZ Z) ≠ 0 := by
      intro t ht
      set u : ℂ[X] := (MvPolynomial.finSuccEquiv ℂ n h').map (MvPolynomial.eval (Fin.tail t)) with hu_def
      have hu : ∀ y, u.eval y = MvPolynomial.eval (Fin.cons y (Fin.tail t) : Fin (n + 1) → ℂ) h' := by
        intro y; rw [MvPolynomial.eval_eq_eval_mv_eval']
      have hu0 : u ≠ 0 := by
        intro h0
        have := hu (t 0)
        rw [h0, Polynomial.eval_zero, Fin.cons_self_tail] at this
        exact ht this.symm
      have hinf : ((u.roots.toFinset : Set ℂ)ᶜ).Infinite := (Finset.finite_toSet _).infinite_compl
      let e := hinf.natEmbedding
      refine ⟨fun j => (e j.val : ℂ), ?_, ?_⟩
      · intro j k hjk
        exact Fin.ext (e.injective (Subtype.ext hjk))
      · rw [evalFZ]
        refine Finset.prod_ne_zero_iff.2 fun j _ => ?_
        rw [← hu]
        intro h0
        have hm := (e j.val).2
        apply hm
        simp only [Finset.mem_coe, Multiset.mem_toFinset]
        exact (Polynomial.mem_roots hu0).2 h0
    by_cases hne : ∃ t0, MvPolynomial.eval t0 h' ≠ 0
    · obtain ⟨t0, ht0⟩ := hne
      obtain ⟨Z0, hZ0i, hZ0⟩ := claimB t0 ht0
      refine ⟨QZ Z0, fun t ht => ?_⟩
      obtain ⟨Z, hZi, hZ⟩ := claimB t ht
      have hQ : QZ Z = QZ Z0 := by
        have n1 : h' ≠ 0 := fun h0 => ht (by rw [h0, map_zero])
        have n2 : FZ Z ≠ 0 := fun h0 => hZ (by rw [h0, map_zero])
        have n3 : FZ Z0 ≠ 0 := fun h0 => hZ0 (by rw [h0, map_zero])
        apply eq_of_eval_eq_of_eval_ne_zero (mul_ne_zero (mul_ne_zero n1 n2) n3)
        intro s hs'
        simp only [map_mul, ne_eq, mul_eq_zero, not_or] at hs'
        rw [← claimA Z hZi s hs'.1.1 hs'.1.2, ← claimA Z0 hZ0i s hs'.1.1 hs'.2]
      rw [claimA Z hZi t ht hZ, hQ]
    · push Not at hne
      exact ⟨0, fun t ht => absurd (hne t) ht⟩

theorem liouville_of_polynomial_growth : ∀ (M : ℕ) (F : ℂ → ℂ), Differentiable ℂ F →
    (∃ C : ℝ, ∀ z, ‖F z‖ ≤ C * (1 + ‖z‖) ^ M) → ∃ p : ℂ[X], p.natDegree ≤ M ∧ ∀ z, F z = p.eval z
  | 0, F, hF, ⟨C, hC⟩ => by
    have hb : Bornology.IsBounded (Set.range F) := by
      refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := C)).subset ?_
      rintro _ ⟨z, rfl⟩
      simpa using hC z
    refine ⟨Polynomial.C (F 0), by simp, fun z => ?_⟩
    rw [Polynomial.eval_C]; exact hF.apply_eq_apply_of_bounded hb z 0
  | M + 1, F, hF, ⟨C, hC⟩ => by
    set g := dslope F 0 with hg
    have hgd : Differentiable ℂ g := by
      intro z
      have : DifferentiableOn ℂ g Set.univ :=
        (Complex.differentiableOn_dslope (s := Set.univ) (c := 0) Filter.univ_mem).2 hF.differentiableOn
      exact this.differentiableAt Filter.univ_mem
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hgd.continuous.continuousOn
    have hgb : ∀ z, ‖g z‖ ≤ (|B| + 2 * |C| + ‖F 0‖) * (1 + ‖z‖) ^ M := by
      intro z
      have h1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg z])
      by_cases hz : ‖z‖ ≤ 1
      · have := hB z (by simpa using hz)
        nlinarith [abs_nonneg C, norm_nonneg (F 0), le_abs_self B, abs_nonneg B]
      · push Not at hz
        have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
        have key := sub_smul_dslope F 0 z
        rw [sub_zero, smul_eq_mul] at key
        have hnorm : ‖z‖ * ‖g z‖ = ‖F z - F 0‖ := by rw [← norm_mul, key]
        have hFz := hC z
        have h2 : ‖F z - F 0‖ ≤ |C| * (1 + ‖z‖) ^ (M + 1) + ‖F 0‖ := by
          calc ‖F z - F 0‖ ≤ ‖F z‖ + ‖F 0‖ := norm_sub_le _ _
            _ ≤ C * (1 + ‖z‖) ^ (M + 1) + ‖F 0‖ := by linarith
            _ ≤ |C| * (1 + ‖z‖) ^ (M + 1) + ‖F 0‖ := by
                have : (0 : ℝ) ≤ (1 + ‖z‖) ^ (M + 1) := by positivity
                nlinarith [le_abs_self C]
        have hpos : 0 < ‖z‖ := by linarith
        have h3 : (1 + ‖z‖) ≤ 2 * ‖z‖ := by linarith
        have h4 : ‖z‖ * ‖g z‖ ≤ ‖z‖ * ((2 * |C| + ‖F 0‖) * (1 + ‖z‖) ^ M) := by
          rw [hnorm]
          calc ‖F z - F 0‖ ≤ |C| * (1 + ‖z‖) ^ (M + 1) + ‖F 0‖ := h2
            _ = |C| * (1 + ‖z‖) * (1 + ‖z‖) ^ M + ‖F 0‖ := by ring
            _ ≤ |C| * (2 * ‖z‖) * (1 + ‖z‖) ^ M + ‖F 0‖ * (‖z‖ * (1 + ‖z‖) ^ M) := by
                have hp : (0 : ℝ) ≤ (1 + ‖z‖) ^ M := by positivity
                have e1 : |C| * (1 + ‖z‖) * (1 + ‖z‖) ^ M ≤ |C| * (2 * ‖z‖) * (1 + ‖z‖) ^ M := by
                  apply mul_le_mul_of_nonneg_right _ hp
                  exact mul_le_mul_of_nonneg_left h3 (abs_nonneg C)
                have e2 : ‖F 0‖ ≤ ‖F 0‖ * (‖z‖ * (1 + ‖z‖) ^ M) := by
                  have : (1 : ℝ) ≤ ‖z‖ * (1 + ‖z‖) ^ M := by nlinarith
                  nlinarith [norm_nonneg (F 0)]
                linarith
            _ = ‖z‖ * ((2 * |C| + ‖F 0‖) * (1 + ‖z‖) ^ M) := by ring
        have h5 := le_of_mul_le_mul_left h4 hpos
        nlinarith [abs_nonneg B]
    obtain ⟨q, hqd, hq⟩ := liouville_of_polynomial_growth M g hgd ⟨_, hgb⟩
    refine ⟨Polynomial.C (F 0) + Polynomial.X * q, ?_, fun z => ?_⟩
    · refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      refine (Polynomial.natDegree_mul_le).trans ?_
      have : (Polynomial.X : ℂ[X]).natDegree ≤ 1 := Polynomial.natDegree_X_le
      omega
    · have key := sub_smul_dslope F 0 z
      rw [sub_zero, smul_eq_mul] at key
      rw [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, ← hq z]
      change F z = F 0 + z * g z
      rw [key]; ring

theorem norm_root_le_one_add_sum_norm (d : ℕ) (α : Fin d → ℂ) (x : ℂ) (hx : x ^ d + ∑ j : Fin d, α j * x ^ (j : ℕ) = 0) :
    ‖x‖ ≤ 1 + ∑ j, ‖α j‖ := by
  by_contra hlt
  push Not at hlt
  have hs : 0 ≤ ∑ j, ‖α j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have h1 : 1 < ‖x‖ := by linarith
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp at hx
  have heq : x ^ d = -∑ j : Fin d, α j * x ^ (j : ℕ) := eq_neg_of_add_eq_zero_left hx
  have hb : ‖x‖ ^ d ≤ (∑ j, ‖α j‖) * ‖x‖ ^ (d - 1) := by
    rw [← norm_pow, heq, norm_neg, Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul, norm_pow]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact pow_le_pow_right₀ h1.le (by omega)
  have hd' : ‖x‖ ^ d = ‖x‖ * ‖x‖ ^ (d - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hp : 0 < ‖x‖ ^ (d - 1) := by positivity
  rw [hd'] at hb
  have := le_of_mul_le_mul_right hb hp
  linarith

theorem norm_eval_le_sum_norm_coeff_mul_pow (p : ℂ[X]) (M : ℕ) (hp : p.natDegree ≤ M) (z : ℂ) :
    ‖p.eval z‖ ≤ (∑ k ∈ Finset.range (p.natDegree + 1), ‖p.coeff k‖) * (1 + ‖z‖) ^ M := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [norm_mul, norm_pow]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  have hk' : k ≤ M := by
    have := Finset.mem_range.1 hk; omega
  calc ‖z‖ ^ k ≤ (1 + ‖z‖) ^ k := pow_le_pow_left₀ (norm_nonneg _) (by linarith) k
    _ ≤ (1 + ‖z‖) ^ M := pow_le_pow_right₀ (by linarith [norm_nonneg z]) hk'

theorem natDegree_aeval_le_totalDegree {σ : Type*} (φ : σ → ℂ[X]) (hφ : ∀ k, (φ k).natDegree ≤ 1)
    (G : MvPolynomial σ ℂ) : (MvPolynomial.aeval φ G).natDegree ≤ G.totalDegree := by
  conv_lhs => rw [G.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [MvPolynomial.aeval_monomial]
  refine (Polynomial.natDegree_mul_le).trans ?_
  rw [Polynomial.algebraMap_eq, Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  refine le_trans ?_ (MvPolynomial.le_totalDegree hm)
  refine Finset.sum_le_sum fun k _ => ?_
  refine (Polynomial.natDegree_pow_le).trans ?_
  have := hφ k
  nlinarith


theorem exists_bezout_derivative_of_monic : ∀ (m : ℕ) (P : ℂ[X][X]), P.Monic → P.natDegree = m →
    ∃ (Q A B : ℂ[X][X]) (r : ℂ[X]) (k : ℕ) (S : ℂ[X][X]),
      r ≠ 0 ∧ A * Q + B * derivative Q = C r ∧ Q ^ k = P * S := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m IH =>
  intro P hP hm
  have hinj : Function.Injective (algebraMap ℂ[X] (FractionRing ℂ[X])) := IsFractionRing.injective _ _
  have hPKm : (P.map (algebraMap ℂ[X] (FractionRing ℂ[X]))).Monic := hP.map _
  by_cases hsq : Squarefree (P.map (algebraMap ℂ[X] (FractionRing ℂ[X])))
  · have hsep : (P.map (algebraMap ℂ[X] (FractionRing ℂ[X]))).Separable :=
      PerfectField.separable_iff_squarefree.2 hsq
    obtain ⟨a, b, hab⟩ := hsep
    obtain ⟨ba, hba, hA⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) a
    obtain ⟨bb, hbb, hB⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℂ[X]) b
    refine ⟨P, C bb * IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) a,
      C ba * IsLocalization.integerNormalization (nonZeroDivisors ℂ[X]) b, ba * bb, 1, 1, ?_, ?_, by simp⟩
    · exact mul_ne_zero (nonZeroDivisors.ne_zero hba) (nonZeroDivisors.ne_zero hbb)
    · apply Polynomial.map_injective _ hinj
      have e1 : ba • a = C (algebraMap ℂ[X] (FractionRing ℂ[X]) ba) * a := by
        rw [← Polynomial.smul_eq_C_mul, algebraMap_smul]
      have e2 : bb • b = C (algebraMap ℂ[X] (FractionRing ℂ[X]) bb) * b := by
        rw [← Polynomial.smul_eq_C_mul, algebraMap_smul]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hA, hB, ← Polynomial.derivative_map]
      rw [e1, e2, map_mul, Polynomial.C_mul]
      linear_combination (C (algebraMap ℂ[X] (FractionRing ℂ[X]) ba) *
        C (algebraMap ℂ[X] (FractionRing ℂ[X]) bb)) * hab
  · rw [Squarefree] at hsq
    push Not at hsq
    obtain ⟨F, ⟨H, hFH⟩, hFu⟩ := hsq
    have hPK0 := hPKm.ne_zero
    have hF0 : F ≠ 0 := by rintro rfl; rw [zero_mul, zero_mul] at hFH; exact hPK0 hFH
    have hH0 : H ≠ 0 := by rintro rfl; rw [mul_zero] at hFH; exact hPK0 hFH
    have hTwoTorsionFieldDegreeLe : 0 < F.natDegree := by
      rw [Polynomial.natDegree_pos_iff_degree_pos]
      by_contra hle
      push Not at hle
      apply hFu
      rw [Polynomial.isUnit_iff_degree_eq_zero]
      exact le_antisymm hle (Polynomial.zero_le_degree_iff.2 hF0)
    have hg0 : F * H ≠ 0 := mul_ne_zero hF0 hH0
    have hlc : (F * H).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hg0
    have hGm : (F * H * C (F * H).leadingCoeff⁻¹).Monic := Polynomial.monic_mul_leadingCoeff_inv hg0
    have hCC : C (F * H).leadingCoeff⁻¹ * C (F * H).leadingCoeff = (1 : (FractionRing ℂ[X])[X]) := by
      rw [← Polynomial.C_mul, inv_mul_cancel₀ hlc, Polynomial.C_1]
    have hGdvd : F * H * C (F * H).leadingCoeff⁻¹ ∣ P.map (algebraMap ℂ[X] (FractionRing ℂ[X])) :=
      ⟨F * C (F * H).leadingCoeff, by rw [hFH]; linear_combination (-(F * F * H)) * hCC⟩
    obtain ⟨Q0, hQ0⟩ := IsIntegrallyClosed.eq_map_mul_C_of_dvd (FractionRing ℂ[X]) hP hGdvd
    rw [hGm.leadingCoeff, Polynomial.C_1, mul_one] at hQ0
    have hQ0m : Q0.Monic := Polynomial.monic_of_injective hinj (by rw [hQ0]; exact hGm)
    have hdeg : Q0.natDegree < m := by
      rw [← Polynomial.natDegree_map_eq_of_injective hinj, hQ0, Polynomial.natDegree_mul_C (inv_ne_zero hlc),
        Polynomial.natDegree_mul hF0 hH0, ← hm, ← Polynomial.natDegree_map_eq_of_injective hinj P, hFH,
        Polynomial.natDegree_mul (mul_ne_zero hF0 hF0) hH0, Polynomial.natDegree_mul hF0 hF0]
      omega
    have hdvd : P ∣ Q0 ^ 2 := by
      rw [← Polynomial.map_dvd_map _ hinj hP, Polynomial.map_pow, hQ0]
      exact ⟨H * C (F * H).leadingCoeff⁻¹ ^ 2, by rw [hFH]; ring⟩
    obtain ⟨T, hT⟩ := hdvd
    obtain ⟨Q, A, B, r, k, S, hr, hBez, hk⟩ := IH _ hdeg Q0 hQ0m rfl
    exact ⟨Q, A, B, r, k * 2, T * S ^ 2, hr, hBez, by rw [pow_mul, hk, mul_pow, hT]; ring⟩

theorem differentiableAt_of_continuous_root (Q A B : ℂ[X][X]) (r : ℂ[X]) (hBez : A * Q + B * derivative Q = C r)
    (f : ℂ → ℂ) (z0 : ℂ) (U : Set ℂ) (hU : U ∈ nhds z0) (hf : ContinuousAt f z0)
    (hroot : ∀ z ∈ U, (Q.map (evalRingHom z)).eval (f z) = 0) (hr : r.eval z0 ≠ 0) :
    DifferentiableAt ℂ f z0 := by
  set Φ : ℂ × ℂ → ℂ := fun p => (Q.map (evalRingHom p.1)).eval p.2 with hΦ
  have hΦsum : Φ = fun p => ∑ i ∈ Finset.range (Q.natDegree + 1), (Q.coeff i).eval p.1 * p.2 ^ i := by
    funext p
    simp only [hΦ]
    rw [Polynomial.eval_eq_sum_range' (n := Q.natDegree + 1)
      (lt_of_le_of_lt (Polynomial.natDegree_map_le) (Nat.lt_succ_self _))]
    simp [Polynomial.coeff_map]
  have hΦd : Differentiable ℂ Φ := by
    rw [hΦsum]
    intro p
    apply DifferentiableAt.fun_sum
    intro i _
    exact (((Q.coeff i).differentiable.comp differentiable_fst) p).mul ((differentiable_snd.pow i) p)
  set p0 : ℂ × ℂ := (z0, f z0) with hp0
  set D := fderiv ℂ Φ p0 with hDdef
  have hD : HasFDerivAt Φ D p0 := (hΦd p0).hasFDerivAt
  set a := D ((1 : ℂ), (0 : ℂ)) with ha
  set b := D ((0 : ℂ), (1 : ℂ)) with hb
  have hlin : ∀ u v : ℂ, D (u, v) = u * a + v * b := by
    intro u v
    have : ((u, v) : ℂ × ℂ) = u • ((1 : ℂ), (0 : ℂ)) + v • ((0 : ℂ), (1 : ℂ)) := by ext <;> simp
    rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hz0U : z0 ∈ U := mem_of_mem_nhds hU
  have hbval : b = (derivative (Q.map (evalRingHom z0))).eval (f z0) := by
    have h1 : HasFDerivAt (fun w : ℂ => ((z0, w) : ℂ × ℂ))
        ((0 : ℂ →L[ℂ] ℂ).prod (ContinuousLinearMap.id ℂ ℂ)) (f z0) :=
      (hasFDerivAt_const z0 (f z0)).prodMk (hasFDerivAt_id (f z0))
    have h2 := (hD.comp (f z0) h1).hasDerivAt
    have h3 := Polynomial.hasDerivAt (Q.map (evalRingHom z0)) (f z0)
    have := h2.unique h3
    rw [← this]
    simp [hb]
  have hbne : b ≠ 0 := by
    have := congrArg (fun R : ℂ[X][X] => (R.map (evalRingHom z0)).eval (f z0)) hBez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.map_C, Polynomial.eval_C] at this
    rw [hroot z0 hz0U, ← Polynomial.derivative_map, ← hbval, mul_zero, zero_add] at this
    intro h0
    rw [h0, mul_zero] at this
    exact hr (by simpa using this.symm)
  have hγ : Filter.Tendsto (fun z => ((z, f z) : ℂ × ℂ)) (nhds z0) (nhds p0) :=
    (continuousAt_id.prodMk hf).tendsto
  have h2 := hD.isLittleO.comp_tendsto hγ
  have h3 : (fun z => D (((z, f z) : ℂ × ℂ) - p0)) =o[nhds z0] (fun z => ((z, f z) : ℂ × ℂ) - p0) := by
    refine (h2.neg_left).congr' ?_ (Filter.EventuallyEq.refl _ _)
    filter_upwards [hU] with z hz
    simp only [Function.comp, hΦ, hp0]
    rw [hroot z hz, hroot z0 hz0U]
    ring
  have hbpos : 0 < ‖b‖ / 2 := by have := norm_pos_iff.2 hbne; linarith
  have hO : (fun z => ((z, f z) : ℂ × ℂ) - p0) =O[nhds z0] (fun z => z - z0) := by
    refine Asymptotics.IsBigO.of_bound (1 + (‖b‖ / 2 + ‖a‖) / (‖b‖ / 2)) ?_
    filter_upwards [h3.def hbpos] with z hz
    rw [hp0, Prod.mk_sub_mk, hlin] at hz
    rw [hp0, Prod.mk_sub_mk]
    have hnp : ‖(((z - z0), (f z - f z0)) : ℂ × ℂ)‖ ≤ ‖z - z0‖ + ‖f z - f z0‖ := by
      rw [Prod.norm_def]
      exact max_le (by linarith [norm_nonneg (f z - f z0)]) (by linarith [norm_nonneg (z - z0)])
    have key : ‖b‖ * ‖f z - f z0‖ ≤ ‖(z - z0) * a + (f z - f z0) * b‖ + ‖a‖ * ‖z - z0‖ := by
      have : (f z - f z0) * b = ((z - z0) * a + (f z - f z0) * b) - (z - z0) * a := by ring
      calc ‖b‖ * ‖f z - f z0‖ = ‖(f z - f z0) * b‖ := by rw [norm_mul, mul_comm]
        _ = ‖((z - z0) * a + (f z - f z0) * b) - (z - z0) * a‖ := by rw [← this]
        _ ≤ ‖(z - z0) * a + (f z - f z0) * b‖ + ‖(z - z0) * a‖ := norm_sub_le _ _
        _ = ‖(z - z0) * a + (f z - f z0) * b‖ + ‖a‖ * ‖z - z0‖ := by rw [norm_mul, mul_comm ‖z - z0‖]
    have k2 : (‖b‖ / 2) * ‖f z - f z0‖ ≤ (‖b‖ / 2 + ‖a‖) * ‖z - z0‖ := by nlinarith
    have k3 : ‖f z - f z0‖ ≤ (‖b‖ / 2 + ‖a‖) / (‖b‖ / 2) * ‖z - z0‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hbpos]; linarith
    calc ‖(((z - z0), (f z - f z0)) : ℂ × ℂ)‖ ≤ ‖z - z0‖ + ‖f z - f z0‖ := hnp
      _ ≤ (1 + (‖b‖ / 2 + ‖a‖) / (‖b‖ / 2)) * ‖z - z0‖ := by linarith
  have h4 := (h3.trans_isBigO hO).const_mul_left b⁻¹
  have h5 : (fun z => f z - f z0 - (z - z0) • (-a / b)) =o[nhds z0] (fun z => z - z0) := by
    refine h4.congr_left fun z => ?_
    rw [hp0, Prod.mk_sub_mk, hlin, smul_eq_mul]
    field_simp
    ring
  exact (hasDerivAt_iff_isLittleO.2 h5).differentiableAt


theorem exists_polynomial_eq_of_continuous_root (d : ℕ) (q : Fin d → ℂ[X]) (M : ℕ) (hM : ∀ j, (q j).natDegree ≤ M)
    (S : Finset ℂ) (f : ℂ → ℂ) (hf : ContinuousOn f (↑S)ᶜ)
    (hroot : ∀ z ∉ S, f z ^ d + ∑ j : Fin d, (q j).eval z * f z ^ (j : ℕ) = 0) :
    ∃ p : ℂ[X], p.natDegree ≤ M ∧ ∀ z ∉ S, f z = p.eval z := by
  set P : ℂ[X][X] := X ^ d + ∑ j : Fin d, C (q j) * X ^ (j : ℕ) with hPdef
  have hPm : P.Monic := Polynomial.monic_X_pow_add (Polynomial.degree_sum_fin_lt _)
  have hPev : ∀ z x, (P.map (evalRingHom z)).eval x = x ^ d + ∑ j : Fin d, (q j).eval z * x ^ (j : ℕ) := by
    intro z x
    simp [hPdef, Polynomial.eval_finsetSum, Polynomial.map_sum]
  obtain ⟨Q, A, B, r, k, T, hr, hBez, hk⟩ := exists_bezout_derivative_of_monic _ P hPm rfl
  have hQroot : ∀ z ∉ S, (Q.map (evalRingHom z)).eval (f z) = 0 := by
    intro z hz
    have := congrArg (fun R : ℂ[X][X] => (R.map (evalRingHom z)).eval (f z)) hk
    simp only [Polynomial.map_pow, Polynomial.map_mul, Polynomial.eval_pow, Polynomial.eval_mul, hPev,
      hroot z hz, zero_mul] at this
    exact (pow_eq_zero_iff'.1 this).1
  have hUo : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  set E : Finset ℂ := S ∪ r.roots.toFinset with hE
  have hdiff : ∀ z ∉ E, DifferentiableAt ℂ f z := by
    intro z hz
    rw [hE, Finset.mem_union, not_or] at hz
    have hzU : z ∈ ((↑S : Set ℂ)ᶜ) := hz.1
    refine differentiableAt_of_continuous_root Q A B r hBez f z _ (hUo.mem_nhds hzU) (hf.continuousAt (hUo.mem_nhds hzU))
      (fun z' hz' => hQroot z' hz') ?_
    intro h0
    apply hz.2
    rw [Multiset.mem_toFinset]
    exact (Polynomial.mem_roots hr).2 h0
  set C0 : ℝ := 1 + ∑ j : Fin d, ∑ k ∈ Finset.range ((q j).natDegree + 1), ‖(q j).coeff k‖ with hC0
  have hbnd : ∀ z ∉ S, ‖f z‖ ≤ C0 * (1 + ‖z‖) ^ M := by
    intro z hz
    have h1 := norm_root_le_one_add_sum_norm d (fun j => (q j).eval z) (f z) (hroot z hz)
    have hp1 : (1 : ℝ) ≤ (1 + ‖z‖) ^ M := one_le_pow₀ (by linarith [norm_nonneg z])
    have h2 : ∑ j, ‖(q j).eval z‖ ≤
        (∑ j : Fin d, ∑ k ∈ Finset.range ((q j).natDegree + 1), ‖(q j).coeff k‖) * (1 + ‖z‖) ^ M := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ => norm_eval_le_sum_norm_coeff_mul_pow (q j) M (hM j) z
    rw [hC0, add_mul, one_mul]
    linarith
  let F : ℂ → ℂ := fun z => if z ∈ S then (nhdsWithin z {z}ᶜ).limUnder f else f z
  have hFS : ∀ z ∉ S, F z = f z := fun z hz => if_neg hz
  have hFdiff : Differentiable ℂ F := by
    intro z0
    have hfinE : ((↑(E.erase z0) : Set ℂ)).Finite := Finset.finite_toSet _
    have hnot : z0 ∉ ((↑(E.erase z0) : Set ℂ)) := by simp
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 (hfinE.isClosed.isOpen_compl.mem_nhds hnot)
    have hballE : ∀ z ∈ Metric.ball z0 δ, z ≠ z0 → z ∉ E := by
      intro z hz hne hzE
      have := hball hz
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_erase] at this
      exact this ⟨hne, hzE⟩
    have hdiffs : DifferentiableOn ℂ f (Metric.ball z0 δ \ {z0}) := by
      intro z hz
      exact (hdiff z (hballE z hz.1 hz.2)).differentiableWithinAt
    have hbdd : BddAbove (norm ∘ f '' (Metric.ball z0 δ \ {z0})) := by
      refine ⟨C0 * (1 + (‖z0‖ + δ)) ^ M, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have hzS : z ∉ S := fun h => hballE z hz.1 hz.2 (Finset.mem_union_left _ h)
      have hzn : ‖z‖ ≤ ‖z0‖ + δ := by
        have := Metric.mem_ball.1 hz.1
        rw [dist_eq_norm] at this
        have := norm_le_insert' z z0
        linarith [norm_sub_rev z z0]
      have hC0nonneg : 0 ≤ C0 := by
        rw [hC0]; positivity
      calc ‖f z‖ ≤ C0 * (1 + ‖z‖) ^ M := hbnd z hzS
        _ ≤ C0 * (1 + (‖z0‖ + δ)) ^ M := by
          apply mul_le_mul_of_nonneg_left _ hC0nonneg
          exact pow_le_pow_left₀ (by linarith [norm_nonneg z]) (by linarith) M
    have hG := Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds z0 hδ) hdiffs hbdd
    have hFG : Set.EqOn F (Function.update f z0 ((nhdsWithin z0 {z0}ᶜ).limUnder f)) (Metric.ball z0 δ) := by
      intro z hz
      by_cases hzz : z = z0
      · subst hzz
        rw [Function.update_self]
        by_cases hzS : z ∈ S
        · exact if_pos hzS
        · rw [hFS z hzS]
          have hc : ContinuousAt f z := hf.continuousAt (hUo.mem_nhds hzS)
          exact (tendsto_nhdsWithin_of_tendsto_nhds hc.tendsto).limUnder_eq.symm
      · rw [Function.update_of_ne hzz]
        exact hFS z (fun h => hballE z hz hzz (Finset.mem_union_left _ h))
    exact ((hG.congr hFG).differentiableAt (Metric.ball_mem_nhds z0 hδ))
  have hFg : ∀ z, ‖F z‖ ≤ C0 * (1 + ‖z‖) ^ M := by
    have hclosed : IsClosed {z : ℂ | ‖F z‖ ≤ C0 * (1 + ‖z‖) ^ M} :=
      isClosed_le hFdiff.continuous.norm (continuous_const.mul ((continuous_const.add continuous_norm).pow M))
    have hsub : ((↑S : Set ℂ)ᶜ) ⊆ {z : ℂ | ‖F z‖ ≤ C0 * (1 + ‖z‖) ^ M} := by
      intro z hz
      show ‖F z‖ ≤ _
      rw [hFS z hz]; exact hbnd z hz
    have hdense : Dense ((↑S : Set ℂ)ᶜ) := Set.Countable.dense_compl ℂ S.countable_toSet
    intro z
    have hall : (Set.univ : Set ℂ) ⊆ {z : ℂ | ‖F z‖ ≤ C0 * (1 + ‖z‖) ^ M} := by
      rw [← hdense.closure_eq]; exact hclosed.closure_subset_iff.2 hsub
    exact hall (Set.mem_univ z)
  obtain ⟨p, hpd, hp⟩ := liouville_of_polynomial_growth M F hFdiff ⟨C0, hFg⟩
  exact ⟨p, hpd, fun z hz => by rw [← hFS z hz, hp z]⟩

end NonPolarizableAndCovers

end
