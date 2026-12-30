import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.DifferentiableBasis.Transfer.IntegralMatrix
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.SenDataFromTilt.Claim

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.BoundedMatrices AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.SenDataFromTilt.Arch Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem norm_prod_sub_prod_le_of_norm_sub_le {ι : Type} (s : Finset ι) (x y : ι → ℂ_[p]) {c : ℝ} (hc : 0 ≤ c)
    (hx : ∀ k ∈ s, ‖x k‖ ≤ 1) (hy : ∀ k ∈ s, ‖y k‖ ≤ 1) (h : ∀ k ∈ s, ‖x k - y k‖ ≤ c) :
    ‖∏ k ∈ s, x k - ∏ k ∈ s, y k‖ ≤ c := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hc]
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.prod_insert has]
    have ih' := ih (fun k hk => hx k (Finset.mem_insert_of_mem hk))
      (fun k hk => hy k (Finset.mem_insert_of_mem hk)) (fun k hk => h k (Finset.mem_insert_of_mem hk))
    have hPy : ‖∏ k ∈ s, y k‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun k hk => hy k (Finset.mem_insert_of_mem hk))
    have e : x a * ∏ k ∈ s, x k - y a * ∏ k ∈ s, y k =
        x a * (∏ k ∈ s, x k - ∏ k ∈ s, y k) + (x a - y a) * ∏ k ∈ s, y k := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hx a (Finset.mem_insert_self a s))).trans ih'
    · rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) hPy).trans (h a (Finset.mem_insert_self a s))

theorem norm_det_sub_det_le_of_norm_sub_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ_[p]) {c : ℝ} (hc : 0 ≤ c)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hB : ∀ i j, ‖B i j‖ ≤ 1) (h : ∀ i j, ‖A i j - B i j‖ ≤ c) :
    ‖A.det - B.det‖ ≤ c := by
  rw [Matrix.det_apply, Matrix.det_apply, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hc (fun σ _ => ?_)
  rw [← smul_sub, Units.smul_def, zsmul_eq_mul, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (IsUltrametricDist.norm_intCast_le_one _ _)).trans ?_
  exact norm_prod_sub_prod_le_of_norm_sub_le _ _ _ hc (fun k _ => hA _ _) (fun k _ => hB _ _) (fun k _ => h _ _)

section Tilt

variable {Cb : Type} [NontriviallyNormedField Cb] [IsUltrametricDist Cb] [CompleteSpace Cb]
  [CharP Cb p] [PerfectRing Cb p] [MulSemiringAction (baseGaloisGroup p) Cb]

theorem sharpRoot_prod (TD : CyclotomicTiltData p Cb) (N : ℕ) {ι : Type} (s : Finset ι) (x : ι → Cb) :
    sharpRoot p TD N (∏ k ∈ s, x k) = ∏ k ∈ s, sharpRoot p TD N (x k) := by
  simp [sharpRoot, map_prod]

theorem norm_sharpRoot_sum_sub_sum_le (TD : CyclotomicTiltData p Cb) (N : ℕ) {ι : Type} (s : Finset ι) (x : ι → Cb)
    (hx : ∀ k ∈ s, ‖x k‖ ≤ 1) :
    ‖sharpRoot p TD N (∑ k ∈ s, x k) - ∑ k ∈ s, sharpRoot p TD N (x k)‖ ≤ (p : ℝ)⁻¹ := by
  have hp0 := cast_prime_pos_real p
  have e : sharpRoot p TD N (∑ k ∈ s, x k) =
      TD.sharp (∑ k ∈ s, (iterateFrobeniusEquiv Cb p N).symm (x k)) := by
    simp [sharpRoot, map_sum]
  rw [e]
  refine norm_sharp_sum_sub_sum_sharp_le TD s _ (fun k hk => ?_)
  rw [norm_iterateFrobeniusEquiv_symm]; exact Real.rpow_le_one (norm_nonneg _) (hx k hk) (by positivity)

theorem norm_sharpRoot_neg_add_le (TD : CyclotomicTiltData p Cb) (N : ℕ) {y : Cb} (hy : ‖y‖ ≤ 1) :
    ‖sharpRoot p TD N (-y) + sharpRoot p TD N y‖ ≤ (p : ℝ)⁻¹ := by
  have hp0 := cast_prime_pos_real p
  set a := (iterateFrobeniusEquiv Cb p N).symm y
  have ha : ‖a‖ ≤ 1 := by
    rw [norm_iterateFrobeniusEquiv_symm]; exact Real.rpow_le_one (norm_nonneg _) hy (by positivity)
  have hna : ‖-a‖ ≤ 1 := by rw [norm_neg]; exact ha
  have key := TD.sharp_add a (-a) ha hna
  rw [add_neg_cancel, tiltData_sharp_zero TD] at key
  have e1 : sharpRoot p TD N (-y) = TD.sharp (-a) := by simp [sharpRoot, a, map_neg]
  have e2 : sharpRoot p TD N y = TD.sharp a := rfl
  rw [e1, e2]
  have e : TD.sharp (-a) + TD.sharp a = -(0 - TD.sharp a - TD.sharp (-a)) := by ring
  rw [e, norm_neg]; exact key

theorem norm_sharpRoot_det_sub_det_map_le (TD : CyclotomicTiltData p Cb) (N : ℕ) {d : ℕ} (A : Matrix (Fin d) (Fin d) Cb)
    (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖sharpRoot p TD N A.det - (A.map (sharpRoot p TD N)).det‖ ≤ (p : ℝ)⁻¹ := by
  have hp0 := cast_prime_pos_real p
  have hP : ∀ σ : Equiv.Perm (Fin d), ‖∏ i, A (σ i) i‖ ≤ 1 := fun σ => by
    rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => hA _ _)
  have hT : ∀ σ : Equiv.Perm (Fin d), ‖Equiv.Perm.sign σ • ∏ i, A (σ i) i‖ ≤ 1 := fun σ => by
    rw [Units.smul_def, zsmul_eq_mul, norm_mul]
    exact mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _) (norm_nonneg _) (hP σ)
  rw [Matrix.det_apply, Matrix.det_apply]
  have h1 := norm_sharpRoot_sum_sub_sum_le TD N Finset.univ (fun σ : Equiv.Perm (Fin d) =>
    Equiv.Perm.sign σ • ∏ i, A (σ i) i) (fun σ _ => hT σ)
  have h2 : ‖∑ σ : Equiv.Perm (Fin d), sharpRoot p TD N (Equiv.Perm.sign σ • ∏ i, A (σ i) i) -
      ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i, (A.map (sharpRoot p TD N)) (σ i) i‖ ≤
      (p : ℝ)⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun σ _ => ?_)
    simp only [Matrix.map_apply]
    rw [← sharpRoot_prod]
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs, one_smul, one_smul, sub_self, norm_zero]; positivity
    · rw [hs, Units.neg_smul, one_smul, Units.neg_smul, one_smul, sub_neg_eq_add]
      exact norm_sharpRoot_neg_add_le TD N (hP σ)
  have e : sharpRoot p TD N (∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i, A (σ i) i) -
      ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i, (A.map (sharpRoot p TD N)) (σ i) i =
      (sharpRoot p TD N (∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i, A (σ i) i) -
        ∑ σ : Equiv.Perm (Fin d), sharpRoot p TD N (Equiv.Perm.sign σ • ∏ i, A (σ i) i)) +
      (∑ σ : Equiv.Perm (Fin d), sharpRoot p TD N (Equiv.Perm.sign σ • ∏ i, A (σ i) i) -
        ∑ σ : Equiv.Perm (Fin d), Equiv.Perm.sign σ • ∏ i, (A.map (sharpRoot p TD N)) (σ i) i) := by
    ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)

theorem sharpRoot_family_gram_det_bound (TD : CyclotomicTiltData p Cb) (N : ℕ) {d : ℕ} (H' : Subgroup (baseGaloisGroup p))
    (Q : Finset (baseGaloisGroup p)) (e' : Fin d → Cb) (ep : ℝ) (γ' : baseGaloisGroup p)
    (he : ∀ i, ‖e' i‖ ≤ 1 ∧ isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (e' i)) (hep0 : 0 ≤ ep) (hep : ep < 1)
    (hdet : (p : ℝ) ^ (-ep) ≤ ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j)).det‖)
    (hγ : ∀ i, ‖γ' • e' i - e' i‖ ≤ (p : ℝ) ^ (-((p : ℝ) ^ N))) :
    (∀ i, ‖sharpRoot p TD N (e' i)‖ ≤ 1 ∧
      isFixedBySubgroup p (H' ⊓ cyclotomicCharKer p) (sharpRoot p TD N (e' i)) ∧
      ‖γ' • sharpRoot p TD N (e' i) - sharpRoot p TD N (e' i)‖ ≤ (p : ℝ)⁻¹) ∧
    (p : ℝ) ^ (-ep) ≤
      ‖(Matrix.of fun i j => ∑ q ∈ Q, q • (sharpRoot p TD N (e' i) * sharpRoot p TD N (e' j))).det‖ := by
  have hp0 := cast_prime_pos_real p
  have hp1 := p_one_lt p
  refine ⟨fun i => ⟨sharpRoot_norm_le_one TD N (he i).1, ?_, ?_⟩, ?_⟩
  · refine fix_intro p (fun σ hσ => ?_)
    rw [← sharpRoot_smul TD N σ (e' i), (he i).2 σ hσ]
  · rw [← sharpRoot_smul TD N γ' (e' i)]
    exact sharpRoot_close TD N (he i).1 (hγ i)
  · set Ge : Matrix (Fin d) (Fin d) Cb := Matrix.of fun i j => ∑ q ∈ Q, q • (e' i * e' j) with hGe
    set Gb : Matrix (Fin d) (Fin d) ℂ_[p] :=
      Matrix.of fun i j => ∑ q ∈ Q, q • (sharpRoot p TD N (e' i) * sharpRoot p TD N (e' j)) with hGb
    have hql : ∀ (q : baseGaloisGroup p) i j, ‖q • (e' i * e' j)‖ ≤ 1 := fun q i j => by
      rw [TD.isom, norm_mul]; exact mul_le_one₀ (he i).1 (norm_nonneg _) (he j).1
    have hGe1 : ∀ i j, ‖Ge i j‖ ≤ 1 := fun i j =>
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun q _ => hql q i j)
    have hGb1 : ∀ i j, ‖Gb i j‖ ≤ 1 := fun i j => by
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one (fun q _ => ?_)
      rw [norm_baseGaloisGroup_smul, norm_mul]
      exact mul_le_one₀ (sharpRoot_norm_le_one TD N (he i).1) (norm_nonneg _)
        (sharpRoot_norm_le_one TD N (he j).1)
    have hent : ∀ i j, ‖(Ge.map (sharpRoot p TD N)) i j - Gb i j‖ ≤ (p : ℝ)⁻¹ := by
      intro i j
      have e1 : Gb i j = ∑ q ∈ Q, sharpRoot p TD N (q • (e' i * e' j)) := by
        simp only [hGb, Matrix.of_apply]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        rw [← sharpRoot_mul, sharpRoot_smul]
      rw [e1, Matrix.map_apply]
      exact norm_sharpRoot_sum_sub_sum_le TD N Q _ (fun q _ => hql q i j)
    have hd1 := norm_det_sub_det_le_of_norm_sub_le (Ge.map (sharpRoot p TD N)) Gb (by positivity)
      (fun i j => sharpRoot_norm_le_one TD N (hGe1 i j)) hGb1 hent
    have hd2 := norm_sharpRoot_det_sub_det_map_le TD N Ge hGe1
    have hd : ‖sharpRoot p TD N Ge.det - Gb.det‖ ≤ (p : ℝ)⁻¹ := by
      have e : sharpRoot p TD N Ge.det - Gb.det =
          (sharpRoot p TD N Ge.det - (Ge.map (sharpRoot p TD N)).det) +
          ((Ge.map (sharpRoot p TD N)).det - Gb.det) := by ring
      rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hd2 hd1)
    set e : ℝ := ((p : ℝ) ^ N)⁻¹ with he'
    have he0 : 0 < e := by positivity
    have he1 : e ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hp1.le)
    have hpr : (p : ℝ) ^ (-(ep * e)) ≤ ‖sharpRoot p TD N Ge.det‖ := by
      rw [norm_sharpRoot_eq_rpow TD N Ge.det]
      calc (p : ℝ) ^ (-(ep * e)) = ((p : ℝ) ^ (-ep)) ^ e := by
            rw [← Real.rpow_mul hp0.le]; ring_nf
        _ ≤ ‖Ge.det‖ ^ e := Real.rpow_le_rpow (by positivity) hdet he0.le
    have hlt : (p : ℝ)⁻¹ < (p : ℝ) ^ (-(ep * e)) := by
      rw [← Real.rpow_neg_one]
      exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by nlinarith)
    have hge : ‖sharpRoot p TD N Ge.det‖ ≤ ‖Gb.det‖ := by
      have h3 := IsUltrametricDist.norm_add_le_max (sharpRoot p TD N Ge.det - Gb.det) Gb.det
      rw [sub_add_cancel] at h3
      rcases le_max_iff.mp h3 with h4 | h4
      · exact absurd (h4.trans hd) (not_le.mpr (hlt.trans_le hpr))
      · exact h4
    calc (p : ℝ) ^ (-ep) ≤ (p : ℝ) ^ (-(ep * e)) := by
          apply Real.rpow_le_rpow_of_exponent_le hp1.le
          nlinarith
      _ ≤ _ := hpr.trans hge

end Tilt

end

end AbsoluteGrothendieck.SenDataFromTilt.Claim
