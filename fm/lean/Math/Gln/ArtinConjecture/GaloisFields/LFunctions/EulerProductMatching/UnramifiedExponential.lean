import Gln.ArtinConjecture.GaloisFields.LFunctions.RankinSelbergConvexity.EulerProductBound
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology Complex Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.entMatch
open LocalCorrespondence LocalCorrespondence.LF
variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem det_trace_eig {M : Matrix (Fin n) (Fin n) ℂ} (b : Module.Basis (Fin n) ℂ (Fin n → ℂ)) (μ : Fin n → ℂ)
    (h : ∀ i, M *ᵥ b i = μ i • b i) (c : ℂ) (m : ℕ) :
    (1 - c • M).det = ∏ i, (1 - c * μ i) ∧ (M ^ m).trace = ∑ i, μ i ^ m := by
  have hT : LinearMap.toMatrix b b (Matrix.toLin' M) = diagonal μ := by
    ext i j
    rw [LinearMap.toMatrix_apply, Matrix.toLin'_apply, h j, map_smul, b.repr_self]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  constructor
  · rw [← LinearMap.det_toLin', ← LinearMap.det_toMatrix b]
    have : LinearMap.toMatrix b b (Matrix.toLin' (1 - c • M)) = diagonal fun i => 1 - c * μ i := by
      rw [map_sub, map_smul, Matrix.toLin'_one, map_sub, map_smul, LinearMap.toMatrix_id, hT]
      ext i j; by_cases hij : i = j <;> simp [diagonal, hij]
    rw [this, det_diagonal]
  · have h1 : (M ^ m).trace = LinearMap.trace ℂ _ (Matrix.toLin' (M ^ m)) := (Matrix.trace_toLin'_eq _).symm
    have hp : ∀ k : ℕ, LinearMap.toMatrix b b (Matrix.toLin' M ^ k) = diagonal μ ^ k := fun k => by
      induction k with
      | zero => simp [LinearMap.toMatrix_one]
      | succ k ih => rw [pow_succ, LinearMap.toMatrix_mul, ih, hT, pow_succ]
    rw [h1, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.toLin'_pow, hp, diagonal_pow, trace_diagonal]
    rfl

theorem detOn_top (A : Mat n) : detOn A ⊤ = A.det := by
  have h : ∀ a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)), A.mulVecLin a ∈ (⊤ : Submodule ℂ (Fin n → ℂ)) := fun _ _ => trivial
  unfold detOn
  rw [dif_pos h, ← LinearMap.det_conj _ (Submodule.topEquiv : (⊤ : Submodule ℂ (Fin n → ℂ)) ≃ₗ[ℂ] Fin n → ℂ)]
  exact (congrArg LinearMap.det (LinearMap.ext fun v => rfl)).trans (LinearMap.det_toLin' A)

theorem q_pos (x : LocalCorrespondence.LF) : (0 : ℝ) < x.q := by linarith [ArtinGaloisProofs.SmallParameterLocalFactorBounds.qR_one_lt x]

theorem q_cpow_neg_ne_zero (x : LocalCorrespondence.LF) (s : ℂ) : (x.q : ℂ) ^ (-s) ≠ 0 := fun e => by
  have := norm_cpow_eq_rpow_re_of_pos (q_pos x) (-s)
  rw [ofReal_natCast, e, norm_zero] at this
  linarith [Real.rpow_pos_of_pos (q_pos x) (-s).re]

theorem norm_q_cpow_neg (x : LocalCorrespondence.LF) (s : ℂ) : ‖(x.q : ℂ) ^ (-s)‖ = (x.q : ℝ) ^ (-s.re) := by
  have := norm_cpow_eq_rpow_re_of_pos (q_pos x) (-s)
  rw [ofReal_natCast] at this; rw [this, neg_re]

theorem Linv_ne_zero_of_rpow_lt_one {U : WD x n} {Φ : x.W} {θ : ℝ} (hG : ArtinGaloisProofs.a12_ht.Gd Φ θ U) (s : ℂ)
    (hy : (x.q : ℝ) ^ (θ - s.re) < 1) : U.WeilDeligneLFactorInv Φ s ≠ 0 := by
  have hq := q_pos x
  have hst : ∀ a ∈ U.inertiaInvariantsKerMonodromy, (1 - (x.q : ℂ) ^ (-s) • U.ρ Φ).mulVecLin a ∈ U.inertiaInvariantsKerMonodromy := fun a ha => by
    rw [Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact sub_mem ha (Submodule.smul_mem _ _ (ArtinGaloisProofs.SmallParameterLocalFactorBounds.mulVec_mem_invN U Φ a ha))
  rw [WD.WeilDeligneLFactorInv, detOn, dif_pos hst]
  set f := (1 - (x.q : ℂ) ^ (-s) • U.ρ Φ).mulVecLin.restrict hst with hf
  rw [Module.End.det_eq_prod_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  refine Multiset.prod_ne_zero fun hz => ?_
  obtain ⟨a, ha⟩ := ((Module.End.hasEigenvalue_iff_isRoot_charpoly f 0).2
    (Polynomial.isRoot_of_mem_roots hz)).exists_hasEigenvector
  have hc := q_cpow_neg_ne_zero x s
  have e : (a : Fin n → ℂ) - (x.q : ℂ) ^ (-s) • (U.ρ Φ *ᵥ (a : Fin n → ℂ)) = (0 : ℂ) • (a : Fin n → ℂ) := by
    have := congrArg Subtype.val ha.apply_eq_smul
    simpa [hf, Matrix.sub_mulVec, Matrix.smul_mulVec] using this
  have e2 : U.ρ Φ *ᵥ (a : Fin n → ℂ) = ((1 - 0) / (x.q : ℂ) ^ (-s)) • (a : Fin n → ℂ) := by
    rw [div_eq_inv_mul, mul_smul, sub_smul, one_smul, ← e, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hN : U.N *ᵥ (a : Fin n → ℂ) = 0 := (Submodule.mem_inf.1 a.2).2
  have hμ := ArtinGaloisProofs.a12_ht.norm_frobenius_eigenvalue_ker_monodromy_le hG (fun e => ha.2 (Subtype.ext e)) hN e2
  rw [norm_div, ← ofReal_natCast, norm_cpow_eq_rpow_re_of_pos hq, div_le_iff₀ (Real.rpow_pos_of_pos hq _),
    ← Real.rpow_add hq, neg_re, ← sub_eq_add_neg] at hμ
  rw [sub_zero, norm_one] at hμ
  linarith

theorem unramified_lFactor_eq_exp {U : WD x n} {Φ : x.W} {θ : ℝ} (hG : ArtinGaloisProofs.a12_ht.Gd Φ θ U) (hU : U.Unr) (s : ℂ)
    (hy : (x.q : ℝ) ^ (θ - s.re) < 1) : ∃ L : ℂ,
    HasSum (fun m : ℕ => (U.ρ Φ ^ (m + 1)).trace * ((x.q : ℂ) ^ (-s)) ^ (m + 1) / ((m : ℂ) + 1)) L ∧
    (U.WeilDeligneLFactorInv Φ s)⁻¹ = Complex.exp L := by
  have hq := q_pos x
  obtain ⟨H, E, h1, h2, h3, b, μ, w, hb⟩ := hG
  have hG' : ArtinGaloisProofs.a12_ht.Gd Φ θ U := ⟨H, E, h1, h2, h3, b, μ, w, hb⟩
  set c := (x.q : ℂ) ^ (-s) with hc
  have hμ : ∀ i, ‖c * μ i‖ < 1 := fun i => by
    have := ArtinGaloisProofs.a12_ht.norm_frobenius_eigenvalue_ker_monodromy_le hG' (b.ne_zero i) (by rw [hU.1, Matrix.zero_mulVec]) (hb i).1
    rw [norm_mul, norm_q_cpow_neg]
    calc (x.q : ℝ) ^ (-s.re) * ‖μ i‖ ≤ (x.q : ℝ) ^ (-s.re) * (x.q : ℝ) ^ θ :=
          mul_le_mul_of_nonneg_left this (Real.rpow_nonneg hq.le _)
      _ = (x.q : ℝ) ^ (θ - s.re) := by rw [← Real.rpow_add hq]; ring_nf
      _ < 1 := hy
  have hne : ∀ i, 1 - c * μ i ≠ 0 := fun i e => by
    have := hμ i; rw [show c * μ i = 1 from (sub_eq_zero.1 e).symm] at this; simp at this
  have hinv : U.inertiaInvariantsKerMonodromy = ⊤ := by simp [WD.inertiaInvariantsKerMonodromy, hU.1, hU.2]
  have hL : U.WeilDeligneLFactorInv Φ s = (1 - c • U.ρ Φ).det := by
    rw [WD.WeilDeligneLFactorInv, hinv]; exact ArtinGaloisProofs.entMatch.detOn_top _
  have hdt := det_trace_eig b μ (fun i => (hb i).1) c
  refine ⟨∑ i, -Complex.log (1 - c * μ i), ?_, ?_⟩
  · have hs : ∀ i, HasSum (fun m : ℕ => (c * μ i) ^ (m + 1) / ((m : ℂ) + 1)) (-Complex.log (1 - c * μ i)) := fun i => by
      have := Complex.hasSum_taylorSeries_neg_log (hμ i)
      rw [← hasSum_nat_add_iff' 1] at this
      simpa using this
    convert hasSum_sum fun i _ => hs i using 1
    funext m
    rw [(hdt (m + 1)).2, Finset.sum_mul, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => by ring
  · rw [hL, (hdt 0).1, Complex.exp_sum, ← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Complex.exp_neg, Complex.exp_log (hne i)]

end ArtinGaloisProofs.entMatch
