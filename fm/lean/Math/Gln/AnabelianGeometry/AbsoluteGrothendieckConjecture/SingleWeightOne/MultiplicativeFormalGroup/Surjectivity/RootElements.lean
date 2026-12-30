import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Surjectivity.RootSpectralNorm

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
  MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

def rootBasisMonomial (n : ℕ) (i : Fin S.g) : S.Ainf := S.mono (((p : ℚ_[p]) ^ n)⁻¹ • multLeafBasisVec S hgh i) 1

theorem e_lat0 (i : Fin S.g) : multLeafBasisVec S hgh i ∈ S.lat 0 := by
  intro j
  simp only [multLeafBasisVec, pow_zero]
  rw [Pi.single_apply]
  split_ifs <;> simp

theorem inv_pow_smul_mem_lat {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (n : ℕ) :
    ((p : ℚ_[p]) ^ n)⁻¹ • a ∈ S.lat n := by
  intro j
  have h := ha j
  rw [pow_zero] at h
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, norm_pow, Padic.norm_p, inv_pow, inv_inv]
  calc (p : ℝ) ^ n * ‖a j‖ ≤ (p : ℝ) ^ n * 1 := mul_le_mul_of_nonneg_left h (by positivity)
    _ = (p : ℝ) ^ n := mul_one _

theorem rootBasisMonomial_mem (n : ℕ) (i : Fin S.g) : rootBasisMonomial S hgh n i ∈ S.A n ⊤ :=
  Subring.subset_closure ⟨_, inv_pow_smul_mem_lat S (e_lat0 S hgh i) n, 1, one_mem _, rfl⟩

theorem mono_one_pow_eq_mono_nsmul (a : padicRationalSpace p S.h) (m : ℕ) : S.mono a 1 ^ m = S.mono (m • a) 1 := by
  induction m with
  | zero => rw [pow_zero, zero_smul, mono_zero_one]
  | succ m ih => rw [pow_succ, ih, mono_mul_mono_eq, mul_one, succ_nsmul]

theorem rootBasisMonomial_pow (n c : ℕ) (i : Fin S.g) :
    rootBasisMonomial S hgh n i ^ (p ^ (n + c)) = S.mono ((p : ℚ_[p]) ^ c • multLeafBasisVec S hgh i) 1 := by
  rw [rootBasisMonomial, mono_one_pow_eq_mono_nsmul, ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul]
  congr 2
  have hp0 : (p : ℚ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  push_cast
  rw [pow_add]
  field_simp

theorem rootBasisMonomial_pow_sub_one (n c : ℕ) (i : Fin S.g)
    (hT : (p : ℚ_[p]) ^ c • multLeafBasisVec S hgh i ∈ S.T) :
    S.snorm (rootBasisMonomial S hgh n i ^ (p ^ (n + c)) - 1) < expConvergenceRadius p := by
  set t := (p : ℚ_[p]) ^ c • multLeafBasisVec S hgh i
  have hsmall : ∀ j, S.rad j * ‖S.lin t j‖ < expConvergenceRadius p :=
    (aedeca_mem_small S).1 ((mem_smallSubgroup_iff_mem_small S).2 hT)
  have hE : S.expLin (S.lin t) ∈ S.PolydiscTateAlgebra ⊤ :=
    w_exp_mem (S := S) _ (fun _ => Subfield.mem_top _) hsmall
  have e : rootBasisMonomial S hgh n i ^ (p ^ (n + c)) - 1 = S.mono 0 (S.expLin (S.lin t) - 1) := by
    rw [rootBasisMonomial_pow, mono_one_eq_mono_zero_expLin S hT, ← mono_zero_one S]
    simp only [W4Base.mono, ← map_sub, AddMonoidAlgebra.single_sub]
  rw [e]
  obtain ⟨i0, hi0⟩ := Finite.exists_max fun j => S.rad j * ‖S.lin t j‖
  have hg := w_exp_sub_one (S := S) (S.lin t) hsmall i0 hi0
  have h1 := snorm_sum_mono_le S {0} (fun _ => S.expLin (S.lin t) - 1)
    (fun _ _ => sub_mem hE (one_mem _)) (M := S.gauss (S.expLin (S.lin t) - 1))
    (by rw [hg]; exact mul_nonneg (aedeca_rad_pos S i0).le (norm_nonneg _)) (fun _ _ => le_rfl)
  rw [Finset.sum_singleton] at h1
  exact lt_of_le_of_lt h1 (by rw [hg]; exact hsmall i0)

theorem rootBasisMonomial_desc (n c : ℕ) (i : Fin S.g)
    (hT : (p : ℚ_[p]) ^ c • multLeafBasisVec S hgh i ∈ S.T) :
    ∀ j, j ≤ n + c → S.snorm (rootBasisMonomial S hgh n i ^ (p ^ (n + c - j)) - 1) <
      expConvergenceRadius p ^ (((p : ℝ) ^ j)⁻¹) := by
  have hom0 : 0 < expConvergenceRadius p := componentDecomposition_lemma1
  have hom1 : expConvergenceRadius p < 1 := expConvergenceRadius_lt_one
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hZ : rootBasisMonomial S hgh n i ∈ tateRepresentableSubring S := A_le_R0 S n (rootBasisMonomial_mem S hgh n i)
  intro j
  induction j with
  | zero =>
    intro _
    rw [Nat.sub_zero, pow_zero, inv_one, Real.rpow_one]
    exact rootBasisMonomial_pow_sub_one S hgh n c i hT
  | succ j ih =>
    intro hj
    have hIH := ih (by omega)
    set a := p ^ (n + c - (j + 1))
    have hy : rootBasisMonomial S hgh n i ^ a - 1 ∈ tateRepresentableSubring S := sub_mem (pow_mem hZ _) (one_mem _)
    have hpow : (1 + (rootBasisMonomial S hgh n i ^ a - 1)) ^ p - 1 =
        rootBasisMonomial S hgh n i ^ (p ^ (n + c - j)) - 1 := by
      rw [add_sub_cancel, ← pow_mul]
      congr 2
      rw [show n + c - j = (n + c - (j + 1)) + 1 by omega, pow_succ]
    have hexp_lt : ((p : ℝ) ^ (j + 1))⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp1 (by omega))
    have ht : expConvergenceRadius p < expConvergenceRadius p ^ (((p : ℝ) ^ (j + 1))⁻¹) := by
      conv_lhs => rw [← Real.rpow_one (expConvergenceRadius p)]
      exact Real.rpow_lt_rpow_of_exponent_gt hom0 hom1 hexp_lt
    refine snorm_lt_of_snorm_one_add_pow_sub_one_lt S hy ht ?_
    rw [hpow, ← Real.rpow_mul_natCast hom0.le]
    have : ((p : ℝ) ^ (j + 1))⁻¹ * (p : ℝ) = ((p : ℝ) ^ j)⁻¹ := by
      rw [pow_succ]; field_simp
    rw [this]
    exact hIH

theorem expConvergenceRadius_rpow_le_levelRadius (N : ℕ) : expConvergenceRadius p ^ (((p : ℝ) ^ N)⁻¹) ≤ levelRadius p N := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  unfold expConvergenceRadius levelRadius
  rw [← Real.rpow_mul hp0.le]
  apply Real.rpow_le_rpow_of_exponent_le hp1.le
  have hA : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hP : (0 : ℝ) < (p : ℝ) ^ N := by positivity
  rw [Nat.cast_pow, pow_succ]
  have e1 : -(1 : ℝ) / ((p : ℝ) - 1) * ((p : ℝ) ^ N)⁻¹ = -(1 / (((p : ℝ) - 1) * (p : ℝ) ^ N)) := by
    field_simp
  have e2 : -(1 : ℝ) / ((p : ℝ) ^ N * p) = -(1 / ((p : ℝ) * (p : ℝ) ^ N)) := by
    rw [mul_comm]; ring
  rw [e1, e2, neg_le_neg_iff]
  apply one_div_le_one_div_of_le (mul_pos hA hP)
  exact mul_le_mul_of_nonneg_right (by linarith) hP.le

theorem snorm_rootBasisMonomial_sub_one_lt (n c : ℕ) (i : Fin S.g)
    (hT : (p : ℚ_[p]) ^ c • multLeafBasisVec S hgh i ∈ S.T) :
    S.snorm (rootBasisMonomial S hgh n i - 1) < radiusShiftUp (p := p) c n := by
  have h := rootBasisMonomial_desc S hgh n c i hT (n + c) le_rfl
  rw [Nat.sub_self, pow_zero, pow_one] at h
  exact lt_of_lt_of_le h (expConvergenceRadius_rpow_le_levelRadius (n + c))

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
