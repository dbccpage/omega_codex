import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.BoundFromCoordinates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.Theorems

namespace AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.Snorm AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory AbsoluteGrothendieck.MultivariableSenOperator.Leaf
  AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem base_lin_nsmul (S : W4Base p Cp G) (m : ℕ) (a : padicRationalSpace p S.h) :
    S.lin (m • a) = m • S.lin a := by
  induction m with
  | zero => rw [zero_smul, zero_smul, aedeca_lin_zero]
  | succ m ih => rw [succ_nsmul, succ_nsmul, aedeca_lin_add, ih]

theorem exists_pow_smul_multLeafBasisVec_mem (S : W4Base p Cp G) (hgh : S.g = S.h) :
    ∃ c : ℕ, ∀ i, (p : ℚ_[p]) ^ c • multLeafBasisVec S hgh i ∈ S.T := by
  set M : ℝ := ∑ i, ∑ j, S.rad j * ‖S.lin (multLeafBasisVec S hgh i) j‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq : 0 < expConvergenceRadius p / (M + 1) := div_pos componentDecomposition_lemma1 (by linarith)
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one hq (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨c, fun i => ?_⟩
  apply (mem_smallSubgroup_iff_mem_small S).1
  rw [aedeca_mem_small]
  intro j
  have e : (p : ℚ_[p]) ^ c • multLeafBasisVec S hgh i = (p ^ c : ℕ) • multLeafBasisVec S hgh i := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p]]; push_cast; rfl
  rw [e, base_lin_nsmul, Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow,
    S.norm_p]
  have hle : S.rad j * ‖S.lin (multLeafBasisVec S hgh i) j‖ ≤ M := by
    rw [hM]
    refine le_trans ?_ (Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun j => S.rad j * ‖S.lin (multLeafBasisVec S hgh i) j‖)
      (fun j _ => mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)) (Finset.mem_univ j)
  have hpc : 0 ≤ (p : ℝ)⁻¹ ^ c := by positivity
  calc S.rad j * ((p : ℝ)⁻¹ ^ c * ‖S.lin (multLeafBasisVec S hgh i) j‖)
      = (p : ℝ)⁻¹ ^ c * (S.rad j * ‖S.lin (multLeafBasisVec S hgh i) j‖) := by ring
    _ ≤ (p : ℝ)⁻¹ ^ c * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hpc
    _ < expConvergenceRadius p / (M + 1) * (M + 1) := mul_lt_mul_of_pos_right hc (by linarith)
    _ = expConvergenceRadius p := div_mul_cancel₀ _ (by linarith)

theorem jt_X_eq_rootBasisMonomial_sub_one {S : W4Base p Cp G} {L : LeafData S} (Y : leafFunctionData S L) (hgh : S.g = S.h)
    (hua : ∀ i : Fin S.g, Y.ua (Pi.single (Fin.cast hgh i) 1) = 1 + X i) {n : ℕ} (hn : L.n0 ≤ n)
    (i : Fin S.g) : Y.jt n (X i) = rootBasisMonomial S hgh n i - 1 := by
  have hX : (X i : S.PS) = Y.ua (multLeafBasisVec S hgh i) + C (-1) := by
    rw [show multLeafBasisVec S hgh i = Pi.single (Fin.cast hgh i) 1 from rfl, hua, map_neg, map_one]
    ring
  have hmem : Y.ua (multLeafBasisVec S hgh i) ∈ tateAlgebraEqualRadius Cp S.g (Y.rho n) := by
    rw [show multLeafBasisVec S hgh i = Pi.single (Fin.cast hgh i) 1 from rfl, hua]
    exact add_mem (one_mem _) (X_mem_tateAlgebraEqualRadius _ i)
  rw [hX, Y.jt_add n hn _ hmem _ (C_mem_tateAlgebraEqualRadius _ _), Y.levelRestriction_unit n hn _ (e_lat0 S hgh i),
    Y.jt_C n hn]
  have hm : S.mono 0 (C (-1 : Cp)) = -1 := by
    rw [map_neg, map_one, W4Base.mono, AddMonoidAlgebra.single_neg, map_neg, ← W4Base.mono,
      mono_zero_one]
  rw [hm, ← sub_eq_add_neg]
  rfl

theorem rho_mem_admissibleNormRadii (hp3 : 3 ≤ p) (m : ℕ) : torsionPointRadius p m ∈ admissibleNormRadii ℂ_[p] p :=
  (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tiltRadiiCofinal_holds p hp3 _ (AbsoluteGrothendieck.SenDataFromTilt.Top.padicComplexTiltData p (by omega))).2.2.2.2.1 m

theorem leaf_jn_norm_le_gauss (hp3 : 3 ≤ p) (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) (L : LeafData S)
    (Y : leafFunctionData S L) (hM : isMultiplicativeGroupLeaf p S L Y) :
    ∃ (k0 n1 : ℕ), L.n0 ≤ n1 ∧ ∀ n, n1 ≤ n → ∀ f : S.PS,
      (∀ r ∈ admissibleNormRadii ℂ_[p] p, f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) →
        S.snorm (Y.jt n f) ≤ polyradiusGaussNorm (fun _ : Fin S.g => torsionPointRadius p (n + k0)) f := by
  obtain ⟨hgh, hua, -, -, -⟩ := hM
  obtain ⟨c, hc⟩ := exists_pow_smul_multLeafBasisVec_mem S hgh
  refine ⟨c, L.n0, le_rfl, fun n hn f hf => ?_⟩
  have hρ0 : 0 ≤ torsionPointRadius p (n + c) := by
    unfold torsionPointRadius; positivity
  refine snorm_jt_le_polyradiusGaussNorm_of_X Y hn hρ0 (fun i => ?_) f (hf _ (Y.rho_mem n))
    (hf _ (rho_mem_admissibleNormRadii hp3 (n + c)))
  rw [jt_X_eq_rootBasisMonomial_sub_one Y hgh hua hn i]
  exact ((snorm_rootBasisMonomial_sub_one_lt S hgh n c i (hc i)).le).trans
    (AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.r_le_rho p hp3 (n + c))

end

end AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator
