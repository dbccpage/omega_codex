import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.Exponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussPointSenTheory.LeafPullback.ChainRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeLeafOperator.SpectralNormBound

namespace AbsoluteGrothendieck.GaussPointSenTheory.LeafPullback₃

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt
  AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.KummerSupNorm AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator MvPowerSeries Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S}


theorem exp2_pderiv_expLin (S : W4Base p Cp G) (lam : Fin S.g → Cp) (i : Fin S.g) :
    pderiv (R := Cp) i (S.expLin lam) = C (lam i) * S.expLin lam := by
  classical
  ext I
  rw [coeff_pderiv, coeff_C_mul]
  change (∏ j, lam j ^ (I + Finsupp.single i 1 : Fin S.g →₀ ℕ) j / (((I + Finsupp.single i 1 : Fin S.g →₀ ℕ) j).factorial : Cp)) *
      ((I i : Cp) + 1) = lam i * ∏ j, lam j ^ I j / ((I j).factorial : Cp)
  rw [Fintype.prod_eq_mul_prod_compl i, Fintype.prod_eq_mul_prod_compl i]
  have hrest : ∏ j ∈ ({i}ᶜ : Finset (Fin S.g)),
      lam j ^ (I + Finsupp.single i 1 : Fin S.g →₀ ℕ) j / (((I + Finsupp.single i 1 : Fin S.g →₀ ℕ) j).factorial : Cp) =
      ∏ j ∈ ({i}ᶜ : Finset (Fin S.g)), lam j ^ I j / ((I j).factorial : Cp) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hji : j ≠ i := by simpa using hj
    simp [Ne.symm hji]
  rw [hrest]
  simp only [Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have hf : ((I i).factorial : Cp) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h1 : ((I i : Cp) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (I i)
  push_cast
  field_simp

theorem exp2_shift (S : W4Base p Cp G) (a : padicRationalSpace p S.h) :
    ∃ c : ℕ, (p ^ c : ℕ) • a ∈ S.T := by
  set M : ℝ := ∑ j, S.rad j * ‖S.lin a j‖ with hM
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hq : 0 < expConvergenceRadius p / (M + 1) := div_pos componentDecomposition_lemma1 (by linarith)
  obtain ⟨c, hc⟩ := exists_pow_lt_of_lt_one hq (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨c, ?_⟩
  apply (mem_smallSubgroup_iff_mem_small S).1
  rw [aedeca_mem_small]
  intro j
  rw [base_lin_nsmul, Pi.smul_apply, nsmul_eq_mul, norm_mul, Nat.cast_pow, norm_pow, S.norm_p]
  have hle : S.rad j * ‖S.lin a j‖ ≤ M := by
    rw [hM]
    exact Finset.single_le_sum (f := fun j => S.rad j * ‖S.lin a j‖)
      (fun j _ => mul_nonneg (aedeca_rad_pos S j).le (norm_nonneg _)) (Finset.mem_univ j)
  have hpc : 0 ≤ (p : ℝ)⁻¹ ^ c := by positivity
  calc S.rad j * ((p : ℝ)⁻¹ ^ c * ‖S.lin a j‖)
      = (p : ℝ)⁻¹ ^ c * (S.rad j * ‖S.lin a j‖) := by ring
    _ ≤ (p : ℝ)⁻¹ ^ c * (M + 1) := mul_le_mul_of_nonneg_left (by linarith) hpc
    _ < expConvergenceRadius p / (M + 1) * (M + 1) := mul_lt_mul_of_pos_right hc (by linarith)
    _ = expConvergenceRadius p := div_mul_cancel₀ _ (by linarith)

theorem ua_nsmul_eq_pow (Y : leafFunctionData S L) {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (m : ℕ) :
    Y.ua (m • a) = Y.ua a ^ m := by
  induction m with
  | zero => rw [zero_smul, Y.unit_zero₂, pow_zero]
  | succ m ih =>
    rw [succ_nsmul, Y.unit_add₂ _ (AddSubgroup.nsmul_mem _ ha m) _ ha, ih, pow_succ]

theorem exp2_Phi_const (Y : leafFunctionData S L) (i : Fin S.g) :
    constantCoeff (leafCoordinates Y i) = 0 := by
  induction i using Fin.cases with
  | zero => simpa [leafCoordinates] using Y.leafCoord_constantCoeff
  | succ l => simpa [leafCoordinates] using Y.transverseCoord_constantCoeff l

theorem exp2_pderiv_subst_exp (S : W4Base p Cp G) {b : Fin S.g → S.PS} (hb : HasSubst b)
    (lam : Fin S.g → Cp) (k : Fin S.g) :
    pderiv (R := Cp) k (subst b (S.expLin lam)) =
      pderiv (R := Cp) k (∑ i, C (lam i) * b i) * subst b (S.expLin lam) := by
  rw [pderiv_subst_mvPowerSeries_chain_rule hb, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [exp2_pderiv_expLin, ← smul_eq_C_mul, subst_smul hb,
    show C (lam i) * b i = lam i • b i by rw [smul_eq_C_mul], Derivation.map_smul,
    smul_mul_assoc, smul_mul_assoc, mul_comm (subst b _)]

theorem pderiv_ua_of_mem_lat (Y : leafFunctionData S L) {a : padicRationalSpace p S.h} (ha : a ∈ S.lat 0) (k : Fin S.g) :
    pderiv (R := Cp) k (Y.ua a) = pderiv (R := Cp) k (∑ i, C (S.lin a i) * leafCoordinates Y i) * Y.ua a := by
  classical
  obtain ⟨c, hc⟩ := exp2_shift S a
  set n := L.n0 with hn
  set t : padicRationalSpace p S.h := (p ^ c : ℕ) • a with ht
  have hexp := ua_pow_smul_eq_subst_expLin Y (le_refl n) hc
  set M : ℕ := p ^ n * p ^ c with hMdef
  have hMa : ((p : ℚ_[p]) ^ n) • t = M • a := by
    rw [ht, ← Nat.cast_smul_eq_nsmul ℚ_[p], ← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, hMdef]
    push_cast
    rfl
  set b : Fin S.g → S.PS := fun i => C ((p : Cp) ^ n) * leafCoordinates Y i with hbdef
  have hb : HasSubst b := hasSubst_of_constantCoeff_zero fun i => by
    simp [hbdef, exp2_Phi_const]
  set U := Y.ua a with hU
  have hUM : U ^ M = subst b (S.expLin (S.lin t)) := by
    rw [hU, ← ua_nsmul_eq_pow Y ha, ← hMa, hexp]
  have hlin : ∑ i, C (S.lin t i) * b i = C (M : Cp) * ∑ i, C (S.lin a i) * leafCoordinates Y i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ht, base_lin_nsmul, Pi.smul_apply, nsmul_eq_mul, hbdef, hMdef]
    simp only [map_mul, map_pow, map_natCast]
    push_cast
    ring
  have hD := exp2_pderiv_subst_exp S hb (S.lin t) k
  rw [← hUM, hlin, ← smul_eq_C_mul, Derivation.map_smul, smul_eq_C_mul, pderiv_pow] at hD
  have hM1 : 1 ≤ M := Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos _) (pow_pos (Fact.out : p.Prime).pos _)
  have hUunit : IsUnit U := by
    rw [isUnit_iff_constantCoeff, hU, Y.unit_constantCoeff a ha]
    exact isUnit_one
  have hMunit : IsUnit ((M : S.PS)) := by
    rw [isUnit_iff_constantCoeff, map_natCast]
    have hp0 : 0 < p := (Fact.out : p.Prime).pos
    have hM0 : M ≠ 0 := (Nat.mul_pos (pow_pos hp0 _) (pow_pos hp0 _)).ne'
    exact (IsUnit.mk0 _ (by exact_mod_cast hM0))
  have hcast : (M : S.PS) = C (M : Cp) := (map_natCast C M).symm
  have hsplit : U ^ M = U ^ (M - 1) * U := by
    rw [← pow_succ, Nat.sub_add_cancel hM1]
  have key : ((M : S.PS) * U ^ (M - 1)) * pderiv (R := Cp) k U =
      ((M : S.PS) * U ^ (M - 1)) * (pderiv (R := Cp) k (∑ i, C (S.lin a i) * leafCoordinates Y i) * U) := by
    rw [hD, hsplit, hcast]
    ring
  exact (hMunit.mul (hUunit.pow _)).mul_left_cancel key
