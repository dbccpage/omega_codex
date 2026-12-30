import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.Jets.Defs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.FormalGroupOperator.CyclotomicRadii
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenDataFromTilt.HodgeTateJets.TorsionPointRelations
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.WeierstrassInvariant.LatticeLowerBound
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Invariants.ComponentLemmas
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorRankOne.TorsionPointNormalForm.TaylorCoefficients
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.LeafBundleTheorem.PowerSeriesAction

namespace AbsoluteGrothendieck.MultivariableSenOperator.J

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.SenModuleBundle.Stmt AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt MvPowerSeries
  Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

theorem rho_mem_admissibleNormRadii₂ (m : ℕ) : torsionPointRadius p m ∈ admissibleNormRadii ℂ_[p] p := by
  have hp : p.Prime := Fact.out
  have hP : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hP0 : (0 : ℝ) < p := by linarith
  set N : ℕ := p ^ (m + 1) * (p - 1) with hN
  have hN0 : 0 < N := Nat.mul_pos (pow_pos hp.pos _) (Nat.sub_pos_of_lt hp.one_lt)
  have hNr : ((N : ℕ) : ℝ) = (p : ℝ) ^ (m + 1) * ((p : ℝ) - 1) := by
    rw [hN, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by
    have h1 : 2 ≤ p ^ (m + 1) := le_trans hp.two_le (Nat.le_self_pow (Nat.succ_ne_zero m) p)
    have h2 : 1 ≤ p - 1 := Nat.le_sub_of_add_le hp.two_le
    have : 2 ≤ N := by rw [hN]; nlinarith
    exact_mod_cast this
  refine ⟨?_, AbsoluteGrothendieck.SenDataFromTilt.J.torsionPointRadius_lt_one m, ?_⟩
  · unfold torsionPointRadius
    apply Real.rpow_le_rpow_of_exponent_le hP.le
    rw [← hNr, neg_div]
    apply neg_le_neg
    exact one_div_le_one_div_of_le (by norm_num) hN2
  · obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (p : ℂ_[p]) hN0
    refine ⟨a, ?_⟩
    have h1 : ‖a‖ ^ N = (p : ℝ)⁻¹ := by rw [← norm_pow, ha, (rankOneBaseCp p).norm_p]
    have h0 : 0 ≤ ‖a‖ := norm_nonneg _
    have hNr0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN0
    calc ‖a‖ = (‖a‖ ^ N) ^ ((1 : ℝ) / (N : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h0, mul_one_div_cancel hNr0.ne', Real.rpow_one]
      _ = torsionPointRadius p m := by
          rw [h1, torsionPointRadius, Real.inv_rpow hP0.le, ← hNr, neg_div, Real.rpow_neg hP0.le]

theorem exists_le_rho_of_lt_one {x : ℝ} (hx : x < 1) : ∃ m, x ≤ torsionPointRadius p m := by
  obtain ⟨m, hm⟩ := ((AbsoluteGrothendieck.SenDataFromTilt.FormalGroupOperator.tendsto_cyclotomicRadius_one (p := p)).eventually (lt_mem_nhds hx)).exists
  exact ⟨m, hm.le⟩

section Chars

variable (S : W4Base p ℂ_[p] (padicInertiaSubgroup p))

theorem exists_pow_smul_lat_zero_mem_T : ∃ M : ℕ, ∀ a ∈ S.lat 0, (p : ℚ_[p]) ^ M • a ∈ S.T := by
  obtain ⟨B, hB⟩ := (AbsoluteGrothendieck.PadicPeriodAnalysis.R.isCompact_lat₂ S 0).exists_bound_of_continuousOn
    (AbsoluteGrothendieck.PadicPeriodAnalysis.R.gnorm_cont S).continuousOn
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hom := AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.componentDecomposition_lemma1 (p := p)
  have hB1 : 0 < |B| + 1 := by positivity
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (div_pos hom hB1) (inv_lt_one_of_one_lt₀ hp1)
  refine ⟨M, fun a ha => ?_⟩
  show S.gnorm _ < expConvergenceRadius p
  have h1 := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.gnorm_pow_smul S M a
  have h2 : S.gnorm a ≤ |B| + 1 := by
    have := hB a ha
    rw [Real.norm_eq_abs] at this
    linarith [le_abs_self (S.gnorm a), le_abs_self B]
  have hq0 : 0 ≤ ((p : ℝ)⁻¹) ^ M := pow_nonneg (inv_nonneg.2 (Nat.cast_nonneg p)) M
  calc S.gnorm ((p : ℚ_[p]) ^ M • a) ≤ ((p : ℝ)⁻¹) ^ M * S.gnorm a := h1
    _ ≤ ((p : ℝ)⁻¹) ^ M * (|B| + 1) := mul_le_mul_of_nonneg_left h2 hq0
    _ < expConvergenceRadius p / (|B| + 1) * (|B| + 1) := mul_lt_mul_of_pos_right hM hB1
    _ = expConvergenceRadius p := by field_simp

theorem pow_smul_mem_lat_zero_of_mem_lat {n : ℕ} {a : padicRationalSpace p S.h} (ha : a ∈ S.lat n) :
    (p : ℚ_[p]) ^ n • a ∈ S.lat 0 := by
  intro i
  rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p, pow_zero]
  have h := ha i
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  calc ((p : ℝ)⁻¹) ^ n * ‖a i‖ ≤ ((p : ℝ)⁻¹) ^ n * (p : ℝ) ^ n :=
        mul_le_mul_of_nonneg_left h (pow_nonneg (inv_nonneg.2 hp0.le) n)
    _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ hp0.ne', one_pow]

theorem addChar_pow_prime_pow_eq_one_of_mem_lat (χ : AddChar (padicRationalSpace p S.h) ℂ_[p]) (hχ : ∀ t ∈ S.T, χ t = 1) {M : ℕ}
    (hM : ∀ a ∈ S.lat 0, (p : ℚ_[p]) ^ M • a ∈ S.T) {n : ℕ} {a : padicRationalSpace p S.h}
    (ha : a ∈ S.lat n) : χ a ^ (p ^ (n + M)) = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  apply hχ
  have e : (p ^ (n + M)) • a = (p : ℚ_[p]) ^ M • ((p : ℚ_[p]) ^ n • a) := by
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], smul_smul, Nat.cast_pow, ← pow_add, add_comm]
  rw [e]
  exact hM _ (pow_smul_mem_lat_zero_of_mem_lat S ha)

theorem norm_addChar_le_one_of_trivial_on_T (χ : AddChar (padicRationalSpace p S.h) ℂ_[p]) (hχ : ∀ t ∈ S.T, χ t = 1)
    (a : padicRationalSpace p S.h) : ‖χ a‖ ≤ 1 := by
  obtain ⟨M, hM⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.PeriodInvariants.T_exists S a
  have h1 : χ a ^ (p ^ M) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow]
    apply hχ
    rw [← Nat.cast_smul_eq_nsmul ℚ_[p], Nat.cast_pow]
    exact hM
  have h2 : ‖χ a‖ ^ (p ^ M) = 1 := by rw [← norm_pow, h1, norm_one]
  rw [pow_eq_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h2
  exact h2.le

end Chars

section Phi

variable {S : W4Base p ℂ_[p] (padicInertiaSubgroup p)} {L : LeafData S} (Y : leafFunctionData S L)

def taylorCharOfLift (χ : AddChar (padicRationalSpace p S.h) ℂ_[p]) (n : ℕ) (f : S.PS) : S.PS :=
  taylorExpansionAtChar S χ (Y.jt n f)

theorem mem_tateAlgebra_and_gaussNorm_le_of_radius_le {r r' : ℝ} (hr' : 0 < r') (h : r' ≤ r) {f : S.PS}
    (hf : f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r) :
    f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r' ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r') f ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) f := by
  have h := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.tateRestrictionBound_thm (C' := ℂ_[p]) (g := S.g) (fun _ => r) (fun _ => r')
    (fun _ => hr') (fun _ => h)
  exact ⟨h.1 hf, h.2 f hf⟩

theorem powerSeriesMapHypotheses_taylorCharOfLift (χ : AddChar (padicRationalSpace p S.h) ℂ_[p]) (hχ : ∀ t ∈ S.T, χ t = 1) {n : ℕ}
    (hn : L.n0 ≤ n) {r : ℝ} (hr : r ∈ admissibleNormRadii ℂ_[p] p) (hrn : Y.rho n ≤ r) :
    PowerSeriesMapHypotheses r (taylorCharOfLift Y χ n) := by
  obtain ⟨hr0, hr1⟩ := AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii hr
  have hρ0 : 0 < Y.rho n := (AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.pos_and_lt_one_of_mem_admissibleNormRadii (Y.rho_mem n)).1
  have hmem : ∀ f ∈ tateAlgebraEqualRadius ℂ_[p] S.g r, f ∈ tateAlgebraEqualRadius ℂ_[p] S.g (Y.rho n) := fun f hf =>
    (mem_tateAlgebra_and_gaussNorm_le_of_radius_le hρ0 hrn hf).1
  have htay : ∀ x, taylorExpansionAtChar S χ x = AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom S χ hχ x :=
    AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.taylorExpansionAtChar_eq_ainfTaylorHom S χ hχ
  refine ⟨hr0, hr1, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf f' hf'
    simp only [taylorCharOfLift, htay]
    rw [Y.jt_add n hn f (hmem f hf) f' (hmem f' hf'), map_add]
  · intro f hf f' hf'
    simp only [taylorCharOfLift, htay]
    rw [Y.jt_mul n hn f (hmem f hf) f' (hmem f' hf'), map_mul]
  · intro c
    simp only [taylorCharOfLift, htay]
    rw [Y.jt_C n hn c, AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom_mono, AddChar.map_zero_eq_one,
      AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_lin_zero, AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_expLin_zero, map_one, one_mul,
      one_mul]
  · intro f hf
    simp only [taylorCharOfLift, htay]
    have hf' := hmem f hf
    calc ‖constantCoeff (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom S χ hχ (Y.jt n f))‖ ≤ S.snorm (Y.jt n f) :=
          AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.norm_constantCoeff_ainfTaylorHom_le_snorm S χ hχ (norm_addChar_le_one_of_trivial_on_T S χ hχ) n _ (Y.levelRestriction_mem₂ n hn f hf')
      _ ≤ polyradiusGaussNorm (fun _ : Fin S.g => Y.rho n) f := Y.levelRestriction_norm n hn f hf'
      _ ≤ polyradiusGaussNorm (fun _ : Fin S.g => r) f := (mem_tateAlgebra_and_gaussNorm_le_of_radius_le hρ0 hrn hf).2
  · intro i
    simp only [taylorCharOfLift, htay]
    have hX : (X i : S.PS) ∈ tateAlgebraEqualRadius ℂ_[p] S.g (Y.rho n) := AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.X_mem_tateAlgebraEqualRadius₂ i _
    calc ‖constantCoeff (AbsoluteGrothendieck.SenModuleBundle.GroupRingTaylorExpansion.ainfTaylorHom S χ hχ (Y.jt n (X i)))‖ ≤ S.snorm (Y.jt n (X i)) :=
          AbsoluteGrothendieck.SenOperatorRankOne.TorsionPointNormalForm.norm_constantCoeff_ainfTaylorHom_le_snorm S χ hχ (norm_addChar_le_one_of_trivial_on_T S χ hχ) n _ (Y.levelRestriction_mem₂ n hn _ hX)
      _ ≤ polyradiusGaussNorm (fun _ : Fin S.g => Y.rho n) (X i) := Y.levelRestriction_norm n hn _ hX
      _ = Y.rho n := AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm.polyradiusGaussNorm_X (fun _ => hρ0) i
      _ ≤ r := hrn

end Phi

end

end AbsoluteGrothendieck.MultivariableSenOperator.J
