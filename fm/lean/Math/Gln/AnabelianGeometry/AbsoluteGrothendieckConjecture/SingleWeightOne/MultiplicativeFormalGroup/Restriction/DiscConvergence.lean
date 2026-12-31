import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.MultiplicativeFormalGroup.Restriction.Radii
import Gln.ForMathlib.Compatibility.MemLp

namespace AbsoluteGrothendieck.MultivariableSenOperator.Leaf

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.TateGaussNorm AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.KummerRestrictionMaps AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
  MvPowerSeries Finsupp Filter Topology

noncomputable section

variable {p : ℕ} [hpF : Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable (S : W4Base p Cp G) (hgh : S.g = S.h)

theorem scaledLogFamily_restr {c n : ℕ} (hcn : c ≤ n)
    (hN : ∀ j i, (p : ℝ)⁻¹ ^ c * ‖multLeafLinMatrixInv S hgh j i‖ ≤ S.rad j) (j : Fin S.g) :
    IsRestricted (fun _ : Fin S.g => levelRadius p (n - c)) (scaledLogFamily S hgh n j) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => levelRadius p (n - c)) (scaledLogFamily S hgh n j) ≤ S.rad j := by
  set r := levelRadius p (n - c) with hr
  have hr0 : 0 < r := levelRadius_pos₂ (n - c)
  have hP0 : (0 : ℝ) < p := by exact_mod_cast hpF.out.pos
  have hlog := fun i => log_restr S (n - c) i
  constructor
  · refine isRestricted.mul _ (isRestricted_C _ _) ?_
    rw [multLeafLogCoord]
    have : ∀ s : Finset (Fin S.g), IsRestricted (fun _ : Fin S.g => r)
        (∑ i ∈ s, C (multLeafLinMatrixInv S hgh j i) * logOnePlusVar S i) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simpa using isRestricted_zero (R := Cp) (fun _ : Fin S.g => r)
      | insert a s has ih =>
        rw [Finset.sum_insert has]
        exact isRestricted.add _ (isRestricted.mul _ (isRestricted_C _ _) (hlog a).1) ih
    exact this _
  · refine polyradiusGaussNorm_le_of_forall_le (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S j).le fun t => ?_
    have hw : 0 < t.prod (fun _ k => r ^ k) := polyradius_prod_pow_pos₂ (fun _ => hr0) t
    rw [scaledLogFamily, multLeafLogCoord, coeff_C_mul, map_sum, norm_mul, norm_pow, S.norm_p, mul_assoc]
    have hb : ∀ i ∈ Finset.univ, ‖coeff t (C (multLeafLinMatrixInv S hgh j i) * logOnePlusVar S i)‖ ≤
        (p : ℝ) ^ n * S.rad j / t.prod (fun _ k => r ^ k) := by
      intro i _
      rw [le_div_iff₀ hw, coeff_C_mul, norm_mul, mul_assoc]
      have h1 := norm_coeff_mul_le_polyradiusGaussNorm (hlog i).1 t
      have h2 : ‖coeff t (logOnePlusVar S i)‖ * t.prod (fun _ k => r ^ k) ≤ (p : ℝ) ^ (n - c) :=
        h1.trans (hlog i).2
      have h3 : (p : ℝ) ^ (n - c) * ‖multLeafLinMatrixInv S hgh j i‖ ≤ (p : ℝ) ^ n * S.rad j := by
        have h4 := hN j i
        have h5 : (p : ℝ) ^ n = (p : ℝ) ^ (n - c) * (p : ℝ) ^ c := by
          rw [← pow_add, Nat.sub_add_cancel hcn]
        rw [h5, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [inv_pow] at h4
        rwa [inv_mul_le_iff₀ (by positivity)] at h4
      calc ‖multLeafLinMatrixInv S hgh j i‖ * (‖coeff t (logOnePlusVar S i)‖ * t.prod (fun _ k => r ^ k))
          ≤ ‖multLeafLinMatrixInv S hgh j i‖ * (p : ℝ) ^ (n - c) :=
            mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
        _ ≤ (p : ℝ) ^ n * S.rad j := by rw [mul_comm]; exact h3
    have hs := IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
      (div_nonneg (mul_nonneg (by positivity) (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S j).le) hw.le) hb
    rw [le_div_iff₀ hw] at hs
    calc (p : ℝ)⁻¹ ^ n * (‖∑ i, coeff t (C (multLeafLinMatrixInv S hgh j i) * logOnePlusVar S i)‖ *
          t.prod (fun _ k => r ^ k))
        ≤ (p : ℝ)⁻¹ ^ n * ((p : ℝ) ^ n * S.rad j) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = S.rad j := by rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hP0.ne', one_pow, one_mul]

theorem gaussNorm_subst_scaledLogFamily_le_gauss {c n : ℕ} (hcn : c ≤ n)
    (hN : ∀ j i, (p : ℝ)⁻¹ ^ c * ‖multLeafLinMatrixInv S hgh j i‖ ≤ S.rad j) {f : S.PS} (hf : f ∈ S.PolydiscTateAlgebra ⊤) :
    IsRestricted (fun _ : Fin S.g => levelRadius p (n - c)) (subst (scaledLogFamily S hgh n) f) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => levelRadius p (n - c)) (subst (scaledLogFamily S hgh n) f) ≤
        S.gauss f :=
  subst_gauss S.rad (AbsoluteGrothendieck.PadicPeriodAnalysis.ComponentDecomposition.PartA.aedeca_rad_pos S) _ (fun _ => levelRadius_pos₂ _)
    (scaledLogFamily_const S hgh n) (fun j => (scaledLogFamily_restr S hgh hcn hN j).1)
    (fun j => (scaledLogFamily_restr S hgh hcn hN j).2) (Subring.mem_inf.1 hf).1

theorem bin_restr {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (c : ℤ_[p]) :
    IsRestricted (fun _ : Fin 1 => r) (padicBinomialSeries₂ S.ι c) ∧
      polyradiusGaussNorm (fun _ : Fin 1 => r) (padicBinomialSeries₂ S.ι c) ≤ 1 := by
  have hc : ∀ t : Fin 1 →₀ ℕ, ‖coeff t (padicBinomialSeries₂ S.ι c)‖ ≤ 1 := fun t => by
    rw [coeff_padicBinomialSeries]; exact norm_iota_padicInt_le_one₂ S _
  constructor
  · have hinj : Function.Injective (fun t : Fin 1 →₀ ℕ => t 0) := fun s t h =>
      Finsupp.ext fun i => by rw [Subsingleton.elim i 0]; exact h
    have hlim : Tendsto (fun n : ℕ => r ^ n) cofinite (𝓝 0) := by
      rw [Nat.cofinite_eq_atTop]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1
    show Tendsto (fun t : Fin 1 →₀ ℕ => ‖coeff t (padicBinomialSeries₂ S.ι c)‖ * t.prod (fun _ k => r ^ k))
      cofinite (𝓝 0)
    refine squeeze_zero (fun t => ?_) (fun t => ?_) (hlim.comp hinj.tendsto_cofinite)
    · exact mul_nonneg (norm_nonneg _) (polyradius_prod_pow_pos₂ (fun _ => hr0) t).le
    · rw [prod_pow_fin_one_eq_pow, Function.comp_apply]
      exact mul_le_of_le_one_left (pow_nonneg hr0.le _) (hc t)
  · refine polyradiusGaussNorm_le_of_forall_le zero_le_one fun t => ?_
    rw [prod_pow_fin_one_eq_pow]
    exact mul_le_one₀ (hc t) (pow_nonneg hr0.le _) (pow_le_one₀ hr0.le hr1.le)

theorem isRestricted_multLeafGroupElement_and_norm_le_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (a : padicRationalSpace p S.h) :
    IsRestricted (fun _ : Fin S.g => r) (multLeafGroupElement S hgh a) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (multLeafGroupElement S hgh a) ≤ 1 := by
  have hpw : ∀ k, IsRestricted (fun _ : Fin S.g => r) (onePlusVarPow S k (multLeafIntCoord S hgh a k)) ∧
      polyradiusGaussNorm (fun _ : Fin S.g => r) (onePlusVarPow S k (multLeafIntCoord S hgh a k)) ≤ 1 := by
    intro k
    obtain ⟨h1, h2⟩ := bin_restr S hr0 hr1 (multLeafIntCoord S hgh a k)
    obtain ⟨h3, h4⟩ := subst_gauss (fun _ : Fin 1 => r) (fun _ => hr0)
      (fun _ : Fin S.g => r) (fun _ => hr0) (a := fun _ : Fin 1 => (X k : S.PS))
      (fun _ => constantCoeff_X k) (fun _ => X_restr S _ k)
      (fun _ => X_gauss S hr0 k) h1
    exact ⟨h3, h4.trans h2⟩
  obtain ⟨h1, h2⟩ := restr_prod (fun _ : Fin S.g => r) (fun _ => hr0)
    (fun k => onePlusVarPow S k (multLeafIntCoord S hgh a k)) Finset.univ (fun k _ => (hpw k).1)
  refine ⟨h1, h2.trans ?_⟩
  exact Finset.prod_le_one₀ (fun k _ => polyradiusGaussNorm_nonneg _ _) fun k _ => (hpw k).2

theorem k_mono_lat (hM : IsUnit (multLeafLinMatrix S hgh).det) (n : ℕ) {a : padicRationalSpace p S.h}
    (ha : a ∈ S.lat n) (f : S.PS) :
    ainfExpMapScaled S hgh n (S.mono a f) =
      subst (scaledLogFamily S hgh n) f * multLeafGroupElement S hgh ((p : ℚ_[p]) ^ n • a) := by
  have hpa : (p : ℚ_[p]) ^ n • a ∈ S.lat 0 := by
    intro i
    have h1 := ha i
    rw [pow_zero, Pi.smul_apply, smul_eq_mul, norm_mul, norm_pow, Padic.norm_p, inv_pow]
    rw [inv_mul_le_iff₀ (pow_pos (by exact_mod_cast hpF.out.pos) n), mul_one]
    exact h1
  have hp : ((p : ℚ_[p]) ^ n) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hpF.out.ne_zero)
  have h1 := ainfExpMapScaled_mono_eq_multLeafGroupElement S hgh hM n _ hpa
  rw [smul_smul, inv_mul_cancel₀ hp, one_smul, ainfExpMapScaled_mono] at h1
  have h2 : subst (scaledLogFamily S hgh n) (1 : S.PS) = 1 := by
    rw [← coe_substAlgHom (hasSubst_scaledLogFamily S hgh n), map_one]
  rw [h2, one_mul] at h1
  rw [ainfExpMapScaled_mono, h1]

end

end AbsoluteGrothendieck.MultivariableSenOperator.Leaf
