import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.Defs.PolydiscBundle
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.BinomialSeries.Properties

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG

open MvPowerSeries Finsupp AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄

noncomputable section

variable {Cp : Type} [NontriviallyNormedField Cp]

def invariantDerivationCoeff : Fin 1 → MvPowerSeries (Fin 1) Cp := fun _ => 1 + X 0

theorem invariantDerivationCoeff_int (i : Fin 1) (I : Fin 1 →₀ ℕ) : ‖coeff I (invariantDerivationCoeff (Cp := Cp) i)‖ ≤ 1 := by
  classical
  rw [invariantDerivationCoeff, map_add, coeff_one, coeff_X]
  split_ifs with h1 h2 h2 <;> simp_all

theorem invariantDerivation_apply (f : MvPowerSeries (Fin 1) Cp) :
    vectorFieldDerivation invariantDerivationCoeff f = (1 + X 0) * pderiv (R := Cp) 0 f := by
  simp [vectorFieldDerivation, powerSeriesPartialDeriv, invariantDerivationCoeff]

def mulInvariantDerivation : Derivation Cp (MvPowerSeries (Fin 1) Cp) (MvPowerSeries (Fin 1) Cp) :=
  vectorFieldDerivation invariantDerivationCoeff

theorem mulInvariantDerivation_apply (f : MvPowerSeries (Fin 1) Cp) :
    mulInvariantDerivation f = (1 + X 0) * pderiv (R := Cp) 0 f :=
  invariantDerivation_apply f

theorem mulInvariantDerivation_eq (f : MvPowerSeries (Fin 1) Cp) :
    mulInvariantDerivation f = C (1 : Cp) * vectorFieldDerivation invariantDerivationCoeff f := by
  rw [map_one, one_mul]
  rfl

def mulFormalLog : MvPowerSeries (Fin 1) Cp :=
  fun I => if I 0 = 0 then 0 else (-1) ^ (I 0 + 1) / (I 0 : Cp)

theorem mulFormalLog_coeff (I : Fin 1 →₀ ℕ) :
    coeff I (mulFormalLog (Cp := Cp)) = if I 0 = 0 then 0 else (-1) ^ (I 0 + 1) / (I 0 : Cp) := rfl

theorem mulFormalLog_coeff_single (n : ℕ) :
    coeff (single 0 n) (mulFormalLog (Cp := Cp)) =
      if n = 0 then 0 else (-1) ^ (n + 1) / (n : Cp) := by
  rw [mulFormalLog_coeff, single_eq_same]

theorem mulFormalLog_const : constantCoeff (mulFormalLog (Cp := Cp)) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, mulFormalLog_coeff]
  simp

theorem mulFormalLog_lin : coeff (single 0 1) (mulFormalLog (Cp := Cp)) = 1 := by
  rw [mulFormalLog_coeff_single]
  norm_num

theorem isUnit_det_linearCoeff_mulFormalLog (uF : Fin 0 → MvPowerSeries (Fin 1) Cp) :
    IsUnit (Matrix.det (Matrix.of fun (i j : Fin 1) =>
      coeff (single j 1) ((Fin.cons mulFormalLog uF : Fin 1 → MvPowerSeries (Fin 1) Cp) i))) := by
  rw [Matrix.det_unique]
  simp [mulFormalLog_lin]

theorem mulInvariantDerivation_log [CharZero Cp] : mulInvariantDerivation (mulFormalLog (Cp := Cp)) = 1 := by
  classical
  rw [mulInvariantDerivation_apply]
  refine finOne_ext_coeff_single fun n => ?_
  rw [coeff_one_add_X_mul_pderiv₂, mulFormalLog_coeff_single, mulFormalLog_coeff_single, coeff_one]
  rcases n with _ | m
  · simp
  · have h1 : ((m : Cp) + 1) ≠ 0 := Nat.cast_add_one_ne_zero m
    have h2 : ((m : Cp) + 1 + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, single_eq_zero]
    push_cast
    field_simp
    ring

section Norm

variable [IsUltrametricDist Cp] {p : ℕ} [hpF : Fact p.Prime]

theorem norm_natCast_eq_one_of_norm_prime_lt_one (hp : ‖(p : Cp)‖ < 1) {m : ℕ} (hm : ¬ p ∣ m) : ‖(m : Cp)‖ = 1 := by
  have hc : Nat.Coprime p m := (Nat.Prime.coprime_iff_not_dvd hpF.out).2 hm
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.2 hc
  have h1 : (u : Cp) * p + (v : Cp) * m = 1 := by
    have := congrArg (fun z : ℤ => (z : Cp)) huv
    push_cast at this
    exact this
  have hu : ‖(u : Cp) * p‖ < 1 := by
    rw [norm_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _)
      (IsUltrametricDist.norm_intCast_le_one Cp u)) hp
  have hmax := IsUltrametricDist.norm_add_le_max ((u : Cp) * p) ((v : Cp) * m)
  rw [h1, norm_one] at hmax
  have hv : 1 ≤ ‖(v : Cp) * m‖ := by
    rcases le_max_iff.1 hmax with h | h
    · exact absurd h (not_le.2 hu)
    · exact h
  rw [norm_mul] at hv
  have hv1 := IsUltrametricDist.norm_intCast_le_one Cp v
  have hm1 := IsUltrametricDist.norm_natCast_le_one Cp m
  refine le_antisymm hm1 ?_
  nlinarith [norm_nonneg (v : Cp), norm_nonneg (m : Cp)]

theorem inv_norm_natCast_le_self (hp : ‖(p : Cp)‖ = (p : ℝ)⁻¹) {k : ℕ} (hk : k ≠ 0) :
    ‖(k : Cp)‖⁻¹ ≤ k := by
  obtain ⟨e, m, hm, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hk p hpF.out.ne_one
  have hp1 : ‖(p : Cp)‖ < 1 := by
    rw [hp]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hpF.out.one_lt)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hk (by simp)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hm0
  push_cast
  rw [norm_mul, norm_pow, hp, norm_natCast_eq_one_of_norm_prime_lt_one hp1 hm, mul_one, inv_pow, inv_inv]
  exact le_mul_of_one_le_right (by positivity) hm1

theorem mulFormalLog_coeff_norm (hp : ‖(p : Cp)‖ = (p : ℝ)⁻¹) (I : Fin 1 →₀ ℕ) :
    ‖coeff I (mulFormalLog (Cp := Cp))‖ ≤ I 0 := by
  rw [mulFormalLog_coeff]
  split_ifs with h
  · simp
  · rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div]
    exact inv_norm_natCast_le_self hp h

theorem mulFormalLog_mem (hp : ‖(p : Cp)‖ = (p : ℝ)⁻¹) :
    ∀ r ∈ admissibleNormRadii Cp p, mulFormalLog ∈ tateAlgebraEqualRadius Cp 1 r := by
  intro r hr
  have hr0 : 0 ≤ r := le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) hr.1
  have hprod : ∀ t : Fin 1 →₀ ℕ, t.prod (fun (_ : Fin 1) (k : ℕ) => r ^ k) = r ^ (t 0) := by
    intro t
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero r), Fin.prod_univ_one]
  have hinj : Function.Injective (fun t : Fin 1 →₀ ℕ => t 0) := fun s t h => by
    rw [finOne_eq_single s, finOne_eq_single t]
    exact congrArg (single 0) h
  have hlim : Filter.Tendsto (fun n : ℕ => (n : ℝ) * r ^ n) Filter.cofinite (nhds 0) := by
    rw [Nat.cofinite_eq_atTop]
    exact tendsto_self_mul_const_pow_of_lt_one hr0 hr.2.1
  show Filter.Tendsto (fun t : Fin 1 →₀ ℕ => ‖coeff t mulFormalLog‖ * t.prod (fun _ k => r ^ k))
    Filter.cofinite (nhds 0)
  refine squeeze_zero (fun t => ?_) (fun t => ?_) (hlim.comp hinj.tendsto_cofinite)
  · rw [hprod]
    positivity
  · rw [hprod, Function.comp_apply]
    exact mul_le_mul_of_nonneg_right (mulFormalLog_coeff_norm hp t) (pow_nonneg hr0 _)

end Norm

theorem mulInvariantDerivation_binomial {p : ℕ} [Fact p.Prime] (ι : ℤ_[p] →+* Cp) (a : ℤ_[p]) :
    mulInvariantDerivation (padicBinomialSeries₂ ι a) = C (ι a) * padicBinomialSeries₂ ι a := by
  rw [mulInvariantDerivation_apply, one_add_X_mul_pderiv_padicBinomialSeries]

def mulFormalPSeries (p : ℕ) : Fin 1 → MvPowerSeries (Fin 1) Cp := fun _ => (1 + X 0) ^ p - 1

theorem mulFormalPSeries_const (p : ℕ) (i : Fin 1) : constantCoeff (mulFormalPSeries (Cp := Cp) p i) = 0 := by
  simp [mulFormalPSeries]

theorem mulFormalPSeries_hasSubst (p : ℕ) : HasSubst (mulFormalPSeries (Cp := Cp) p) :=
  hasSubst_of_constantCoeff_zero (mulFormalPSeries_const p)

theorem mulFormalPSeries_deriv (p : ℕ) :
    (1 + X 0) * pderiv (R := Cp) 0 (mulFormalPSeries (Cp := Cp) p 0) = C (p : Cp) * (1 + mulFormalPSeries p 0) := by
  rcases p with _ | q
  · simp [mulFormalPSeries]
  · rw [mulFormalPSeries, map_sub, pderiv_pow, Derivation.map_one_eq_zero, map_add,
      Derivation.map_one_eq_zero, pderiv_X_self, map_natCast, Nat.add_sub_cancel]
    push_cast
    ring

theorem one_add_X_mul_pderiv_chain_rule_mvPolynomial (p : ℕ) (φ : MvPolynomial (Fin 1) Cp) :
    (1 + X 0) * pderiv (R := Cp) 0 (subst (mulFormalPSeries (Cp := Cp) p) (φ : MvPowerSeries (Fin 1) Cp)) =
      C (p : Cp) * subst (mulFormalPSeries (Cp := Cp) p) ((1 + X 0) * pderiv (R := Cp) 0 (φ : MvPowerSeries (Fin 1) Cp)) := by
  have ha := mulFormalPSeries_hasSubst (Cp := Cp) p
  induction φ using MvPolynomial.induction_on with
  | C a =>
    have h0 : subst (mulFormalPSeries (Cp := Cp) p) (0 : MvPowerSeries (Fin 1) Cp) = 0 := by
      rw [← coe_substAlgHom ha, map_zero]
    rw [MvPolynomial.coe_C, subst_C, pderiv_C, mul_zero, h0, mul_zero]
  | add f g hf hg =>
    rw [MvPolynomial.coe_add, subst_add ha, map_add, map_add, mul_add, mul_add, subst_add ha,
      mul_add, hf, hg]
  | mul_X f i hf =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have hQ := mulFormalPSeries_deriv (Cp := Cp) p
    have h1 : subst (mulFormalPSeries (Cp := Cp) p) (1 : MvPowerSeries (Fin 1) Cp) = 1 := by
      rw [← coe_substAlgHom ha, map_one]
    rw [subst_mul ha, subst_add ha, h1, subst_X ha] at hf
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, Derivation.leibniz, pderiv_X_self,
      smul_eq_mul, mul_one, mul_add, add_mul, subst_mul ha, subst_add ha, subst_X ha, h1]
    linear_combination (mulFormalPSeries (Cp := Cp) p 0) * hf +
      subst (mulFormalPSeries (Cp := Cp) p) (f : MvPowerSeries (Fin 1) Cp) * hQ

theorem degree_single_fin_one (n : ℕ) : (single (0 : Fin 1) n).degree = n :=
  Finsupp.degree_single 0 n

theorem coeff_subst_mulFormalPSeries_congr (p : ℕ) {f g : MvPowerSeries (Fin 1) Cp} (n : ℕ)
    (h : ∀ m ≤ n, coeff (single 0 m) f = coeff (single 0 m) g) :
    coeff (single 0 n) (subst (mulFormalPSeries (Cp := Cp) p) f) = coeff (single 0 n) (subst (mulFormalPSeries (Cp := Cp) p) g) := by
  classical
  have key : ∀ F : MvPowerSeries (Fin 1) Cp, coeff (single 0 n) (subst (mulFormalPSeries (Cp := Cp) p) F) =
      coeff (single 0 n) (((F.truncTotal (n + 1)).toMvPowerSeries.subst (mulFormalPSeries (Cp := Cp) p))) := by
    intro F
    have := congrArg (MvPolynomial.coeff (single 0 n))
      (truncTotal_subst_eq_truncTotal_truncTotal_subst (k := n + 1) (f := F)
        (mulFormalPSeries_const (Cp := Cp) p))
    rwa [CompatibilityTheory.MvPowerSeries.coeff_truncTotal _ (by rw [degree_single_fin_one]; omega),
      CompatibilityTheory.MvPowerSeries.coeff_truncTotal _ (by rw [degree_single_fin_one]; omega)] at this
  have ht : f.truncTotal (n + 1) = g.truncTotal (n + 1) := by
    ext d
    rw [CompatibilityTheory.MvPowerSeries.coeff_truncTotal_eq_ite, CompatibilityTheory.MvPowerSeries.coeff_truncTotal_eq_ite]
    split_ifs with hd
    · rw [finOne_eq_single d] at hd ⊢
      rw [degree_single_fin_one] at hd
      exact h _ (by omega)
    · rfl
  rw [key f, key g, ht]

theorem one_add_X_mul_pderiv_subst_mulFormalPSeries (p : ℕ) (f : MvPowerSeries (Fin 1) Cp) :
    (1 + X 0) * pderiv (R := Cp) 0 (subst (mulFormalPSeries (Cp := Cp) p) f) =
      C (p : Cp) * subst (mulFormalPSeries (Cp := Cp) p) ((1 + X 0) * pderiv (R := Cp) 0 f) := by
  classical
  refine finOne_ext_coeff_single fun n => ?_
  have e2 := congrArg (coeff (single 0 n)) (one_add_X_mul_pderiv_chain_rule_mvPolynomial p (f.truncTotal (n + 2)))
  set g : MvPowerSeries (Fin 1) Cp := ((f.truncTotal (n + 2)).toMvPowerSeries) with hg
  have hfg : ∀ m ≤ n + 1, coeff (single 0 m) f = coeff (single 0 m) g := by
    intro m hm
    rw [hg, MvPolynomial.coeff_coe, coeff_truncTotal _ (by rw [degree_single_fin_one]; omega)]
  rw [coeff_one_add_X_mul_pderiv₂, coeff_C_mul] at e2 ⊢
  rw [coeff_subst_mulFormalPSeries_congr p (n + 1) (fun m hm => hfg m hm),
    coeff_subst_mulFormalPSeries_congr p n (fun m hm => hfg m (by omega)),
    coeff_subst_mulFormalPSeries_congr p n (f := (1 + X 0) * pderiv (R := Cp) 0 f) (g := (1 + X 0) * pderiv (R := Cp) 0 g)
      (fun m hm => by rw [coeff_one_add_X_mul_pderiv₂, coeff_one_add_X_mul_pderiv₂, hfg m (by omega), hfg (m + 1) (by omega)])]
  exact e2

theorem invariantDerivation_subst_mulFormalPSeries (p : ℕ) (f : MvPowerSeries (Fin 1) Cp) :
    vectorFieldDerivation invariantDerivationCoeff (subst (mulFormalPSeries (Cp := Cp) p) f) =
      C (p : Cp) * subst (mulFormalPSeries (Cp := Cp) p) (vectorFieldDerivation invariantDerivationCoeff f) := by
  rw [invariantDerivation_apply, invariantDerivation_apply]
  exact one_add_X_mul_pderiv_subst_mulFormalPSeries p f

theorem subst_mulFormalPSeries_binomial [CharZero Cp] {p : ℕ} [Fact p.Prime] (ι : ℤ_[p] →+* Cp) (a : ℤ_[p]) :
    subst (mulFormalPSeries (Cp := Cp) p) (padicBinomialSeries₂ ι a) = padicBinomialSeries₂ ι ((p : ℤ_[p]) * a) := by
  have ha := mulFormalPSeries_hasSubst (Cp := Cp) p
  apply eq_of_one_add_X_mul_pderiv_eq_of_constantCoeff_eq (ι ((p : ℤ_[p]) * a))
  · have hsplit : padicBinomialSeries₂ ι a = 1 + (padicBinomialSeries₂ ι a - 1) := by ring
    have h1 : subst (mulFormalPSeries (Cp := Cp) p) (1 : MvPowerSeries (Fin 1) Cp) = 1 := by
      rw [← coe_substAlgHom ha, map_one]
    rw [hsplit, subst_add ha, map_add, h1,
      constantCoeff_subst_eq_zero ha (mulFormalPSeries_const p)
        (by rw [map_sub, constantCoeff_padicBinomialSeries, map_one, sub_self]),
      add_zero, constantCoeff_padicBinomialSeries, map_one]
  · rw [one_add_X_mul_pderiv_subst_mulFormalPSeries, one_add_X_mul_pderiv_padicBinomialSeries, subst_mul ha, subst_C]
    simp only [map_mul, map_natCast]
    ring
  · exact one_add_X_mul_pderiv_padicBinomialSeries ι _

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG
