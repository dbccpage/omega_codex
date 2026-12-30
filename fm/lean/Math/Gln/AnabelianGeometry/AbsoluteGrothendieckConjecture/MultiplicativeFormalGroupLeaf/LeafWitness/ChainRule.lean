import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnSeries.PowerSeries
import Gln.ForMathlib.Compatibility.MemLp
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.MultiplicativeFormalGroup.Basic

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.PadicBinomialSeries₄ AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Comp AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG MvPowerSeries

noncomputable section

section Chain

variable {K : Type} [Field K] (q : Fin 1 → MvPowerSeries (Fin 1) K)

theorem invariantDerivation_chain_rule_polynomial (κ : K) (hq0 : ∀ i, constantCoeff (q i) = 0)
    (hq : (1 + X 0) * pderiv (R := K) 0 (q 0) = C κ * (1 + q 0)) (φ : MvPolynomial (Fin 1) K) :
    (1 + X 0) * pderiv (R := K) 0 (subst q (φ : MvPowerSeries (Fin 1) K)) =
      C κ * subst q ((1 + X 0) * pderiv (R := K) 0 (φ : MvPowerSeries (Fin 1) K)) := by
  have ha : HasSubst q := hasSubst_of_constantCoeff_zero hq0
  induction φ using MvPolynomial.induction_on with
  | C a =>
    have h0 : subst q (0 : MvPowerSeries (Fin 1) K) = 0 := by
      rw [← coe_substAlgHom ha, map_zero]
    rw [MvPolynomial.coe_C, subst_C, pderiv_C, mul_zero, h0, mul_zero]
  | add f g hf hg =>
    rw [MvPolynomial.coe_add, subst_add ha, map_add, map_add, mul_add, mul_add, subst_add ha,
      mul_add, hf, hg]
  | mul_X f i hf =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    have h1 : subst q (1 : MvPowerSeries (Fin 1) K) = 1 := by
      rw [← coe_substAlgHom ha, map_one]
    rw [subst_mul ha, subst_add ha, h1, subst_X ha] at hf
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, Derivation.leibniz, pderiv_X_self,
      smul_eq_mul, mul_one, mul_add, add_mul, subst_mul ha, subst_add ha, subst_X ha, h1]
    linear_combination (q 0) * hf + subst q (f : MvPowerSeries (Fin 1) K) * hq

theorem subst_local (hq0 : ∀ i, constantCoeff (q i) = 0) {f g : MvPowerSeries (Fin 1) K}
    (n : ℕ) (h : ∀ m ≤ n, coeff (Finsupp.single 0 m) f = coeff (Finsupp.single 0 m) g) :
    coeff (Finsupp.single 0 n) (subst q f) = coeff (Finsupp.single 0 n) (subst q g) := by
  classical
  have key : ∀ F : MvPowerSeries (Fin 1) K, coeff (Finsupp.single 0 n) (subst q F) =
      coeff (Finsupp.single 0 n) (((F.truncTotal (n + 1)).toMvPowerSeries.subst q)) := by
    intro F
    have := congrArg (MvPolynomial.coeff (Finsupp.single 0 n))
      (truncTotal_subst_eq_truncTotal_truncTotal_subst (k := n + 1) (f := F) hq0)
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

theorem invariantDerivation_chain_rule (κ : K) (hq0 : ∀ i, constantCoeff (q i) = 0)
    (hq : (1 + X 0) * pderiv (R := K) 0 (q 0) = C κ * (1 + q 0)) (f : MvPowerSeries (Fin 1) K) :
    (1 + X 0) * pderiv (R := K) 0 (subst q f) = C κ * subst q ((1 + X 0) * pderiv (R := K) 0 f) := by
  classical
  refine finOne_ext_coeff_single fun n => ?_
  have e2 := congrArg (coeff (Finsupp.single 0 n)) (invariantDerivation_chain_rule_polynomial q κ hq0 hq (f.truncTotal (n + 2)))
  set g : MvPowerSeries (Fin 1) K := ((f.truncTotal (n + 2)).toMvPowerSeries) with hg
  have hfg : ∀ m ≤ n + 1, coeff (Finsupp.single 0 m) f = coeff (Finsupp.single 0 m) g := by
    intro m hm
    rw [hg, MvPolynomial.coeff_coe, coeff_truncTotal _ (by rw [degree_single_fin_one]; omega)]
  rw [coeff_one_add_X_mul_pderiv₂, coeff_C_mul] at e2 ⊢
  rw [subst_local q hq0 (n + 1) (fun m hm => hfg m hm),
    subst_local q hq0 n (fun m hm => hfg m (by omega)),
    subst_local q hq0 n (f := (1 + X 0) * pderiv (R := K) 0 f) (g := (1 + X 0) * pderiv (R := K) 0 g)
      (fun m hm => by rw [coeff_one_add_X_mul_pderiv₂, coeff_one_add_X_mul_pderiv₂, hfg m (by omega), hfg (m + 1) (by omega)])]
  exact e2

theorem map_one_add_X_mul_pderiv (h : K →+* K) (f : MvPowerSeries (Fin 1) K) :
    map h ((1 + X 0) * pderiv (R := K) 0 f) = (1 + X 0) * pderiv (R := K) 0 (map h f) := by
  rw [map_mul, map_add, map_one, map_X]
  congr 1
  ext n
  rw [coeff_map, coeff_pderiv, coeff_pderiv, coeff_map, map_mul, map_add, map_natCast, map_one]

end Chain

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem formalActionOnSeries_mulInvariantDerivation (P : discreteValuedGaloisData p Cp G) (σ : G) (f : MvPowerSeries (Fin 1) Cp) :
    formalActionOnSeries P σ (mulInvariantDerivation f) =
      C ((rankOneBase P).ι ((((rankOneBase P).chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) *
        mulInvariantDerivation (formalActionOnSeries P σ f) := by
  set c : ℤ_[p] := ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p]) with hc
  have hq0 : ∀ i : Fin 1,
      constantCoeff ((fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBase P).ι c - 1) i) = 0 := fun _ => by
    rw [map_sub, constantCoeff_padicBinomialSeries, map_one, sub_self]
  have hq : (1 + X 0) * pderiv (R := Cp) 0 (padicBinomialSeries₂ (rankOneBase P).ι c - 1) =
      C ((rankOneBase P).ι c) * (1 + (padicBinomialSeries₂ (rankOneBase P).ι c - 1)) := by
    rw [map_sub, pderiv_one, sub_zero, one_add_X_mul_pderiv_padicBinomialSeries, add_sub_cancel]
  have hch := invariantDerivation_chain_rule (fun _ : Fin 1 => padicBinomialSeries₂ (rankOneBase P).ι c - 1) ((rankOneBase P).ι c) hq0 hq
    (map (MulSemiringAction.toRingHom G Cp σ) f)
  have hu : (rankOneBase P).ι ((((rankOneBase P).chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * (rankOneBase P).ι c = 1 := by
    rw [← map_mul, hc]
    show (rankOneBase P).ι ((((P.chi σ)⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) * ((P.chi σ : ℤ_[p]ˣ) : ℤ_[p])) = 1
    rw [Units.inv_mul, map_one]
  rw [mulInvariantDerivation_apply, mulInvariantDerivation_apply, formalActionOnSeries_apply, formalActionOnSeries_apply, map_one_add_X_mul_pderiv, hch,
    ← mul_assoc, ← map_mul, hu, map_one, one_mul]

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
