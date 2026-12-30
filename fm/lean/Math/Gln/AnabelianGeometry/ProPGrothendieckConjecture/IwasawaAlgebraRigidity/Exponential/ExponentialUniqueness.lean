import Gln.AnabelianGeometry.ProPGrothendieckConjecture.IwasawaAlgebraRigidity.Derivations.DerivationSubstitution
import Gln.ForMathlib.Compatibility.MemLp

noncomputable section
namespace ProPGrothendieck.FreeQuotientUniqueCurveFinGen
open Matrix MvPowerSeries
section
variable {σ τ R S : Type} [CommRing R] [CommRing S] [Algebra R S] {a : σ → MvPowerSeries τ S}
open scoped MvPowerSeries.WithPiTopology in
theorem continuous_pderiv_mvPowerSeries [TopologicalSpace R] [IsTopologicalRing R] (i : σ) : Continuous (pderiv (R := R) i) :=
  continuous_pi fun d => ((WithPiTopology.continuous_coeff R (d + Finsupp.single i 1)).mul continuous_const).congr fun f => (coeff_pderiv f d).symm
open scoped MvPowerSeries.WithPiTopology in
theorem k1_chain [Fintype σ] (ha : HasSubst a) (j : τ) (f : MvPowerSeries σ R) : pderiv (R := S) j (subst a f) = ∑ i, subst a (pderiv (R := R) i f) * pderiv (R := S) j (a i) := by
  classical
  let : UniformSpace R := ⊥
  let : UniformSpace S := ⊥
  have c := continuous_subst (R := R) ha
  refine WithPiTopology.denseRange_toMvPowerSeries.induction_on f (isClosed_eq ((continuous_pderiv_mvPowerSeries j).comp c) (continuous_finsetSum _ fun i _ => (c.comp (continuous_pderiv_mvPowerSeries i)).mul continuous_const)) fun q => ?_
  simp only [← substAlgHom_apply ha]
  induction q using MvPolynomial.induction_on with
  | C r =>
    rw [MvPolynomial.coe_C]
    simp only [pderiv_C, map_zero, zero_mul, Finset.sum_const_zero]
    exact (congrArg _ ((substAlgHom ha).commutes r)).trans (by rw [MvPowerSeries.algebraMap_apply, pderiv_C])
  | add f g u v => simp only [MvPolynomial.coe_add, map_add, add_mul, Finset.sum_add_distrib, u, v]
  | mul_X f k u =>
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, map_mul, Derivation.leibniz, smul_eq_mul, map_add, add_mul, Finset.sum_add_distrib, u, substAlgHom_X, Finset.mul_sum, mul_assoc]
    congr 1
    rw [Finset.sum_eq_single k (fun i _ h => by rw [pderiv_X_of_ne h.symm, map_zero, zero_mul, mul_zero]) (by simp), pderiv_X_self, map_one, one_mul]
theorem k1_cc [Finite σ] (h : ∀ i, constantCoeff (a i) = 0) (f : MvPowerSeries σ R) : constantCoeff (subst a f) = algebraMap R S (constantCoeff f) := by
  have ha := hasSubst_of_constantCoeff_zero h
  have := constantCoeff_subst_eq_zero ha h (f := f - C (constantCoeff f)) (by simp)
  rw [subst_sub ha, map_sub, sub_eq_zero] at this
  rw [this, ← substAlgHom_apply ha]
  exact (congrArg _ ((substAlgHom ha).commutes _)).trans (by rw [MvPowerSeries.algebraMap_apply, constantCoeff_C])
theorem k1_chain1 {u : MvPowerSeries τ S} (h : constantCoeff u = 0) (j : τ) (f : PowerSeries R) : pderiv (R := S) j (f.subst u) = (PowerSeries.derivative (R := R) f).subst u * pderiv (R := S) j u :=
  (k1_chain (hasSubst_of_constantCoeff_zero fun _ => h) j f).trans (Fintype.sum_unique _)
theorem constantCoeff_subst_of_constantCoeff_eq_zero₃ {u : MvPowerSeries τ S} (h : constantCoeff u = 0) (f : PowerSeries R) : constantCoeff (f.subst u) = algebraMap R S (PowerSeries.constantCoeff f) :=
  k1_cc (fun _ => h) f
theorem k1_comm (i j : σ) (f : MvPowerSeries σ R) : pderiv (R := R) i (pderiv (R := R) j f) = pderiv (R := R) j (pderiv (R := R) i f) := by
  classical
  by_cases h : i = j
  · rw [h]
  ext d
  simp only [coeff_pderiv, Finsupp.add_apply, Finsupp.single_eq_of_ne h, Finsupp.single_eq_of_ne' h, add_zero, add_right_comm d, mul_right_comm]
theorem k1_bin [BinomialRing R] (c : R) : PowerSeries.derivative (R := R) (PowerSeries.binomialSeries R c) * (1 + PowerSeries.X) = c • PowerSeries.binomialSeries R c := by
  have e : PowerSeries.derivative (R := R) (PowerSeries.binomialSeries R c) = c • PowerSeries.binomialSeries R (c - 1) := by
    ext k
    have := Ring.choose_smul_choose c (Nat.le_add_left 1 k)
    simp only [Nat.choose_one_right, Ring.choose_one_right, Nat.cast_one, Nat.add_sub_cancel, nsmul_eq_mul] at this
    simp [PowerSeries.coeff_derivative, PowerSeries.binomialSeries_coeff, ← this, mul_comm]
  have := PowerSeries.binomialSeries_nat (R := R) (A := R) 1
  rw [Nat.cast_one, pow_one] at this
  rw [e, ← this, smul_mul_assoc, ← PowerSeries.binomialSeries_add, sub_add_cancel]
theorem k1_ext (K : Type) [Field K] [Algebra S K] [IsFractionRing S K] [Algebra R K] [IsScalarTower R S K] (d : Derivation R S S) :
    ∃ D : Derivation R K K, ∀ f, D (algebraMap S K f) = algebraMap S K (d f) := by
  have : Algebra.FormallyEtale S K := .of_isLocalization (nonZeroDivisors S)
  have b := KaehlerDifferential.isBaseChange_of_formallyEtale R S K
  refine ⟨(b.lift ((Algebra.linearMap S K).compDer d).liftKaehlerDifferential).compDer (KaehlerDifferential.D R K), fun f => ?_⟩
  change b.lift _ (KaehlerDifferential.D R K _) = _
  rw [← KaehlerDifferential.map_D R R S K, b.lift_eq, Derivation.liftKaehlerDifferential_comp_D]
  rfl
end
variable {p : ℕ} [Fact p.Prime] {n : ℕ}
theorem constantCoeff_linearForm₂ (v : Fin n → ℚ_[p]) : constantCoeff (lf v) = 0 := by
  simp [lf, Algebra.smul_def]
theorem pderiv_linearForm₃ (v : Fin n → ℚ_[p]) (j) : CompatibilityTheory.MvPowerSeries.pderiv _ j (lf v) = algebraMap _ _ (v j) := by
  rw [lf, map_sum, Finset.sum_eq_single j (fun i _ h => by rw [Derivation.map_smul_of_tower, pderiv_X_of_ne h, smul_zero]) (by simp), Derivation.map_smul_of_tower, pderiv_X_self, Algebra.algebraMap_eq_smul_one]
theorem constantCoeff_exponential_eq_rescale_exp (v : Fin n → ℚ_[p]) (k) : constantCoeff (th v k) = PowerSeries.rescale k (PowerSeries.exp ℚ_[p]) := by
  simp [th, constantCoeff_subst_of_constantCoeff_eq_zero₃ (constantCoeff_linearForm₂ v)]
theorem constantCoeff_exponential_sub_one (v : Fin n → ℚ_[p]) : constantCoeff (th v 0 - 1) = 0 := by
  simp [constantCoeff_exponential_eq_rescale_exp]
theorem th_eq_rescale_exp_mul_th_zero (v : Fin n → ℚ_[p]) (k) : th v k = C (PowerSeries.rescale k (PowerSeries.exp ℚ_[p])) * th v 0 := by
  simp [th]
theorem pderiv_exponential (v : Fin n → ℚ_[p]) (k j) : CompatibilityTheory.MvPowerSeries.pderiv _ j (th v k) = v j • th v k := by
  rw [th, Derivation.leibniz, pderiv_C, smul_zero, add_zero, k1_chain1 (constantCoeff_linearForm₂ v), PowerSeries.derivative_exp, pderiv_linearForm₃, Algebra.smul_def (v j), smul_eq_mul]
  ring
theorem eq_th_of_pderiv_eq_smul {v : Fin n → ℚ_[p]} {k} {f : MvPowerSeriesOverPadicSeries p n} (h : ∀ j, CompatibilityTheory.MvPowerSeries.pderiv _ j f = v j • f) (c : constantCoeff f = PowerSeries.rescale k (PowerSeries.exp ℚ_[p])) : f = th v k := by
  have : CharZero (PowerSeries ℚ_[p]) := algebraRat.charZero _
  have e : ∀ g : MvPowerSeriesOverPadicSeries p n, (∀ j, CompatibilityTheory.MvPowerSeries.pderiv _ j g = v j • g) → g * th (-v) 0 = C (constantCoeff g) := fun g u => MvPowerSeries.pderiv.ext (fun j => by
    rw [Derivation.leibniz, pderiv_exponential, u, pderiv_C]
    simp only [Algebra.smul_def, Pi.neg_apply, map_neg, Algebra.algebraMap_self, RingHom.id_apply]
    ring) (by simp [constantCoeff_exponential_eq_rescale_exp])
  have o : th (-v) 0 ≠ 0 := fun o => by simpa [o] using constantCoeff_exponential_sub_one (-v)
  exact mul_right_cancel₀ o (by rw [e f h, e _ (pderiv_exponential v k), c, constantCoeff_exponential_eq_rescale_exp])
theorem k1_add (v v' : Fin n → ℚ_[p]) (k k') : th (v + v') (k + k') = th v k * th v' k' :=
  (eq_th_of_pderiv_eq_smul (fun j => by
    rw [Derivation.leibniz, pderiv_exponential, pderiv_exponential]
    simp only [Algebra.smul_def, Pi.add_apply, map_add, Algebra.algebraMap_self, RingHom.id_apply]
    ring) (by rw [map_mul, constantCoeff_exponential_eq_rescale_exp, constantCoeff_exponential_eq_rescale_exp, PowerSeries.exp_mul_exp_eq_exp_add])).symm
theorem k1_zero : th (0 : Fin n → ℚ_[p]) 0 = 1 := (eq_th_of_pderiv_eq_smul (fun j => by simp) (by simp)).symm
theorem directional_derivative_exponential (v v' : Fin n → ℚ_[p]) (k) : dS v' (th v k) = (v' ⬝ᵥ v) • th v k := by
  simp only [dS, pderiv_exponential, smul_smul, dotProduct, Finset.sum_smul]
theorem hasSubst_linearForm_transpose_rows (γ : Matrix (Fin n) (Fin n) ℚ_[p]) : HasSubst fun i => lf (γᵀ i) := hasSubst_of_constantCoeff_zero fun _ => constantCoeff_linearForm₂ _
theorem linear_substitution_exponential (γ) (v : Fin n → ℚ_[p]) (k) : ls γ (th v k) = th (γ *ᵥ v) k :=
  eq_th_of_pderiv_eq_smul (fun j => by
    simp only [ls, k1_chain (hasSubst_linearForm_transpose_rows γ), pderiv_exponential, pderiv_linearForm₃, subst_smul (hasSubst_linearForm_transpose_rows γ), mulVec, dotProduct, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Algebra.smul_def, map_mul, transpose_apply]
    ring) ((k1_cc (fun _ => constantCoeff_linearForm₂ _) _).trans (constantCoeff_exponential_eq_rescale_exp v k))
theorem k1_pow (c : ℤ_[p]) (v : Fin n → ℚ_[p]) : (PowerSeries.binomialSeries ℤ_[p] c).subst (th v 0 - 1) = th (c • v) 0 := by
  have h := PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_exponential_sub_one v)
  refine eq_th_of_pderiv_eq_smul (fun j => ?_) (by simp [constantCoeff_subst_of_constantCoeff_eq_zero₃ (constantCoeff_exponential_sub_one v)])
  have := congrArg (PowerSeries.subst (th v 0 - 1)) (k1_bin c)
  rw [PowerSeries.subst_mul h, PowerSeries.subst_add h, PowerSeries.subst_X h, PowerSeries.subst_smul h, ← PowerSeries.coe_substAlgHom h, map_one, add_sub_cancel, PowerSeries.coe_substAlgHom h] at this
  rw [k1_chain1 (constantCoeff_exponential_sub_one v), map_sub, pderiv_one, sub_zero, pderiv_exponential, mul_smul_comm, this, Pi.smul_apply, smul_assoc, smul_comm]
end ProPGrothendieck.FreeQuotientUniqueCurveFinGen
