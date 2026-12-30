import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafFromCurves.CurveStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenTheoryFullRank.CleanQuotient.FormalExponential
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnSeries.IntegralSeries

namespace AbsoluteGrothendieck.TiltCurvesLeaf

open AbsoluteGrothendieck.UltrametricPolydiscs AbsoluteGrothendieck.SenFunctionGaussPoints.U AbsoluteGrothendieck.SenFunctionGaussPoints.U.S1 AbsoluteGrothendieck.SenFunctionGaussPoints.U.Ty AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.GaloisActionOnSeries

noncomputable section

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]

theorem formalExp_sum {σ ι : Type} (s : Finset ι) (φ : ι → MvPowerSeries σ K)
    (h : ∀ i, MvPowerSeries.constantCoeff (φ i) = 0) :
    formalExp (∑ i ∈ s, φ i) = ∏ i ∈ s, formalExp (φ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [cleanQuotient_lemma8]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha,
      cleanQuotient_lemma3 (h a) (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => h i), ih]

theorem subst_formalExp {σ τ : Type} {a : σ → MvPowerSeries τ K}
    (ha : MvPowerSeries.HasSubst a) {φ : MvPowerSeries σ K}
    (hφ : MvPowerSeries.constantCoeff φ = 0) :
    MvPowerSeries.subst a (formalExp φ) = formalExp (MvPowerSeries.subst a φ) := by
  have hφ' : MvPowerSeries.HasSubst (fun _ : Unit => φ) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ => hφ
  rw [cleanQuotient_lemma5, cleanQuotient_lemma5, PowerSeries.subst_def, PowerSeries.subst_def,
    MvPowerSeries.subst_comp_subst_apply hφ' ha]

theorem hasIntegralCoeffs_iff_mem_integralSeriesSubring (f : PowerSeries K) : HasIntegralCoeffs₄ f ↔ f ∈ integralSeriesSubring (K := K) Unit := by
  constructor
  · intro h I
    have e : I = Finsupp.single () (I ()) := Finsupp.ext fun u => by cases u; simp
    rw [e]
    exact h _
  · intro h m
    exact h (Finsupp.single () m)

def cl_L {g : ℕ} (f : Fin g → PowerSeries K) : MvPowerSeries (Fin g) K :=
  ∑ i : Fin g, PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin g) K) (f i)

theorem cl_coeff_L {g : ℕ} (f : Fin g → PowerSeries K) (I : Fin g →₀ ℕ) :
    MvPowerSeries.coeff I (cl_L f) =
      ∑ i : Fin g, if I = Finsupp.single i (I i) then PowerSeries.coeff (I i) (f i) else 0 := by
  rw [cl_L, map_sum]
  exact Finset.sum_congr rfl fun i _ => PowerSeries.coeff_subst_single i (f i) I

theorem cl_coeff_L_single {g : ℕ} (f : Fin g → PowerSeries K) (k : Fin g) {m : ℕ} (hm : m ≠ 0) :
    MvPowerSeries.coeff (Finsupp.single k m) (cl_L f) = PowerSeries.coeff m (f k) := by
  rw [cl_coeff_L, Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    refine if_neg fun h => hm ?_
    have := congrArg (fun J : Fin g →₀ ℕ => J k) h
    simpa [Finsupp.single_apply, hik, Ne.symm hik] using this
  · simp

theorem cl_const_L {g : ℕ} {f : Fin g → PowerSeries K}
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) :
    MvPowerSeries.constantCoeff (cl_L f) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, cl_coeff_L]
  exact Finset.sum_eq_zero fun i _ => by simp [hf i]

theorem formalExp_separateVariables_eq_prod {g : ℕ} {f : Fin g → PowerSeries K}
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) :
    formalExp (cl_L f) = ∏ i : Fin g,
      PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin g) K) (ex1 (f i)) := by
  rw [cl_L, formalExp_sum _ _ fun i =>
    PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X i) _ (hf i)]
  refine Finset.prod_congr rfl fun i _ => ?_
  show _ = MvPowerSeries.subst (fun _ => (MvPowerSeries.X i : MvPowerSeries (Fin g) K))
    (formalExp (f i))
  rw [subst_formalExp (MvPowerSeries.hasSubst_of_constantCoeff_zero fun _ =>
    MvPowerSeries.constantCoeff_X i) (hf i)]
  rfl

theorem cl_int_L {g : ℕ} {f : Fin g → PowerSeries K}
    (hf : ∀ i, PowerSeries.constantCoeff (f i) = 0) (hi : ∀ i, HasIntegralCoeffs₄ (ex1 (f i))) :
    HasIntegralCoeffs₃ (formalExp (cl_L f)) := by
  classical
  rw [formalExp_separateVariables_eq_prod hf]
  have h : (∏ i : Fin g, PowerSeries.subst (MvPowerSeries.X i : MvPowerSeries (Fin g) K)
      (ex1 (f i))) ∈ integralSeriesSubring (K := K) (Fin g) :=
    Subring.prod_mem _ fun i _ I => by
      rw [PowerSeries.coeff_subst_single]
      split_ifs
      · exact hi i _
      · simp
  exact h

variable (p : ℕ) [Fact p.Prime]

theorem coeff_logSeries (c : ℕ → K) (m : ℕ) : PowerSeries.coeff m (lg p c) =
    if m = p ^ Nat.log p m then c (Nat.log p m) / (p : K) ^ Nat.log p m else 0 := by
  rw [lg, PowerSeries.coeff_mk]

theorem constantCoeff_logSeries₂ (c : ℕ → K) : PowerSeries.constantCoeff (lg p c) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logSeries, if_neg]
  simp

theorem coeff_prime_pow_logSeries (c : ℕ → K) (n : ℕ) :
    PowerSeries.coeff (p ^ n) (lg p c) = c n / (p : K) ^ n := by
  rw [coeff_logSeries, Nat.log_pow (Fact.out : p.Prime).one_lt, if_pos rfl]

theorem coeff_one_logSeries (c : ℕ → K) : PowerSeries.coeff 1 (lg p c) = c 0 := by
  simpa using coeff_prime_pow_logSeries p c 0

theorem logSeries_sum_mul {ι : Type} (s : Finset ι) (a : ι → K) (c : ι → ℕ → K) :
    lg p (fun n => ∑ i ∈ s, a i * c i n) = ∑ i ∈ s, a i • lg p (c i) := by
  ext m
  simp only [coeff_logSeries, map_sum, map_smul, smul_eq_mul]
  split_ifs
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => mul_div_assoc _ _ _
  · simp

end

end AbsoluteGrothendieck.TiltCurvesLeaf
