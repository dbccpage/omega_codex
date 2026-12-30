import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TorsionTranslateInvariance.SplittingComparison.TransitionMatrix

namespace AbsoluteGrothendieck.W72.SplittingComparison
open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.GaussPointSenTheory.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.ProcyclicUniformWeights
  AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.IwasawaAlgebraModules AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.L0 Filter Topology
noncomputable section

section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CharZero CC] {n R : ℕ}

theorem exponentialBasis_derivative_es (y : CC) : PowerSeries.derivative (R := CC) (es y) = PowerSeries.C y * es y := by
  ext k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, es, PowerSeries.coeff_rescale,
    PowerSeries.coeff_rescale, PowerSeries.coeff_exp, PowerSeries.coeff_exp]
  simp only [map_div₀, map_one, map_natCast, Nat.factorial_succ, Nat.cast_mul, pow_succ]
  have h1 : ((k : CC) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  have h2 : (k.factorial : CC) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  push_cast
  field_simp

theorem constantCoeff_es₃ (y : CC) : PowerSeries.constantCoeff (es y) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, es, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp

def isMatrixInExpBasis (y : Fin n → CC) (r : ℝ) (F : Matrix (Fin R) (Fin R) (PowerSeries CC))
    (M : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)) : Prop :=
  (∀ k l, Conv r (M k l)) ∧ ∀ (u v : Fin R) (b : Fin n), F u v * es (y b) = ∑ a, es (y a) * M (a, u) (b, v)

def cmInd (y : Fin n → CC) (r : ℝ) : Prop :=
  ∀ g : Fin n → PowerSeries CC, (∀ i, Conv r (g i)) → ∑ i, es (y i) * g i = 0 → g = 0

variable {y : Fin n → CC} {r : ℝ}

theorem eq_of_sum_es_mul_eq (hI : cmInd y r) (hr : 0 ≤ r) {g g' : Fin n → PowerSeries CC} (hg : ∀ i, Conv r (g i))
    (hg' : ∀ i, Conv r (g' i)) (h : ∑ i, es (y i) * g i = ∑ i, es (y i) * g' i) : g = g' := by
  refine sub_eq_zero.mp (hI (g - g') (fun i => conv_sub hr (hg i) (hg' i)) ?_)
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib, h, sub_self]

theorem isMatrixInExpBasis_unique (hI : cmInd y r) (hr : 0 ≤ r) {F : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    {M M' : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)} (h : isMatrixInExpBasis y r F M) (h' : isMatrixInExpBasis y r F M') :
    M = M' := by
  refine Matrix.ext fun k l => ?_
  obtain ⟨a, u⟩ := k
  obtain ⟨b, v⟩ := l
  have := eq_of_sum_es_mul_eq hI hr (g := fun a => M (a, u) (b, v)) (g' := fun a => M' (a, u) (b, v))
    (fun _ => h.1 _ _) (fun _ => h'.1 _ _) (by rw [← h.2, ← h'.2])
  exact congrFun this a

theorem isMatrixInExpBasis_add (hr : 0 ≤ r) {F F' : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    {M M' : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)} (h : isMatrixInExpBasis y r F M) (h' : isMatrixInExpBasis y r F' M') :
    isMatrixInExpBasis y r (F + F') (M + M') :=
  ⟨fun k l => conv_add hr (h.1 k l) (h'.1 k l), fun u v b => by
    simp only [Matrix.add_apply, add_mul, mul_add, Finset.sum_add_distrib, h.2, h'.2]⟩

theorem isMatrixInExpBasis_X_smul {F : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    {M : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)} (hr : 0 ≤ r) (h : isMatrixInExpBasis y r F M) :
    isMatrixInExpBasis y r ((PowerSeries.X : PowerSeries CC) • F) ((PowerSeries.X : PowerSeries CC) • M) :=
  ⟨fun k l => conv_mul hr conv_X (h.1 k l), fun u v b => by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc, h.2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring⟩

theorem isMatrixInExpBasis_one : isMatrixInExpBasis y r (1 : Matrix (Fin R) (Fin R) (PowerSeries CC)) 1 := by
  refine ⟨fun k l => ?_, fun u v b => ?_⟩
  · rw [Matrix.one_apply]; split_ifs
    · exact conv_one
    · exact conv_zero
  · simp only [Matrix.one_apply, Prod.mk.injEq, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_eq_single b]
    · by_cases huv : u = v <;> simp [huv]
    · intro a _ hab; simp [hab]
    · simp

theorem isMatrixInExpBasis_mul (hr : 0 ≤ r) {F F' : Matrix (Fin R) (Fin R) (PowerSeries CC)}
    {M M' : Matrix (Fin n × Fin R) (Fin n × Fin R) (PowerSeries CC)} (h : isMatrixInExpBasis y r F M) (h' : isMatrixInExpBasis y r F' M') :
    isMatrixInExpBasis y r (F * F') (M * M') := by
  refine ⟨fun k l => ?_, fun u w c => ?_⟩
  · rw [Matrix.mul_apply]; exact conv_sum hr _ _ fun j _ => conv_mul hr (h.1 _ _) (h'.1 _ _)
  · calc (F * F') u w * es (y c) = ∑ v, F u v * (F' v w * es (y c)) := by
          simp only [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      _ = ∑ v, ∑ b, (F u v * es (y b)) * M' (b, v) (c, w) := by
          simp only [h'.2, Finset.mul_sum, mul_assoc]
      _ = ∑ v, ∑ b, ∑ a, es (y a) * (M (a, u) (b, v) * M' (b, v) (c, w)) := by
          simp only [h.2, Finset.sum_mul, mul_assoc]
      _ = ∑ a, es (y a) * (M * M') (a, u) (c, w) := by
          simp only [Matrix.mul_apply, Fintype.sum_prod_type, Finset.mul_sum]
          exact (Finset.sum_congr rfl fun v _ => Finset.sum_comm).trans
            (Finset.sum_comm.trans (Finset.sum_congr rfl fun a _ => Finset.sum_comm))

end
end
end AbsoluteGrothendieck.W72.SplittingComparison
