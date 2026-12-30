import Gln.AutomorphicForms.GeneralLinear.RankinSelbergIntegrals.Integrals
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Main

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.ContinuationDualIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.MirabolicExpansion GeneralLinearForms.RankinSelbergIntegrals
open GeneralLinearForms.Proofs₂.ReductionIntegrability

variable {k : Type} [Field k] [NumberField k]

theorem one_add_sum_le {ι : Type} (s : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) : 1 + ∑ i ∈ s, u i ≤ ∏ i ∈ s, (1 + u i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have h1 : 0 ≤ ∑ i ∈ s, u i := Finset.sum_nonneg fun i _ => hu i
    nlinarith [hu a, mul_le_mul_of_nonneg_left ih (by linarith [hu a] : (0 : ℝ) ≤ 1 + u a)]

theorem integralAdele_zero_adele : IsIntegralAdele₂ (0 : Ad k) := fun v => by rw [map_zero]; simp

theorem integralAdele_add_adele (hb : AdeleComponentProperties k) {a b : Ad k} (ha : IsIntegralAdele₂ a) (h : IsIntegralAdele₂ b) : IsIntegralAdele₂ (a + b) := fun v => by
  rw [map_add]
  exact (((hb.nrm v (pv v a)).2.2 (pv v b)).2).trans (max_le (ha v) (h v))

theorem integralAdele_sum (hb : AdeleComponentProperties k) {ι : Type} (s : Finset ι) (f : ι → Ad k) (h : ∀ i ∈ s, IsIntegralAdele₂ (f i)) : IsIntegralAdele₂ (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using integralAdele_zero_adele
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact integralAdele_add_adele hb (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem prod_gauge_row_le_pow_mul_gauge (hb : AdeleComponentProperties k) {ι : Type} [Fintype ι] (N : ℕ) (M : (Ad k)ˣ) (C : ℝ) (hC : 1 ≤ C) (a : Ad k) (o o' : ι → Ad k)
    (ho' : ∀ i, o' i ∈ box C) (h1 : ∑ i, o i * o' i = 1) : ∏ i, gz N M (a * o i) ≤ C ^ N * gz N M a := by
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  by_cases h : ∀ i, IsIntegralAdele₂ (M.val * (a * o i))
  · have ea : ∀ z : Ad k, z * a = ∑ i, z * (a * o i) * o' i := by
      intro z
      calc z * a = z * a * ∑ i, o i * o' i := by rw [h1, mul_one]
        _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    have hM : IsIntegralAdele₂ (M.val * a) := by
      rw [ea]; exact integralAdele_sum hb _ _ fun i _ => integralAdele_mul₄ (h i) (ho' i).2
    have hn : ‖pinf a‖ ≤ C * ∑ i, ‖pinf (a * o i)‖ := by
      have e1 : pinf a = ∑ i, pinf (a * o i) * pinf (o' i) := by
        calc pinf a = pinf (∑ i, 1 * (a * o i) * o' i) := by rw [← ea 1, one_mul]
          _ = _ := by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => by rw [one_mul, map_mul]
      rw [e1, Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [mul_comm C]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (ho' i).1 (norm_nonneg _))
    have hs : 0 ≤ ∑ i, ‖pinf (a * o i)‖ := Finset.sum_nonneg fun i _ => norm_nonneg _
    have hp : 1 + ‖pinf a‖ ≤ C * ∏ i, (1 + ‖pinf (a * o i)‖) := by
      have := one_add_sum_le Finset.univ (fun i => ‖pinf (a * o i)‖) fun i => norm_nonneg _
      nlinarith [mul_le_mul_of_nonneg_left this hC0]
    have hpos : 0 < ∏ i, (1 + ‖pinf (a * o i)‖) := Finset.prod_pos fun i _ => by positivity
    simp only [gz, if_pos (h _), if_pos hM]
    rw [Finset.prod_inv_distrib, Finset.prod_pow, ← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
      mul_comm, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hp N
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by rw [gz, if_neg hi])]
    exact mul_nonneg (by positivity) (zero_le_decayWeight _ _ _)

theorem gauge_one_mul_eq_gauge (N : ℕ) (M : (Ad k)ˣ) (hM : pinf M.val = 1) (a : Ad k) : gz N 1 (a * M.val) = gz N M a := by
  unfold gz
  rw [Units.val_one, one_mul, mul_comm a, map_mul, hM, one_mul]

theorem measurable_gz_adele (hb : AdeleComponentProperties k) (N : ℕ) (M : (Ad k)ˣ) : Measurable (gz N M : Ad k → ℝ) := by
  unfold gz
  refine Measurable.ite ?_ ?_ measurable_const
  · exact (hb.opn.1.preimage (continuous_const.mul continuous_id)).measurableSet
  · exact ((((continuous_norm.comp hb.cont.1).const_add 1).pow N).measurable).inv

instance instCountable_automorphicForms : Countable k := (Module.finBasis ℚ k).equivFun.toEquiv.injective.countable

def eqv {m : ℕ} (γ : GL (Fin m) k) : NonzeroVector k m ≃ NonzeroVector k m where
  toFun ξ := ⟨ξ.1 ᵥ* γ.val, fun h => ξ.2 (by
    have := congrArg (· ᵥ* (γ⁻¹).val) h
    simpa [vecMul_vecMul] using this)⟩
  invFun ξ := ⟨ξ.1 ᵥ* (γ⁻¹).val, fun h => ξ.2 (by
    have := congrArg (· ᵥ* γ.val) h
    simpa [vecMul_vecMul] using this)⟩
  left_inv ξ := Subtype.ext (by simp [vecMul_vecMul])
  right_inv ξ := Subtype.ext (by simp [vecMul_vecMul])

theorem ra_vecMul_eq_ra_vecMul_rat {m : ℕ} (ξ : Fin m → k) (γ : GL (Fin m) k) : ra (ξ ᵥ* γ.val) = ra ξ ᵥ* (rat γ : G k m).val := by
  funext i
  simp [ra, vecMul, dotProduct, rat, map_sum, map_mul]

theorem logNormDet_inverseTranspose (hl : IdeleLogNormProperties k) {m : ℕ} (g : G k m) : lnd (transposeInverse₃ g) = -lnd g := by
  unfold lnd
  rw [← logNorm_inv_eq_neg hl]
  congr 1
  apply Units.ext
  show Matrix.det (g.invᵀ) = Matrix.det ((g⁻¹ : G k m).val)
  rw [det_transpose]; rfl

theorem lastRow_eq_val_last₃ {R : Type} [CommRing R] {p : ℕ} (g : GL (Fin (p + 1)) R) : lastRow₄ g = g.val (Fin.last p) := by
  unfold lastRow₄ lastEntry
  rw [Finset.sum_eq_single (Fin.last p)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro e; exact hb (Fin.ext (by simpa using e))
  · simp

end GeneralLinearForms.Proofs₂.ContinuationDualIntegral
