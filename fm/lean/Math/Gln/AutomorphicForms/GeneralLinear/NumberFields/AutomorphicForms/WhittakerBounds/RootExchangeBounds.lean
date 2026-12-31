import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.WhittakerBounds.ColumnTranslation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ContDiff ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Growth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Proofs₂ GeneralLinearForms.Main.Top
open GeneralLinearForms.ConverseTheoremPreliminaries (nm)
namespace RootExchange₄
variable {k : Type} [Field k] [NumberField k] [AdeleTopologyProperties k] {m n : ℕ}

def Bd (h : n ≤ m) (T : AdelicBoundedContinuous k (m + 1) → G k (m + 1) → ℂ) (N N' : (Ad k)ˣ) (e : ℝ) (i r : ℕ) (C : ℝ) : Prop := ∀ t A φ, IsSmoothCuspidalOfLevel N t φ → IsSobolevNormLe r (pinf t.val) A φ →
  ∀ g, ‖T φ (up (h.trans m.le_succ) g)‖ₑ ≤ .ofReal (C * A * Real.exp (e * lnd g)) * th i N' (g * (blockScalarDiagonal n t)⁻¹)
structure Row (n q : ℕ) (B : AdelicBoundedContinuous k (m + 1) →L[ℂ] AdelicBoundedContinuous k (m + 1)) : Prop where
  nrm : ∀ φ, ‖B φ‖ ≤ ‖φ‖
  rt : ∀ y φ g, B (RightTranslationOperator₂ y φ) g = B φ (g * y)
  per : ∀ φ : AdelicBoundedContinuous k (m + 1), IsInvariantRationalUnipotentFromRow (m + 1) φ → ∀ (ξ : Fin n → k) g, B φ (el (rw q (ra ξ)) * g) = B φ g
variable {B : AdelicBoundedContinuous k (m + 1) →L[ℂ] AdelicBoundedContinuous k (m + 1)} {q : ℕ}

omit [AdeleTopologyProperties k] in
theorem psi_neg (x : Ad k) : psi (-x) = conj (psi x) := by
  have P := adelic_analysis_additive_character k
  have : psi x * psi (-x) = 1 := by rw [← P.1, add_neg_cancel, ← map_zero (algebraMap k (Ad k)), P.2.2.2.1]
  rw [eq_inv_of_mul_eq_one_right this, inv_eq_conj (P.2.1 x)]
omit [AdeleTopologyProperties k] in
theorem psi_cont {ι : Type} [Fintype ι] (ξ : ι → Ad k) : Continuous fun x => conj (psi (ξ ⬝ᵥ x)) :=
  continuous_conj.comp ((adelic_analysis_additive_character k).2.2.1.comp (continuous_const.dotProduct continuous_id))
theorem fourierCoeff_translate {ι : Type} [Fintype ι] {F : (ι → Ad k) → ℂ} (hF : Continuous F) (hP : Per F) (ξ : ι → k) (y) :
    avg (fun x => F (x + y) * conj (psi (ra ξ ⬝ᵥ x))) = psi (ra ξ ⬝ᵥ y) * cf F ξ := by
  have P := adelic_analysis_additive_character k
  rw [cf, ← (adelicAnalysis_average_holds k ι).shift (fun x => F x * conj (psi (ra ξ ⬝ᵥ x))) y (hF.mul (psi_cont _)) fun ζ x => by
    simp only [hP ζ, dotProduct_add, P.1, show ra ξ ⬝ᵥ ra ζ = algebraMap k (Ad k) (ξ ⬝ᵥ ζ) by simp [ra, dotProduct], P.2.2.2.1, one_mul], ← avg_mul]
  congr 1; funext x
  have := mul_conj' (psi (ra ξ ⬝ᵥ y))
  rw [P.2.1] at this
  rw [dotProduct_add, P.1, map_mul]
  linear_combination (norm := (push_cast; ring)) -(F (x + y) * conj (psi (ra ξ ⬝ᵥ x))) * this
theorem Row.cp (R : Row n q B) (hq : n ≤ q) {φ : AdelicBoundedContinuous k (m + 1)} (h : IsInvariantRationalUnipotentFromRow (m + 1) φ) (g) :
    Continuous (fun x : Fin n → Ad k => B φ (el (rw q x) * g)) ∧ Per fun x : Fin n → Ad k => B φ (el (rw q x) * g) :=
  ⟨(B φ).continuous.comp ((rw_cont hq).mul continuous_const), fun ξ x => by simp only [rw_add hq, mul_assoc, R.per φ h]⟩
theorem Row.four (R : Row n q B) (hq : n ≤ q) {φ : AdelicBoundedContinuous k (m + 1)} (h : IsInvariantRationalUnipotentFromRow (m + 1) φ) (g) :
    ‖B φ g‖ₑ ≤ ∑' ξ, ‖cf (fun x : Fin n → Ad k => B φ (el (rw q x) * g)) ξ‖ₑ := by
  simpa [rw, onePlus_zero] using RootExchange₄.four (R.cp hq h g).1 (R.cp hq h g).2
omit [AdeleTopologyProperties k] in
theorem up_rw' (hq : n ≤ q) (h : n ≤ m + 1) (g : G k n) (x) : up h g * el (rw q x) = el (rw q (x ᵥ* g.inv)) * up h g := by
  rw [← up_rw hq, vecMul_vecMul, g.inv_val, vecMul_one]

theorem top (H : St_lie k) {D N : (Ad k)ˣ} (hD : IsDif D) (hN : IsModulus₂ Set.univ N) (hn : 0 < n) (h : n ≤ m) (R : Row n m B)
    (h0 : ∀ φ : AdelicBoundedContinuous k (m + 1), IsCuspidalFunction₂ φ → ∀ g, avg (fun x : Fin n → Ad k => B φ (el (rw m x) * g)) = 0) (i) :
    Bd h (fun φ => B φ) N (N * D⁻¹) 0 i (0 + i * n) (2 ^ (i * n)) := fun t A φ c b g => by
  refine (R.four h c.1.1 _).trans ?_
  rw [← tsum_subtype_eq_of_support_subset (s := {ξ | ξ ≠ 0}) (fun ξ hξ e => hξ (by
    have : psi (0 : Ad k) = 1 := by rw [← map_zero (algebraMap k (Ad k)), (adelic_analysis_additive_character k).2.2.2.1]
    simp [e, cf, show ra (0 : Fin n → k) = 0 from funext fun _ => map_zero _, this, h0 φ c.1])), th, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun ξ => ?_
  obtain ⟨L, l1, l2⟩ := op (fun x : Fin n → Ad k => (el (rw m x) : G k (m + 1))) _ (rw_cont h) (psi_cont (ra ξ.1)) fun x => by simp [(adelic_analysis_additive_character k).2.1]
  obtain ⟨ψ, -, p2, p3⟩ := gain (L := (BoundedContinuousFunction.evalCLM ℂ (up (h.trans m.le_succ) g)).comp (L.comp B)) (w := (g * (blockScalarDiagonal n t)⁻¹).inv *ᵥ ra ξ.1)
    H hD hN hn h (fun ψ a x => by
      show L (B _) _ = _ * L (B _) _
      simp only [l2, R.rt, mul_assoc, up_rw' h, if_true]
      simp only [← mul_assoc, ← rw_add h]
      refine (fourierCoeff_translate (R.cp h a _).1 (R.cp h a _).2 ξ.1 _).trans (congrArg (psi · * _) ?_)
      rw [dotProduct_comm, dotProduct_mulVec, Units.inv_eq_val_inv, Units.inv_eq_val_inv, _root_.mul_inv_rev, inv_inv, Units.val_mul, ← vecMul_vecMul]
      congr 2; ext a; simp [blockScalarDiagonal, vecMul_diagonal, mul_comm]) c b
  have A0 := DerivativeWords.nonneg_of_sobolevBound b
  rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal (((congrArg _ (l2 _ _)).ge.trans p3).trans ?_)
  rw [zero_mul, Real.exp_zero, mul_one, mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (((L (B ψ)).norm_coe_le_norm _).trans ((l1 _).trans ((R.nrm _).trans (DerivativeWords.norm_le_of_sobolevBound p2)))) (by positivity))
    (Finset.prod_nonneg fun _ _ => IntegrabilityTorusMajorant.decayWeight_nonneg₃ _ _ _)

structure HeisenbergExchange (n q : ℕ) (B : AdelicBoundedContinuous k (m + 1) →L[ℂ] AdelicBoundedContinuous k (m + 1)) : Prop extends Row n q B where
  per' : ∀ φ : AdelicBoundedContinuous k (m + 1), IsInvariantRationalUnipotentFromRow (m + 1) φ → ∀ (ξ : Fin n → k) g, B φ (el (cl (q + 1) (ra ξ)) * g) = B φ g
  hei : ∀ φ : AdelicBoundedContinuous k (m + 1), IsInvariantRationalUnipotentFromRow (m + 1) φ → ∀ (x z : Fin n → Ad k) g, B φ (el (rw q x) * (el (cl (q + 1) z) * g)) = psi (x ⬝ᵥ z) * B φ (el (cl (q + 1) z) * (el (rw q x) * g))

theorem HeisenbergExchange.swap (R : HeisenbergExchange n q B) (hq : n ≤ q) (h : n ≤ m + 1) {φ : AdelicBoundedContinuous k (m + 1)} (hφ : IsInvariantRationalUnipotentFromRow (m + 1) φ) (L : AdelicBoundedContinuous k (m + 1))
    (hL : ∀ g, L g = avg fun x : Fin n → Ad k => B φ (el (rw q x) * g)) (g) : ‖avg fun z : Fin n → Ad k => B φ (el (cl (q + 1) z) * up h g)‖ₑ ≤
      .ofReal (Real.exp (lnd g)) * ∫⁻ z : Fin n → Ad k, ‖L (up h g * el (cl (q + 1) z))‖ₑ ∂muP k _ := by
  have hq' := hq.trans q.le_succ
  have mf : Measurable fun z : Fin n → Ad k => ‖L (el (cl (q + 1) z) * up h g)‖ₑ := (L.continuous.comp ((cl_cont hq').mul continuous_const)).measurable.enorm
  simp only [up_cl hq']
  rw [← subst mf, ← unfold mf]
  refine (enorm_integral_le_lintegral_enorm _).trans (lintegral_mono fun z => (R.four hq hφ _).trans_eq (tsum_congr fun ξ => ?_))
  rw [hL, cf, cl_add hq', mul_assoc, show -ra ξ = ra (-ξ) from funext fun _ => (map_neg _ _).symm]
  congr 2; funext x
  rw [R.hei φ hφ x (ra (-ξ)), R.per' φ hφ, mul_comm, ← psi_neg, dotProduct_comm, ← dotProduct_neg, show -ra ξ = ra (-ξ) from funext fun _ => (map_neg _ _).symm]

theorem down (H : St_lie k) (H' : SobolevNormRules k) {D N : (Ad k)ˣ} (hD : IsDif D) (hN : IsModulus₂ Set.univ N) (hn : 0 < n) (h : n ≤ m) (hq : n ≤ q) (hm : q < m) (r : ℕ) :
    ∃ (r' : ℕ) (K : ℝ), ∀ B : AdelicBoundedContinuous k (m + 1) →L[ℂ] AdelicBoundedContinuous k (m + 1), HeisenbergExchange n q B → ∀ N' e i C,
      Bd h (fun φ g => avg fun x : Fin n → Ad k => B φ (el (rw q x) * g)) (N * (N * D⁻¹) * (N * D⁻¹)) N' e i r C →
      Bd h (fun φ g => avg fun z : Fin n → Ad k => B φ (el (cl (q + 1) z) * g)) N N' (e + 1) i r' (K * C) := by
  obtain ⟨j, hj⟩ := exists_lintegral_prod_lt_top (k := k) (ι := Fin n)
  have M1 := modulus_mul_different_inv hD hN
  have hq' := hq.trans q.le_succ
  refine ⟨r + (j + 2 * r) * n, (∫⁻ z, .ofReal (∏ a, gz j (N * D⁻¹) (z a)) ∂muP k (Fin n)).toReal * (2 ^ ((j + 2 * r) * n) * 4 ^ (2 * r)),
    fun B R N' e i C ih t A φ c b g => ?_⟩
  obtain ⟨L, -, l2⟩ := op (fun x : Fin n → Ad k => (el (rw q x) : G k (m + 1))) (fun _ => 1) (rw_cont hq) continuous_const (by simp)
  simp only [mul_one] at l2
  refine (R.swap hq _ c.1.1 _ (l2 _) g).trans ?_
  have key : ∀ z : Fin n → Ad k, ‖L (B φ) (up (h.trans m.le_succ) g * el (cl (q + 1) z))‖ₑ ≤ .ofReal (∏ a, gz j (N * D⁻¹) (z a)) *
      (.ofReal (2 ^ ((j + 2 * r) * n) * 4 ^ (2 * r) * (C * A * Real.exp (e * lnd g))) * th i N' (g * (blockScalarDiagonal n t)⁻¹)) := fun z => by
    obtain ⟨ψ, p1, p2, p3⟩ := gain (L := (BoundedContinuousFunction.evalCLM ℂ (up (h.trans m.le_succ) g * el (cl (q + 1) z))).comp (L.comp B)) (w := -z)
      H hD hN hn hq (fun ψ a x => by
        show L (B _) _ = _ * L (B _) _
        rw [l2, l2, up_cl hq', ← (adelicAnalysis_average_holds k _).shift _ (x ᵥ* g.inv) (R.cp hq a _).1 (R.cp hq a _).2, ← avg_mul]
        congr 1; funext y
        rw [R.rt, if_neg hm.ne, one_smul, mul_assoc, mul_assoc, up_rw' hq, R.hei ψ a, R.hei ψ a, rw_add hq, mul_assoc (el _), ← mul_assoc (psi _), ← (adelic_analysis_additive_character k).1,
          add_dotProduct, dotProduct_mulVec (_ ᵥ* _), vecMul_vecMul, g.inv_val, vecMul_one, dotProduct_neg, neg_add_cancel_comm_assoc]) c b
    change ‖L (B φ) _‖ ≤ _ * ‖L (B ψ) _‖ at p3
    have gn : ∀ a, gz (j + 2 * r) (N * D⁻¹) ((-z) a) = gz (j + 2 * r) (N * D⁻¹) (z a) := fun a => by simp only [gz, IsIntegralAdele₂, Pi.neg_apply, mul_neg, map_neg, norm_neg]; congr
    simp only [gn] at p3
    by_cases hz : ∀ a, IsIntegralAdele₂ ((N * D⁻¹).val * z a)
    · obtain ⟨q1, q2⟩ := move H H' hN.2.1 M1.2.1 p1 hq' h hz p2
      have q3 := ih t _ _ q1 q2 g
      simp only [R.rt, mul_assoc (el _), ← l2] at q3
      have g0 := fun j => Finset.prod_nonneg (s := Finset.univ) fun a _ => IntegrabilityTorusMajorant.decayWeight_nonneg₃ j (N * D⁻¹) (z a)
      rw [← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal p3).trans ?_
      rw [ENNReal.ofReal_mul (mul_nonneg (by positivity) (g0 _)), ofReal_norm]
      refine (mul_le_mul' le_rfl q3).trans_eq ?_
      rw [← mul_assoc, ← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (g0 _), ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (g0 _))]
      have : ∏ a, gz j (N * D⁻¹) (z a) = (∏ a, gz (j + 2 * r) (N * D⁻¹) (z a)) * (∏ a, (1 + ‖pinf (z a)‖)) ^ (2 * r) := by
        rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [gz, gz, if_pos (hz a), if_pos (hz a), pow_add]; field_simp
      rw [this, mul_pow]
      congr 2; ring
    · obtain ⟨a, ha⟩ := not_forall.1 hz
      rw [Finset.prod_eq_zero (Finset.mem_univ a) (if_neg ha), mul_zero, zero_mul, norm_le_zero_iff] at p3
      simp [p3]
  refine (mul_le_mul' le_rfl (lintegral_mono key)).trans_eq ?_
  have ms : Measurable fun z : Fin n → Ad k => ENNReal.ofReal (∏ a, gz j (N * D⁻¹) (z a)) :=
    ENNReal.measurable_ofReal.comp (Finset.measurable_prod _ fun a _ => (IntegrabilityTorusMajorant.measurable_decayWeight (adelic_analysis_basis_statement k) _ _).comp (measurable_pi_apply a))
  rw [lintegral_mul_const _ ms,
    ← ENNReal.ofReal_toReal (hj _ M1.1).ne, ENNReal.toReal_ofReal ENNReal.toReal_nonneg, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← ENNReal.ofReal_mul (by positivity), add_mul e, one_mul, Real.exp_add]
  congr 2; ring

end RootExchange₄
end GeneralLinearForms.Growth
