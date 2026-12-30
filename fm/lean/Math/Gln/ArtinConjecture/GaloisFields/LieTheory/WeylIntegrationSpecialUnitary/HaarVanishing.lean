import Gln.ArtinConjecture.GaloisFields.Statements.MeanValueTheory.AbstractAxioms
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.TracePowers
import Gln.ArtinConjecture.GaloisFields.LieTheory.WeylIntegrationSpecialUnitary.LagrangeInterpolation
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.SpecialUnitaryWeylMoments

abbrev GG (n : ℕ) := ↥(ArtinGalois.AW.grp n True)
variable {n : ℕ}
def gm (g : GG n) : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ := g.val.val
instance : BorelSpace (GG n) := ⟨rfl⟩

theorem gm_mul (g h : GG n) : gm (g * h) = gm g * gm h := rfl
theorem gm_unit (g : GG n) : gm g ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := g.val.prop
theorem gm_det (g : GG n) : (gm g).det = 1 := by
  have := g.prop; simp [ArtinGalois.AW.grp] at this; exact this

theorem mem_G (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (h1 : M * star M = 1) (h2 : M.det = 1) :
    ∃ g : GG n, gm g = M :=
  ⟨⟨⟨M, Matrix.mem_unitaryGroup_iff.2 h1⟩, by simp [ArtinGalois.AW.grp, h2]⟩, rfl⟩

theorem cont_gm : Continuous (gm : GG n → _) := continuous_subtype_val.comp continuous_subtype_val

theorem continuous_tracePower (k : ℤ) : Continuous fun M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ => tracePower M k := by
  unfold tracePower hm; split_ifs
  · exact (continuous_pow _).matrix_trace
  · exact ((continuous_pow _).comp continuous_star).matrix_trace

theorem cont_ev (Q : TracePolynomial) : Continuous fun g : GG n => evM (gm g) Q := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp [evM]; exact continuous_const
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p k hp => simp only [map_mul]; simp only [evM, MvPolynomial.aeval_X] at hp ⊢
                    exact hp.mul ((continuous_tracePower k).comp cont_gm)

theorem intPower_mem_unitaryGroup (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ)
    (k : ℤ) : hm M k ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ := by
  unfold hm; split_ifs
  · exact pow_mem hM _
  · exact pow_mem (Unitary.star_mem hM) _

theorem norm_tracePower_le_of_mem_unitaryGroup (M : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (hM : M ∈ Matrix.unitaryGroup (Fin (2 * n + 1)) ℂ)
    (k : ℤ) : ‖tracePower M k‖ ≤ 2 * n + 1 := by
  unfold tracePower Matrix.trace
  refine (norm_sum_le _ _).trans ?_
  have : ∀ i ∈ Finset.univ, ‖(hm M k).diag i‖ ≤ 1 := fun i _ => entry_norm_bound_of_unitary (intPower_mem_unitaryGroup M hM k) i i
  refine (Finset.sum_le_sum this).trans ?_
  simp

theorem exists_norm_eval_tracePolynomial_le (Q : TracePolynomial) : ∃ C : ℝ, ∀ g : GG n, ‖evM (gm g) Q‖ ≤ C := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨‖c‖, fun g => by simp [evM]⟩
  | add p q hp hq =>
    obtain ⟨C1, h1⟩ := hp; obtain ⟨C2, h2⟩ := hq
    exact ⟨C1 + C2, fun g => by simp only [map_add]; exact (norm_add_le _ _).trans (add_le_add (h1 g) (h2 g))⟩
  | mul_X p k hp =>
    obtain ⟨C1, h1⟩ := hp
    refine ⟨C1 * (2 * n + 1), fun g => ?_⟩
    simp only [map_mul, norm_mul]
    have hb : ‖evM (gm g) (MvPolynomial.X k)‖ ≤ 2 * n + 1 := by
      simp only [evM, MvPolynomial.aeval_X]; exact norm_tracePower_le_of_mem_unitaryGroup _ (gm_unit g) k
    exact mul_le_mul (h1 g) hb (norm_nonneg _) ((norm_nonneg _).trans (h1 g))

theorem integ_ev (μ : Measure (GG n)) [IsFiniteMeasure μ] (Q : TracePolynomial) (r : GG n) :
    Integrable (fun g => evM (gm (r * g)) Q) μ := by
  obtain ⟨C, hC⟩ := exists_norm_eval_tracePolynomial_le (n := n) Q
  exact Integrable.of_bound ((cont_ev Q).comp (continuous_mul_left r)).aestronglyMeasurable C
    (Filter.Eventually.of_forall fun g => hC _)

theorem totalDegree_jetMatrix_pow_le (Y h : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (m : ℕ) (i j : Fin (2 * n + 1)) :
    ((QuadraticPolynomialMatrix Y h ^ m) i j).totalDegree ≤ m := by
  induction m generalizing i j with
  | zero => simp [Matrix.one_apply]; split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ, Matrix.mul_apply]
    refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun l _ => ?_)
    refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (ih i l) ?_)
    simp only [QuadraticPolynomialMatrix, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)) ?_)
    · simp
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)
    · exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem deg_trpow (Y h : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ) (m : ℕ) :
    ((QuadraticPolynomialMatrix Y h ^ m).trace).totalDegree ≤ m :=
  (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun i _ => totalDegree_jetMatrix_pow_le Y h m i i)

theorem deg_J (Q : TracePolynomial) : ∃ d : ℕ, ∀ Y g : Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℂ, (TracePolynomialJet Y g Q).totalDegree ≤ d := by
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨0, fun Y g => by simp [TracePolynomialJet]⟩
  | add p q hp hq =>
    obtain ⟨d1, h1⟩ := hp; obtain ⟨d2, h2⟩ := hq
    exact ⟨max d1 d2, fun Y g => by rw [map_add]; exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max (h1 Y g) (h2 Y g))⟩
  | mul_X p k hp =>
    obtain ⟨d1, h1⟩ := hp
    refine ⟨d1 + k.natAbs, fun Y g => ?_⟩
    rw [map_mul]; refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add (h1 Y g) ?_)
    simp only [TracePolynomialJet, MvPolynomial.aeval_X, TracePowerJet]; split_ifs
    · exact (deg_trpow _ _ _).trans (by omega)
    · exact (deg_trpow _ _ _).trans (by omega)

theorem eq_single_zero_two_iff (m : Fin 2 →₀ ℕ) : m = Finsupp.single 0 2 ↔ m 0 = 2 ∧ m 1 = 0 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩; ext j; fin_cases j <;> simp [h1, h2]
theorem eq_single_one_one_iff (m : Fin 2 →₀ ℕ) : m = Finsupp.single 1 1 ↔ m 0 = 0 ∧ m 1 = 1 := by
  constructor
  · rintro rfl; simp
  · rintro ⟨h1, h2⟩; ext j; fin_cases j <;> simp [h1, h2]

theorem sum_ind {S : Finset (Fin 2 →₀ ℕ)} (c : (Fin 2 →₀ ℕ) → ℂ) (s : Fin 2 →₀ ℕ) (hc : s ∉ S → c s = 0) :
    ∑ m ∈ S, c m * (if m = s then 1 else 0) = c s := by
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (hc h).symm

theorem ell_term (m : Fin 2 →₀ ℕ) (d : ℕ) (hm : m 0 + m 1 ≤ d) :
    (term (m 0) (m 1) (d - m 0 - m 1)).coeff 2 - d * (term (m 0) (m 1) (d - m 0 - m 1)).coeff 0 =
      4 * (if m = Finsupp.single 0 2 then 1 else 0) + 2 * (if m = Finsupp.single 1 1 then 1 else 0) := by
  rw [term_coeff2, term_coeff0, if_congr (eq_single_zero_two_iff m) rfl rfl, if_congr (eq_single_one_one_iff m) rfl rfl]
  by_cases ha : m 0 = 0 ∧ m 1 = 0
  · rw [if_pos ha, if_pos ha, ha.1, ha.2]; simp
  by_cases hb : m 0 = 2 ∧ m 1 = 0
  · rw [if_neg ha, if_neg ha, if_pos hb, if_pos hb]; simp [hb.1]
  by_cases hc : m 0 = 0 ∧ m 1 = 1
  · rw [if_neg ha, if_neg ha, if_neg hb, if_pos hc, if_neg (by omega), if_pos (by omega)]; simp
  rw [if_neg ha, if_neg ha, if_neg hb, if_neg hc, if_neg (by omega), if_neg (by omega)]; simp

theorem key (μ : Measure (GG n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] (x : UnitaryCasimirIndex (2 * n + 1))
    (hx : x.2.1 ≠ x.2.2) (Q : TracePolynomial) : Integrable (fun g => SecondOrderCoefficient (XX x) (gm g) Q) μ ∧ ∫ g, SecondOrderCoefficient (XX x) (gm g) Q ∂μ = 0 := by
  obtain ⟨d, hd⟩ := deg_J (n := n) Q
  have hcurve : ∀ τ : ℝ, ∃ r : GG n, gm r = QuadraticRotationMatrix x ((2 * τ / (1 + τ ^ 2) : ℝ) : ℂ) ((2 * τ ^ 2 / (1 + τ ^ 2) : ℝ) : ℂ) :=
    fun τ => by
    have hpos : (0:ℝ) < 1 + τ ^ 2 := by positivity
    have hab : (2 * τ / (1 + τ ^ 2)) ^ 2 + (2 * τ ^ 2 / (1 + τ ^ 2)) ^ 2 = 2 * (2 * τ ^ 2 / (1 + τ ^ 2)) := by
      field_simp <;> ring
    exact mem_G _ (Rm_mul_star_eq_one x hx _ _ hab) (det_rotation_eq_one x hx _ _ (by exact_mod_cast hab))
  choose r hr using hcurve
  set Y := XX x
  let ψ : GG n → Polynomial ℂ := fun g => ∑ m ∈ (TracePolynomialJet Y (gm g) Q).support,
      Polynomial.C (MvPolynomial.coeff m (TracePolynomialJet Y (gm g) Q)) * term (m 0) (m 1) (d - m 0 - m 1)
  have hsupp : ∀ g, ∀ m ∈ (TracePolynomialJet Y (gm g) Q).support, m 0 + m 1 ≤ d := fun g m hm => by
    have := MvPolynomial.le_totalDegree hm
    have e : m.sum (fun _ e => e) = m 0 + m 1 := by rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    rw [e] at this; exact this.trans (hd _ _)
  have hdeg : ∀ g, (ψ g).natDegree ≤ 2 * d := fun g => by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    refine (Polynomial.natDegree_C_mul_le _ _).trans ((term_natDegree _ _ _).trans ?_)
    have := hsupp g m hm; omega
  have hℓ : ∀ g, (ψ g).coeff 2 - d * (ψ g).coeff 0 = 2 * SecondOrderCoefficient Y (gm g) Q := fun g => by
    simp only [ψ, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have : ∀ m ∈ (TracePolynomialJet Y (gm g) Q).support, MvPolynomial.coeff m (TracePolynomialJet Y (gm g) Q) * (term (m 0) (m 1) (d - m 0 - m 1)).coeff 2 -
        d * (MvPolynomial.coeff m (TracePolynomialJet Y (gm g) Q) * (term (m 0) (m 1) (d - m 0 - m 1)).coeff 0) =
        4 * (MvPolynomial.coeff m (TracePolynomialJet Y (gm g) Q) * (if m = Finsupp.single 0 2 then 1 else 0)) +
          2 * (MvPolynomial.coeff m (TracePolynomialJet Y (gm g) Q) * (if m = Finsupp.single 1 1 then 1 else 0)) := fun m hm => by
      have := ell_term m d (hsupp g m hm)
      linear_combination (MvPolynomial.coeff m (TracePolynomialJet Y (gm g) Q)) * this
    rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      sum_ind (fun m => MvPolynomial.coeff m (TracePolynomialJet Y (gm g) Q)) _ (fun h => MvPolynomial.notMem_support_iff.1 h),
      sum_ind (fun m => MvPolynomial.coeff m (TracePolynomialJet Y (gm g) Q)) _ (fun h => MvPolynomial.notMem_support_iff.1 h)]
    simp only [SecondOrderCoefficient]; ring
  have heval : ∀ g (τ : ℝ), (ψ g).eval (τ : ℂ) = (1 + (τ:ℂ) ^ 2) ^ d * evM (gm (r τ * g)) Q := fun g τ => by
    have h1 : (1 + (τ:ℂ) ^ 2) ≠ 0 := by exact_mod_cast (show (1 + τ ^ 2 : ℝ) ≠ 0 by positivity)
    have hR' : star (QuadraticRotationMatrix x ((2 * τ / (1 + τ ^ 2) : ℝ) : ℂ) ((2 * τ ^ 2 / (1 + τ ^ 2) : ℝ) : ℂ)) =
        1 + (-((2 * τ / (1 + τ ^ 2) : ℝ) : ℂ)) • Y + ((2 * τ ^ 2 / (1 + τ ^ 2) : ℝ) : ℂ) • (Y * Y) := by
      rw [star_Rm_eq_Rm_neg]; simp only [QuadraticRotationMatrix, Complex.ofReal_neg]; rfl
    rw [gm_mul, hr τ, ← eval_J _ _ Y (gm g) (QuadraticRotationMatrix x _ _) rfl hR' Q, MvPolynomial.eval_eq', Finset.mul_sum]
    simp only [ψ, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Fin.prod_univ_two]
    have hmd := hsupp g m hm
    obtain ⟨e, he⟩ : ∃ e, d = m 0 + m 1 + e := ⟨d - m 0 - m 1, by omega⟩
    have hsub : d - m 0 - m 1 = e := by omega
    rw [hsub, he]
    simp only [term, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_add, Polynomial.eval_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
    push_cast
    rw [div_pow, div_pow, pow_add, pow_add]
    field_simp
  have hint : ∀ τ : ℝ, Integrable (fun g => (ψ g).eval (τ : ℂ)) μ := fun τ => by
    simp only [heval]; exact (integ_ev μ Q (r τ)).const_mul _
  let ℓ : Polynomial ℂ →ₗ[ℂ] ℂ := Polynomial.lcoeff ℂ 2 - (d : ℂ) • Polynomial.lcoeff ℂ 0
  obtain ⟨w, hw⟩ := lagrange_exists_linearFunctional_eq_sum_eval_nat ℓ (2 * d)
  have h2 : ∀ g, SecondOrderCoefficient Y (gm g) Q = (1 / 2 : ℂ) * ∑ i, w i * (ψ g).eval (((i : ℕ) : ℝ) : ℂ) := fun g => by
    have := hw (ψ g) (hdeg g)
    simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, Polynomial.lcoeff_apply, smul_eq_mul, hℓ g] at this
    push_cast; rw [← this]; ring
  have hinv : ∀ τ : ℝ, ∫ g, evM (gm (r τ * g)) Q ∂μ = ∫ g, evM (gm g) Q ∂μ := fun τ =>
    integral_mul_left_eq_self (fun g => evM (gm g) Q) (r τ)
  have hpoly : ∑ i : Fin (2 * d + 1), w i * (1 + ((((i : ℕ) : ℝ) : ℂ)) ^ 2) ^ d = 0 := by
    have hdg : ((1 + Polynomial.X ^ 2 : Polynomial ℂ) ^ d).natDegree ≤ 2 * d := by
      refine (Polynomial.natDegree_pow_le).trans ?_
      have : (1 + Polynomial.X ^ 2 : Polynomial ℂ).natDegree ≤ 2 := (Polynomial.natDegree_add_le _ _).trans (by simp)
      nlinarith
    have := hw _ hdg
    obtain ⟨h0, -, h2'⟩ := coeff_one_add_X_sq_pow d
    simp only [ℓ, LinearMap.sub_apply, LinearMap.smul_apply, Polynomial.lcoeff_apply, smul_eq_mul, h0, h2',
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_X] at this
    push_cast; rw [← this]; ring
  have hI : Integrable (fun g => SecondOrderCoefficient (XX x) (gm g) Q) μ := by
    refine Integrable.congr ?_ (Filter.Eventually.of_forall fun g => (h2 g).symm)
    exact (integrable_finset_sum _ fun i _ => (hint _).const_mul _).const_mul _
  refine ⟨hI, ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall h2), integral_const_mul, integral_finset_sum]
  · simp only [integral_const_mul, heval, hinv]
    simp only [← mul_assoc]; rw [← Finset.sum_mul, hpoly]; simp
  · intro i _; exact (hint _).const_mul _
end ArtinGaloisProofs.SpecialUnitaryWeylMoments
