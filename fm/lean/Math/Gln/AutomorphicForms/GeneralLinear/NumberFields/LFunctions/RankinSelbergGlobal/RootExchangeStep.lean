import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergGlobal.RootExchangeCosets

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays GeneralLinearForms.Main.Top
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant iteratedLocalOperators)
open GeneralLinearForms.Growth.RootExchange₄ (el cl HeisenbergExchange)
namespace Exchange
open GeneralLinearForms.Growth.RootExchange₄ GeneralLinearForms.Proofs₂
variable {K : Type} [Field K] [NumberField K] [AdeleTopologyProperties K] {n m j : ℕ} {u : Pl K} {B : AdelicBoundedContinuous K (n + 1) →L[ℂ] AdelicBoundedContinuous K (n + 1)}

theorem swap (R : HeisenbergExchange m j B) (hq : m ≤ j) (h : m ≤ n + 1) {φ : AdelicBoundedContinuous K (n + 1)} (hφ : IsInvariantRationalUnipotentFromRow (n + 1) φ) (L : AdelicBoundedContinuous K (n + 1))
    (hL : ∀ g, L g = avg fun x : Fin m → Ad K => B φ (el (rw j x) * g)) (g) (hi : Integrable (fun z : Fin m → Ad K => L (up h g * el (cl (j + 1) z))) (muP K _)) :
    avg (fun z : Fin m → Ad K => B φ (el (cl (j + 1) z) * up h g)) = exp (lnd g) * ∫ z : Fin m → Ad K, L (up h g * el (cl (j + 1) z)) ∂muP K _ := by
  have hq' := hq.trans j.le_succ
  simp only [up_cl hq'] at hi ⊢
  set f : (Fin m → Ad K) → ℂ := fun z => L (el (cl (j + 1) z) * up h g) with hf
  have cf' : Continuous f := L.continuous.comp ((cl_cont hq').mul continuous_const)
  have e := reduction_theory_linear_statement K m (transposeInverse₃ g⁻¹)
  have e1 : lnd (transposeInverse₃ g⁻¹) = lnd g := congrArg ln (Units.ext (det_transpose g.val))
  have e2 : (fun z : Fin m → Ad K => z ᵥ* (transposeInverse₃ g⁻¹).val) = fun z => g.val *ᵥ z := funext fun z => vecMul_transpose g.val z
  rw [e1, e2] at e
  have mg := (by fun_prop : Continuous fun z : Fin m → Ad K => g.val *ᵥ z).measurable.aemeasurable (μ := muP K _)
  have i1 : Integrable f (muP K _) := by
    have := (integrable_map_measure cf'.aestronglyMeasurable mg).2 hi
    rwa [e, integrable_smul_measure (by simpa using Real.exp_pos _) ENNReal.ofReal_ne_top] at this
  have e3 := integral_map mg cf'.aestronglyMeasurable
  rw [e, integral_smul_measure, ENNReal.toReal_ofReal (Real.exp_pos _).le, real_smul] at e3
  rw [← e3, ← mul_assoc, ofReal_exp, ← exp_add, ofReal_neg, add_neg_cancel, exp_zero, one_mul]
  have A := adelicAnalysis_average_holds K (Fin m)
  have := A.haar
  have : Countable K := Countable.of_equiv _ (Module.finBasis ℚ K).equivFun.toEquiv.symm
  have := Countable.of_equiv _ (PoissonUnfolding.eqv (k := K) (ι := Fin m))
  have u1 := (unfold cf'.measurable.enorm).trans_lt i1.2
  have ms : ∀ ξ : Fin m → K, Continuous fun z => f (-ra ξ + z) := fun ξ => cf'.comp (continuous_const.add continuous_id)
  rw [A.dom.integral_eq_tsum' f i1, ← (PoissonUnfolding.eqv (k := K) (ι := Fin m)).tsum_eq]
  refine Eq.trans ?_ (integral_tsum (f := fun (ξ : Fin m → K) z => f (-ra ξ + z)) (fun ξ => (ms ξ).aestronglyMeasurable) ?_)
  · refine integral_congr_ae ((ae_lt_top (Measurable.tsum fun ξ => (ms ξ).measurable.enorm) u1.ne).mono fun z hz => ?_)
    have c : ∀ ξ, cf (fun x : Fin m → Ad K => B φ (el (rw j x) * (el (cl (j + 1) z) * up h g))) ξ = f (-ra ξ + z) := fun ξ => by
      simp only [hf]
      rw [hL, cf, cl_add hq', mul_assoc, show -ra ξ = ra (-ξ) from funext fun _ => (map_neg _ _).symm]
      congr 1; funext x
      rw [R.hei φ hφ x (ra (-ξ)), R.per' φ hφ, mul_comm, ← psi_neg, dotProduct_comm, ← dotProduct_neg, show -ra ξ = ra (-ξ) from funext fun _ => (map_neg _ _).symm]
    have := adelic_analysis_fourier_statement K _ _ (R.cp hq hφ (el (cl (j + 1) z) * up h g)).1 (R.cp hq hφ _).2 (by
      simp only [c]; exact NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hz.ne)) 0
    have p0 : psi (0 : Ad K) = 1 := by rw [← map_zero (algebraMap K (Ad K)), (adelic_analysis_additive_character K).2.2.2.1]
    simp only [c] at this
    simpa [p0, rw, onePlus_zero] using this.tsum_eq.symm
  · rw [← lintegral_tsum fun ξ => (ms ξ).measurable.enorm.aemeasurable]; exact u1.ne

theorem eigen (R : HeisenbergExchange m j B) (hq : m ≤ j) (h : m ≤ n + 1) {ψ : AdelicBoundedContinuous K (n + 1)} (a : IsInvariantRationalUnipotentFromRow (n + 1) ψ) (g) (x z : Fin m → Ad K) :
    psi (x ⬝ᵥ z) * avg (fun y : Fin m → Ad K => B ψ (el (rw j y) * (up h g * (el (cl (j + 1) z) * el (rw j x))))) =
      avg fun y : Fin m → Ad K => B ψ (el (rw j y) * (up h g * el (cl (j + 1) z))) := by
  have hq' := hq.trans j.le_succ
  rw [← mul_assoc, up_cl hq', ← (adelicAnalysis_average_holds K _).shift _ (x ᵥ* g.inv) (R.cp hq a (_ * up h g)).1 (R.cp hq a _).2, ← avg_mul]
  congr 1; funext y
  rw [mul_assoc, up_rw' hq, R.hei ψ a, R.hei ψ a, rw_add hq, mul_assoc (el _), ← mul_assoc (psi _), ← (adelic_analysis_additive_character K).1,
    add_dotProduct, dotProduct_mulVec (_ ᵥ* _), vecMul_vecMul, g.inv_val, vecMul_one, add_comm]

theorem jFin_cl (hq : m ≤ j) (b : Fin m → kv u) : (finitePlaceEmbedding u (el (cl j b)) : G K n) = el (cl j (ev u ∘ b)) := (emb_el_eq_el_map _ (cl_sq hq b)).trans (congrArg el (cl_map _ j b))
theorem jFin_rw (hq : m ≤ j) (b : Fin m → kv u) : (finitePlaceEmbedding u (el (rw j b)) : G K n) = el (rw j (ev u ∘ b)) := (emb_el_eq_el_map _ (rw_sq hq b)).trans (congrArg el (rw_map _ j b))
theorem jE_el_cl (hq : m ≤ j) (b : Fin m → EE K) : (jE (el (cl j b)) : G K n) = el (cl j (infiniteInclusion ∘ b)) := (emb_el_eq_el_map _ (cl_sq hq b)).trans (congrArg el (cl_map _ j b))
theorem jE_el_rw (hq : m ≤ j) (b : Fin m → EE K) : (jE (el (rw j b)) : G K n) = el (rw j (infiniteInclusion ∘ b)) := (emb_el_eq_el_map _ (rw_sq hq b)).trans (congrArg el (rw_map _ j b))
theorem gv_el_cl (hq : m ≤ j) (z : Fin m → Ad K) : gv u (el (cl j z) : G K n) = el (cl j (pv u ∘ z)) := (onePlus_map _ (cl_sq hq z)).trans (congrArg el (cl_map _ j z))
theorem ginf_el_cl (hq : m ≤ j) (z : Fin m → Ad K) : glInfiniteComponent (el (cl j z) : G K n) = el (cl j (pinf ∘ z)) := (onePlus_map _ (cl_sq hq z)).trans (congrArg el (cl_map _ j z))
theorem el_mem_Kl {Z : Matrix (Fin n) (Fin n) (kv u)} (h : Z * Z = 0) {t : kv u} (ht : ‖t‖ ≤ 1) (hZ : ∀ a b, ‖Z a b‖ ≤ ‖t‖) : el Z ∈ PrincipalCongruenceSubgroup₉ u n t := by
  have := ultra u
  refine ⟨((adelicAnalysis_aux_three_holds K n).ko u _).2 fun a b => ?_, by simpa [onePlus_val h] using hZ⟩
  rw [onePlus_val h, onePlus_inv h, sub_eq_add_neg]
  exact ⟨one_add_le le_rfl (fun a b => (hZ a b).trans ht) a b, one_add_le le_rfl (fun a b => by simpa using (hZ a b).trans ht) a b⟩
theorem cl_Kl (hq : m ≤ j) {t : kv u} (ht : ‖t‖ ≤ 1) {b : Fin m → kv u} (hb : ‖b‖ ≤ ‖t‖) : el (cl j b) ∈ PrincipalCongruenceSubgroup₉ u n t := el_mem_Kl (cl_sq hq b) ht fun a c => by
  rw [cl_ap]; split_ifs
  · exact (norm_le_pi_norm b _).trans hb
  · simp
theorem rw_Kl (hq : m ≤ j) {t : kv u} (ht : ‖t‖ ≤ 1) {b : Fin m → kv u} (hb : ‖b‖ ≤ ‖t‖) : el (rw j b) ∈ PrincipalCongruenceSubgroup₉ u n t := el_mem_Kl (rw_sq hq b) ht fun a c => by
  rw [rw_ap]; split_ifs
  · exact (norm_le_pi_norm b _).trans hb
  · simp

theorem box_closed (β : Pl K → ℝ) : IsClosed {z : Fin m → Ad K | ∀ u, ‖pv u ∘ z‖ ≤ β u} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun u => isClosed_le (continuous_pi fun i => ((adelic_analysis_basis_statement K).cont.2.2 u).1.comp (continuous_apply i)).norm continuous_const
theorem localComponent_unit_ne_zero₂ (M : (Ad K)ˣ) (u : Pl K) : pv u M.val ≠ 0 := (M.isUnit.map (pv u)).ne_zero
theorem integral_inv_mul_iff_norm_le (M : (Ad K)ˣ) (z : Fin m → Ad K) : (∀ i, IsIntegralAdele₂ ((M⁻¹).val * z i)) ↔ ∀ u, ‖pv u ∘ z‖ ≤ ‖pv u M.val‖ := by
  simp only [IsIntegralAdele₂, pi_norm_le_iff_of_nonneg (norm_nonneg _), map_mul, map_units_inv, norm_mul, norm_inv]
  rw [forall_comm]
  refine forall₂_congr fun u i => ?_
  rw [inv_mul_le_iff₀ (norm_pos_iff.2 (localComponent_unit_ne_zero₂ M u)), mul_one]; rfl
variable (K m) in
theorem base : ∃ c : ℝ, 0 < c ∧ ∀ (S : Finset (Pl K)) (M : (Ad K)ˣ), IsModulus₂ S M → ∀ f : (Fin m → EE K) → ℂ, Integrable f →
    IntegrableOn (fun z => f (pinf ∘ z)) {z : Fin m → Ad K | ∀ u, ‖pv u ∘ z‖ ≤ ‖pv u M.val‖} (muP K _) ∧
    ∫ z in {z : Fin m → Ad K | ∀ u, ‖pv u ∘ z‖ ≤ ‖pv u M.val‖}, f (pinf ∘ z) ∂muP K _ = ((c * ∏ u ∈ S, ‖pv u M.val‖) ^ m : ℝ) * ∫ p, f p := by
  obtain ⟨hH, -, c, c0, hc⟩ := adelicAnalysis_measure_holds K
  have Bs := adelic_analysis_basis_statement K
  refine ⟨c, c0, fun S M hM f hf => ?_⟩
  have e := PureTensorFourierTransform.prod_dim Bs hH hc (adelic_analysis_aux_three K) (m := m) (e := 0) hM.1 (by simp)
  simp only [Pi.zero_apply, sub_zero, integral_inv_mul_iff_norm_le] at e
  rw [(adelic_analysis_logarithm_statement K).fin M S hM.1 hM.2.2, Real.exp_sum, Finset.prod_congr rfl fun u _ => Real.exp_log (norm_pos_iff.2 (localComponent_unit_ne_zero₂ M u))] at e
  have hm : Measurable (fun x : Fin m → Ad K => pinf ∘ x) := (continuous_pi fun i => Bs.cont.1.comp (continuous_apply i)).measurable
  have i1 := hf.smul_measure (ENNReal.pow_ne_top (n := m) (ENNReal.ofReal_ne_top (r := c * ∏ u ∈ S, ‖pv u M.val‖)))
  rw [← e] at i1
  refine ⟨(integrable_map_measure i1.1 hm.aemeasurable).1 i1, ?_⟩
  rw [← integral_map hm.aemeasurable i1.1, e, integral_smul_measure, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity), real_smul]

theorem places (t β : Pl K → ℝ) (R : ∀ u : Pl K, Finset (Fin m → kv u)) (S : Finset (Pl K))
    (hR : ∀ u ∈ S, ∀ y, (∑ b ∈ R u, if ‖y - b‖ ≤ t u then (1 : ℂ) else 0) = if ‖y‖ ≤ β u then 1 else 0) (F : (Fin m → Ad K) → ℂ) (I : Finset (Pl K) → (Fin m → Ad K) → ℂ)
    (h0 : ∀ e, pinf ∘ e = 0 → IntegrableOn (fun z => F (e + z)) {z | ∀ u, ‖pv u ∘ z‖ ≤ t u} (muP K _) ∧ ∫ z in {z | ∀ u, ‖pv u ∘ z‖ ≤ t u}, F (e + z) ∂muP K _ = I ∅ e)
    (h1 : ∀ P, ∀ u ∉ P, ∀ e, I (insert u P) e = ∑ b ∈ R u, I P (e + ev u ∘ b)) (e) (he : pinf ∘ e = 0) :
    IntegrableOn (fun z => F (e + z)) {z | ∀ u, ‖pv u ∘ z‖ ≤ S.piecewise β t u} (muP K _) ∧ ∫ z in {z | ∀ u, ‖pv u ∘ z‖ ≤ S.piecewise β t u}, F (e + z) ∂muP K _ = I S e := by
  have Bs := adelic_analysis_basis_statement K
  have := (adelicAnalysis_average_holds K (Fin m)).haar
  induction S using Finset.induction_on generalizing e with
  | empty => exact h0 e he
  | insert u P hu ih =>
    have ih' := fun b : Fin m → kv u => ih (fun w hw => hR w (Finset.mem_insert_of_mem hw)) (e + ev u ∘ b) (by
      funext i; simpa [(Bs.ev u _).1] using congrFun he i)
    have := peel (muP K (Fin m)) (fun w z => ‖pv w ∘ z‖) (P.piecewise β t) u (β u) (fun z => pv u ∘ z) (fun b => ev u ∘ b) (R u)
      (by rw [Finset.piecewise_eq_of_notMem _ _ _ hu]; exact hR u (Finset.mem_insert_self ..)) (fun _ => rfl)
      (fun b x => by funext i; simp [(Bs.ev u _).2.1]) (fun w hw b x => by congr 1; funext i; simp [(Bs.ev u _).2.2 w hw])
      (box_closed _).measurableSet (box_closed _).measurableSet (fun z => F (e + z)) fun b => by simpa only [add_assoc] using (ih' b).1
    rw [Finset.piecewise_insert, h1 P u hu]
    refine ⟨this.1, this.2.trans (Finset.sum_congr rfl fun b _ => ?_)⟩
    simpa only [add_assoc] using (ih' b).2

end Exchange
end GeneralLinearForms.Pairs
