import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.WhittakerProducts
import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GrowthBounds.RealPlacesProduct
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Iwasawa.CompactSets
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Integrability.Measurability

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory
open GeneralLinearForms.GodementJacquet.TotallyRealInfiniteNorms

theorem glue (hB : St_base) (k : Type) [Field k] [NumberField k] [IsTotallyReal k] (n : ℕ) (T : Finset (Pl k)) (PR PF : G k n → ℂ) (rR rF : ℕ) (M : (Ad k)ˣ) (BF : ℝ)
    (hR : ∀ (C : ℝ) (N : ℕ), ∃ B : ℝ, ∀ (y : G k n) (t : Fin n → (Ad k)ˣ) (o : G k n), Uni y → o ∈ BoundedEntriesSet₂ C → (∃ j, t j = 1) →
      ‖PR (y * dg t * o)‖ ≤ B * ∏ i : Fin n with i.val + 1 < n, ∏ τ, mx ‖grA τ (rt t i).val‖ ^ rR * ((1 + ‖grA τ (rt t i).val‖) ^ N)⁻¹)
    (hF : ∀ (y : G k n) (t : Fin n → (Ad k)ˣ) (o : G k n), Uni y → (∀ v, gv v o ∈ KO v n) → (∃ j, t j = 1) → (∀ j, ∀ v ∈ T, pv v (t j).val = 1) →
      ‖PF (y * dg t * o)‖ ≤ BF * ∏ i : Fin n with i.val + 1 < n, ∏ᶠ v : Pl k, mx ‖pv v (rt t i).val‖ ^ rF ∧
      (PF (y * dg t * o) ≠ 0 → ∀ i : Fin n, i.val + 1 < n → IsIntegralAdele₂ (M.val * (rt t i).val))) :
    ∃ r : ℝ, ∀ (C : ℝ) (N : ℕ), ∃ (M : (Ad k)ˣ) (B : ℝ),
      ∀ (y : G k n) (t : Fin n → (Ad k)ˣ) (o : G k n), Uni y → o ∈ BoundedEntriesSet₂ C → (∃ j, t j = 1) → (∀ j, ∀ v ∈ T, pv v (t j).val = 1) →
        ‖PR (y * dg t * o) * PF (y * dg t * o)‖ ≤ B * ∏ i : Fin n with i.val + 1 < n, gz N M (rt t i).val * Real.exp (-r * ln (rt t i)) := by
  have hb : AdeleComponentProperties k := hB.bas k
  refine ⟨((rR + rF : ℕ) : ℝ), fun C N => ?_⟩
  obtain ⟨BR, hBR⟩ := hR C (N + 2 * (rR + rF))
  refine ⟨M, |BR| * |BF| * max (IdeleDenominatorConstant M (rR + rF)) 1 ^ n, fun y t o hy ho ht hT => ?_⟩
  have hko : ∀ v, gv v o ∈ KO v n := GeneralLinearForms.Proofs₂.IwasawaCompactSets.localComponent_mem_integralGL_of_boundedSet (hB.cmp k n) C o ho
  obtain ⟨hF1, hF2⟩ := hF y t o hy hko ht hT
  have hR1 := hBR y t o hy ho ht
  set R := rR + rF with hRdef
  have hK1 : 0 ≤ max (IdeleDenominatorConstant M R) 1 := le_max_of_le_right zero_le_one
  have hrhs : 0 ≤ ∏ i : Fin n with i.val + 1 < n, gz N M (rt t i).val * Real.exp (-(R : ℝ) * ln (rt t i)) :=
    Finset.prod_nonneg fun i _ => mul_nonneg (GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.decayWeight_nonneg₃ _ _ _) (Real.exp_pos _).le
  rw [norm_mul]
  by_cases h0 : PF (y * dg t * o) = 0
  · rw [h0, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) hrhs
  have hI := hF2 h0
  have hA : ‖PR (y * dg t * o)‖ ≤ |BR| * ∏ i : Fin n with i.val + 1 < n,
      ∏ τ : k →+* ℂ, mx ‖grA τ (rt t i).val‖ ^ R * ((1 + ‖grA τ (rt t i).val‖) ^ (N + 2 * R))⁻¹ := by
    refine hR1.trans ?_
    have h0' : 0 ≤ ∏ i : Fin n with i.val + 1 < n,
        ∏ τ : k →+* ℂ, mx ‖grA τ (rt t i).val‖ ^ rR * ((1 + ‖grA τ (rt t i).val‖) ^ (N + 2 * R))⁻¹ :=
      Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun τ _ =>
        mul_nonneg (pow_nonneg (maxInv_nonneg (norm_adeleRealComponent_pos _ τ)) _) (by positivity)
    refine (mul_le_mul_of_nonneg_right (le_abs_self BR) h0').trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    exact Finset.prod_le_prod₀ (fun i _ => Finset.prod_nonneg fun τ _ =>
        mul_nonneg (pow_nonneg (maxInv_nonneg (norm_adeleRealComponent_pos _ τ)) _) (by positivity)) fun i _ =>
      Finset.prod_le_prod₀ (fun τ _ => mul_nonneg (pow_nonneg (maxInv_nonneg (norm_adeleRealComponent_pos _ τ)) _) (by positivity)) fun τ _ =>
        mul_le_mul_of_nonneg_right (mx_pow_le_pow_of_le (norm_adeleRealComponent_pos _ τ) (Nat.le_add_right rR rF)) (by positivity)
  have hQ : ‖PF (y * dg t * o)‖ ≤ |BF| * ∏ i : Fin n with i.val + 1 < n,
      ∏ᶠ v : Pl k, mx ‖pv v (rt t i).val‖ ^ R := by
    refine hF1.trans ?_
    have h0' : 0 ≤ ∏ i : Fin n with i.val + 1 < n, ∏ᶠ v : Pl k, mx ‖pv v (rt t i).val‖ ^ rF :=
      Finset.prod_nonneg fun i _ => finprod_nonneg fun v => pow_nonneg (maxInv_nonneg (GeneralLinearForms.Proofs₂.IdeleLogNorm.norm_localPart_idele_pos _ v)) _
    refine (mul_le_mul_of_nonneg_right (le_abs_self BF) h0').trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    refine Finset.prod_le_prod₀ (fun i _ => finprod_nonneg fun v => pow_nonneg (maxInv_nonneg (GeneralLinearForms.Proofs₂.IdeleLogNorm.norm_localPart_idele_pos _ v)) _)
      fun i _ => ?_
    have s : Function.mulSupport (fun v : Pl k => mx ‖pv v (rt t i).val‖ ^ R) ⊆
        (GeneralLinearForms.Proofs₂.IdeleLogNorm.fin_supp hb (rt t i)).toFinset := fun v hv =>
      (GeneralLinearForms.Proofs₂.IdeleLogNorm.fin_supp hb (rt t i)).mem_toFinset.2 fun h => hv (by simp only at h ⊢; rw [h, maxInv_one, one_pow])
    have s' : Function.mulSupport (fun v : Pl k => mx ‖pv v (rt t i).val‖ ^ rF) ⊆
        (GeneralLinearForms.Proofs₂.IdeleLogNorm.fin_supp hb (rt t i)).toFinset := fun v hv =>
      (GeneralLinearForms.Proofs₂.IdeleLogNorm.fin_supp hb (rt t i)).mem_toFinset.2 fun h => hv (by simp only at h ⊢; rw [h, maxInv_one, one_pow])
    rw [finprod_eq_prod_of_mulSupport_subset _ s, finprod_eq_prod_of_mulSupport_subset _ s']
    exact Finset.prod_le_prod₀ (fun v _ => pow_nonneg (maxInv_nonneg (GeneralLinearForms.Proofs₂.IdeleLogNorm.norm_localPart_idele_pos _ v)) _) fun v _ =>
      mx_pow_le_pow_of_le (GeneralLinearForms.Proofs₂.IdeleLogNorm.norm_localPart_idele_pos _ v) (Nat.le_add_left rF rR)
  refine (mul_le_mul hA hQ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun i _ => Finset.prod_nonneg
    fun τ _ => mul_nonneg (pow_nonneg (maxInv_nonneg (norm_adeleRealComponent_pos _ τ)) _) (by positivity)))).trans ?_
  rw [mul_mul_mul_comm, ← Finset.prod_mul_distrib]
  have hBB : 0 ≤ |BR| * |BF| := by positivity
  refine (mul_le_mul_of_nonneg_left ?_ hBB).trans (le_of_eq (mul_assoc _ _ _).symm)
  calc ∏ i : Fin n with i.val + 1 < n, ((∏ τ : k →+* ℂ, mx ‖grA τ (rt t i).val‖ ^ R * ((1 + ‖grA τ (rt t i).val‖) ^ (N + 2 * R))⁻¹) *
        ∏ᶠ v : Pl k, mx ‖pv v (rt t i).val‖ ^ R)
      ≤ ∏ i : Fin n with i.val + 1 < n, (max (IdeleDenominatorConstant M R) 1 * (gz N M (rt t i).val * Real.exp (-(R : ℝ) * ln (rt t i)))) := by
        refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (Finset.prod_nonneg fun τ _ =>
          mul_nonneg (pow_nonneg (maxInv_nonneg (norm_adeleRealComponent_pos _ τ)) _) (by positivity))
          (finprod_nonneg fun v => pow_nonneg (maxInv_nonneg (GeneralLinearForms.Proofs₂.IdeleLogNorm.norm_localPart_idele_pos _ v)) _)) fun i hi => ?_
        refine (step_i hb (rt t i) M (hI i (Finset.mem_filter.1 hi).2) R N).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _)
          (mul_nonneg (GeneralLinearForms.Proofs₂.IntegrabilityTorusMajorant.decayWeight_nonneg₃ _ _ _) (Real.exp_pos _).le)
    _ ≤ max (IdeleDenominatorConstant M R) 1 ^ n * ∏ i : Fin n with i.val + 1 < n, gz N M (rt t i).val * Real.exp (-(R : ℝ) * ln (rt t i)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (le_max_right _ _) ?_) hrhs
        exact (Finset.card_le_univ _).trans (Fintype.card_fin n).le

end GeneralLinearForms.Proofs₂.WhittakerGaugeEstimate
