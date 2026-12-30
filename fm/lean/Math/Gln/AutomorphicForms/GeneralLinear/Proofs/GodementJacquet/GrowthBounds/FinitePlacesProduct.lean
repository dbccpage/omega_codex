import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.GrowthBounds.NormsAtInfinity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.TotallyRealInfiniteNorms
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory

theorem maxInv_one : mx 1 = 1 := by simp [mx]

theorem real_pt {x : ℝ} (hx : 0 < x) (R N : ℕ) :
    mx x ^ R * ((1 + x) ^ (N + 2 * R))⁻¹ ≤ (x ^ R)⁻¹ * ((1 + x) ^ N)⁻¹ := by
  have hA : max x 1 ^ (2 * R) ≤ (1 + x) ^ (2 * R) :=
    pow_le_pow_left₀ (le_max_of_le_right zero_le_one) (max_le (by linarith) (by linarith)) _
  have pos : 0 < (1 + x) ^ (2 * R) := by positivity
  calc mx x ^ R * ((1 + x) ^ (N + 2 * R))⁻¹
      = (x ^ R)⁻¹ * ((1 + x) ^ N)⁻¹ * (max x 1 ^ (2 * R) * ((1 + x) ^ (2 * R))⁻¹) := by
        rw [maxInv_eq_inv_mul_max_sq hx, pow_add, mul_pow, inv_pow, ← pow_mul, mul_inv]; ring
    _ ≤ (x ^ R)⁻¹ * ((1 + x) ^ N)⁻¹ * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← div_eq_mul_inv]; exact div_le_one_of_le₀ hA pos.le
    _ = _ := mul_one _

theorem fin_pt {x m : ℝ} (hx : 0 < x) (hm : x ≤ m) (R : ℕ) : mx x ^ R ≤ (x ^ R)⁻¹ * max m 1 ^ (2 * R) := by
  rw [maxInv_eq_inv_mul_max_sq hx, mul_pow, inv_pow, ← pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_of_le_right zero_le_one) (max_le_max hm le_rfl) _) (by positivity)

section
variable {k : Type} [Field k] [NumberField k]

def IdeleDenominatorConstant (M : (Ad k)ˣ) (R : ℕ) : ℝ := ∏ᶠ v : Pl k, max ‖pv v (M⁻¹ : (Ad k)ˣ).val‖ 1 ^ (2 * R)

theorem fin_le (hb : AdeleComponentProperties k) (β M : (Ad k)ˣ) (hI : IsIntegralAdele₂ (M.val * β.val)) (R : ℕ) :
    ∏ᶠ v : Pl k, mx ‖pv v β.val‖ ^ R ≤ ((∏ᶠ v : Pl k, ‖pv v β.val‖) ^ R)⁻¹ * IdeleDenominatorConstant M R := by
  have h1 := GeneralLinearForms.Proofs₂.IdeleLogNorm.fin_supp hb β
  have h2 := GeneralLinearForms.Proofs₂.IdeleLogNorm.fin_supp hb M⁻¹
  set S : Finset (Pl k) := h1.toFinset ∪ h2.toFinset with hS
  have s1 : Function.mulSupport (fun v : Pl k => mx ‖pv v β.val‖ ^ R) ⊆ S := fun v hv => by
    refine Finset.mem_union_left _ (h1.mem_toFinset.2 fun h => hv ?_)
    simp only at h ⊢; rw [h, maxInv_one, one_pow]
  have s2 : Function.mulSupport (fun v : Pl k => ‖pv v β.val‖) ⊆ S := fun v hv =>
    Finset.mem_union_left _ (h1.mem_toFinset.2 hv)
  have s3 : Function.mulSupport (fun v : Pl k => max ‖pv v (M⁻¹ : (Ad k)ˣ).val‖ 1 ^ (2 * R)) ⊆ S := fun v hv => by
    refine Finset.mem_union_right _ (h2.mem_toFinset.2 fun h => hv ?_)
    simp only at h ⊢; rw [h, max_self, one_pow]
  unfold IdeleDenominatorConstant
  rw [finprod_eq_prod_of_mulSupport_subset _ s1, finprod_eq_prod_of_mulSupport_subset _ s2,
    finprod_eq_prod_of_mulSupport_subset _ s3, ← Finset.prod_pow, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod₀ (fun v _ => pow_nonneg (maxInv_nonneg (GeneralLinearForms.Proofs₂.IdeleLogNorm.norm_localPart_idele_pos β v)) _) fun v _ => ?_
  refine fin_pt (GeneralLinearForms.Proofs₂.IdeleLogNorm.norm_localPart_idele_pos β v) ?_ R
  have e1 := GeneralLinearForms.Proofs₂.IdeleLogNorm.norm_mul_inv M v
  have e2 : ‖pv v M.val‖ * ‖pv v β.val‖ ≤ 1 := by rw [← norm_mul, ← map_mul]; exact hI v
  have hp := GeneralLinearForms.Proofs₂.IdeleLogNorm.norm_localPart_idele_pos M v
  nlinarith [GeneralLinearForms.Proofs₂.IdeleLogNorm.norm_localPart_idele_pos β v]
end

end GeneralLinearForms.GodementJacquet.TotallyRealInfiniteNorms
