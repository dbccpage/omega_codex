import Gln.AutomorphicForms.GeneralLinear.Proofs.GodementJacquet.Heights.LocalEstimate

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.IdeleLocalComponents
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

theorem one_le_prod' {ι : Type} (s : Finset ι) (f : ι → ℝ) (h : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  calc (1 : ℝ) = ∏ _i ∈ s, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ => zero_le_one) h

theorem sub_le {ι : Type} {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ) (h : ∀ i ∈ t, 1 ≤ f i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i := by
  rw [← Finset.prod_sdiff hst]
  exact le_mul_of_one_le_left (Finset.prod_nonneg fun i hi => zero_le_one.trans (h i (hst hi)))
    (one_le_prod' _ _ fun i hi => h i (Finset.sdiff_subset hi))

theorem maxInv_one_eq_one : mx 1 = 1 := by unfold mx; simp

section
variable {k : Type} [Field k] [NumberField k] {n : ℕ}

theorem norm_finiteComponent_idele_pos (v : Pl k) (a : (Ad k)ˣ) : 0 < ‖pv v a.val‖ :=
  norm_pos_iff.2 ((a.isUnit.map (pv v)).ne_zero)

theorem pv_rt_eq_one_of_mem {T : Finset (Pl k)} (t : Fin n → (Ad k)ˣ) (hT : ∀ j, ∀ v ∈ T, pv v (t j).val = 1) {v : Pl k}
    (hv : v ∈ T) (i : Fin n) : pv v (rt t i).val = 1 := by
  have e : (fun j => Units.map (pv v).toMonoidHom (t j)) = fun _ => 1 := funext fun j => Units.ext (by
    show pv v (t j).val = 1; exact hT j v hv)
  have h := congrArg Units.val (GeneralLinearForms.Proofs₂.MirabolicFactorization.unitsMap_root (pv v) t i)
  rw [e] at h
  have h1 : rt (fun _ : Fin n => (1 : (v.adicCompletion k)ˣ)) i = 1 := by unfold rt; split <;> simp
  rw [h1] at h
  exact h
end

end GeneralLinearForms.GodementJacquet.IdeleLocalComponents
