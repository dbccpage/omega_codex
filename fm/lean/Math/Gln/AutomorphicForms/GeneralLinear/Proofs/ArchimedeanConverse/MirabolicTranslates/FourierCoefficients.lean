import Gln.AutomorphicForms.GeneralLinear.ArchimedeanConverse.GluingIndependence
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Subgroups

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.MirabolicFourierCoefficients
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ArchimedeanConverse

variable {k : Type} [Field k] [NumberField k]

theorem norm_sum_le_of_forall_norm_le₅ (hb : AdeleComponentProperties k) (u : Pl k) {ι : Type} (s : Finset ι) (f : ι → u.adicCompletion k) (c : ℝ) (hc : 0 ≤ c) (h : ∀ i ∈ s, ‖f i‖ ≤ c) : ‖∑ i ∈ s, f i‖ ≤ c := by
  induction s using Finset.induction_on with
  | empty => simpa using hc
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (((hb.nrm u (f a)).2.2 (∑ i ∈ s, f i)).2).trans (max_le (h a (Finset.mem_insert_self _ _)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → St_co := by
  intro hbas hcmp k _ _ n T y hn
  have hb := hbas k
  have hc := hcmp k n
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let la : Fin n := ⟨n - 1, by omega⟩
  have hrow : ∀ u, lastRow₄ (gv u y) = (gv u y).val la := fun u => GeneralLinearForms.Proofs₂.ReductionMatrixSubgroups.lastRow_eq_val_pred₃ hn _
  have hmax : ∀ u, ∃ j, ‖lastRow₄ (gv u y)‖ = ‖(gv u y).val la j‖ := fun u => by
    obtain ⟨j, hj⟩ := Finite.exists_max fun j => ‖(gv u y).val la j‖
    refine ⟨j, le_antisymm ?_ ?_⟩
    · rw [hrow]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj
    · rw [hrow]; exact norm_le_pi_norm ((gv u y).val la) j
  choose j hj using hmax
  have hone : ∀ u, ∑ i, (gv u y).val la i * (gv u y).inv i la = 1 := fun u => by
    have := congrFun (congrFun (gv u y).val_inv la) la
    simpa [Matrix.mul_apply] using this
  have hne : ∀ u, (gv u y).val la (j u) ≠ 0 := fun u h0 => by
    have hz : ∀ i, (gv u y).val la i = 0 := fun i => by
      have h1 : ‖(gv u y).val la i‖ ≤ ‖lastRow₄ (gv u y)‖ := by rw [hrow]; exact norm_le_pi_norm ((gv u y).val la) i
      rw [hj u, h0, norm_zero] at h1
      exact norm_le_zero_iff.1 h1
    have := hone u
    simp [hz] at this
  have hK : ∀ u, gv u y ∈ KO u n → ‖(gv u y).val la (j u)‖ = 1 := fun u hu => by
    have hk := (hc.ko u _).1 hu
    refine le_antisymm (hk la (j u)).1 ?_
    have h1 : ‖∑ i, (gv u y).val la i * (gv u y).inv i la‖ ≤ ‖(gv u y).val la (j u)‖ := by
      refine norm_sum_le_of_forall_norm_le₅ hb u _ _ _ (norm_nonneg _) fun i _ => ?_
      rw [norm_mul]
      have a1 : ‖(gv u y).val la i‖ ≤ ‖(gv u y).val la (j u)‖ := by
        rw [← hj u, hrow]; exact norm_le_pi_norm ((gv u y).val la) i
      calc _ ≤ ‖(gv u y).val la (j u)‖ * 1 := mul_le_mul a1 (hk i la).2 (norm_nonneg _) (norm_nonneg _)
        _ = _ := mul_one _
    rwa [hone u, norm_one] at h1
  obtain ⟨z, hz1, hz2⟩ := hb.ex 1 (fun u => (gv u y).val la (j u)) ((hc.ae y).mono fun u hu => (hK u hu).le)
  obtain ⟨z', hz1', hz2'⟩ := hb.ex 1 (fun u => ((gv u y).val la (j u))⁻¹) ((hc.ae y).mono fun u hu => by rw [norm_inv, hK u hu, inv_one])
  have hm : z * z' = 1 := hb.ext _ _ (by rw [map_mul, hz1, hz1', mul_one, map_one]) fun v => by
    rw [map_mul, hz2, hz2', mul_inv_cancel₀ (hne v), map_one]
  exact ⟨⟨z, z', hm, by rw [mul_comm]; exact hm⟩, fun u _ => by rw [hj u]; show _ = ‖pv u z‖; rw [hz2]⟩

end GeneralLinearForms.Proofs₂.MirabolicFourierCoefficients
