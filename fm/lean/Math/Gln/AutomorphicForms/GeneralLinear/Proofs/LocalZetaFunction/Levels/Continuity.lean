import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.CongruenceSubgroups

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg MeasureTheory
open scoped Classical

noncomputable section
namespace GeneralLinearForms.Proofs₂.LevelContinuity
open GeneralLinearForms.LocalZetaFunction GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.RankinSelbergDefinitions

open Matrix
open scoped Topology

theorem main : AdelicAnalysis.St_bas → AdelicAnalysis.St_cmp → LocallyConstantOfHasLevel := by
  intro hbas hcmp k _ _ v n t F ht hF
  have um : ∀ x y : v.adicCompletion k, ‖x + y‖ ≤ max ‖x‖ ‖y‖ := fun x y => (((hbas k).nrm v x).2.2 y).2
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht
  have hε : 0 < min ‖t‖ 1 := lt_min hn one_pos
  have cv : Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ.val : Matrix (Fin n) (Fin n) (v.adicCompletion k)) := Units.continuous_val
  have ci : Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ⁻¹.val : Matrix (Fin n) (Fin n) (v.adicCompletion k)) := Units.continuous_coe_inv
  have c1 : ∀ a b : Fin n, Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ.val - 1) a b := fun a b => by
    show Continuous fun κ : GL (Fin n) (v.adicCompletion k) => κ.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b
    exact (cv.matrix_elem a b).sub continuous_const
  have c2 : ∀ a b : Fin n, Continuous fun κ : GL (Fin n) (v.adicCompletion k) => (κ⁻¹.val - 1) a b := fun a b => by
    show Continuous fun κ : GL (Fin n) (v.adicCompletion k) => κ⁻¹.val a b - (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b
    exact (ci.matrix_elem a b).sub continuous_const
  have hnb : ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), κ ∈ PrincipalCongruenceSubgroup₉ v n t := by
    have e1 : ∀ a b : Fin n, ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), ‖(κ.val - 1) a b‖ ≤ min ‖t‖ 1 := fun a b => by
      have := (c1 a b).continuousAt.preimage_mem_nhds (x := 1) (by simpa using Metric.closedBall_mem_nhds (0 : v.adicCompletion k) hε)
      filter_upwards [this] with κ hκ
      simpa using hκ
    have e2 : ∀ a b : Fin n, ∀ᶠ κ in 𝓝 (1 : GL (Fin n) (v.adicCompletion k)), ‖(κ⁻¹.val - 1) a b‖ ≤ 1 := fun a b => by
      have := (c2 a b).continuousAt.preimage_mem_nhds (x := 1) (by simpa using Metric.closedBall_mem_nhds (0 : v.adicCompletion k) one_pos)
      filter_upwards [this] with κ hκ
      simpa using hκ
    have E1 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (e1 a)
    have E2 := Filter.eventually_all.2 fun a => Filter.eventually_all.2 (e2 a)
    filter_upwards [E1, E2] with κ h1 h2
    have int : ∀ (A : Matrix (Fin n) (Fin n) (v.adicCompletion k)), (∀ a b, ‖(A - 1) a b‖ ≤ 1) → ∀ a b, ‖A a b‖ ≤ 1 := fun A hA a b => by
      have e : A a b = (A - 1) a b + (1 : Matrix (Fin n) (Fin n) (v.adicCompletion k)) a b := by simp
      rw [e]
      refine le_trans (um _ _) (max_le (hA a b) ?_)
      rw [Matrix.one_apply]; split_ifs <;> simp
    exact ⟨((hcmp k n).ko v κ).2 fun a b => ⟨int _ (fun a b => le_trans (h1 a b) (min_le_right _ _)) a b, int κ⁻¹.val h2 a b⟩,
      fun a b => le_trans (h1 a b) (min_le_left _ _)⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  have hc : Continuous fun y : GL (Fin n) (v.adicCompletion k) => x⁻¹ * y := continuous_const.mul continuous_id
  have : ∀ᶠ y in 𝓝 x, x⁻¹ * y ∈ PrincipalCongruenceSubgroup₉ v n t := by
    have h1 : Filter.Tendsto (fun y : GL (Fin n) (v.adicCompletion k) => x⁻¹ * y) (𝓝 x) (𝓝 1) := by
      have := hc.tendsto x
      rwa [inv_mul_cancel] at this
    exact h1.eventually hnb
  filter_upwards [this] with y hy
  have := hF _ hy x
  simpa using this

end GeneralLinearForms.Proofs₂.LevelContinuity
