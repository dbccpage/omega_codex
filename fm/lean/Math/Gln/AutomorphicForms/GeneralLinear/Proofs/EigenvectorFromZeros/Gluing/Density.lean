import Gln.AutomorphicForms.GeneralLinear.EigenvectorFromZeros.AdelicBasics
import Gln.AutomorphicForms.GeneralLinear.Proofs.EigenvectorFromZeros.Gluing.RowBounds

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.Proofs₂.GluingDensity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EigenvectorFromZeros

variable {k : Type} [Field k] [NumberField k] {m : ℕ}

theorem archComponent_rat_row (r : Fin m → k) :
    glInfiniteComponent (rat (row r)) = row fun i => pinf (algebraMap k (Ad k) (r i)) := by
  show GeneralLinearGroup.map pinf (GeneralLinearGroup.map (algebraMap k (Ad k)) (row r)) = _
  rw [row_map, row_map]; rfl

theorem localComponent_rat_row (v : Pl k) (r : Fin m → k) :
    gv v (rat (row r)) = row fun i => pv v (algebraMap k (Ad k) (r i)) := by
  show GeneralLinearGroup.map (pv v) (GeneralLinearGroup.map (algebraMap k (Ad k)) (row r)) = _
  rw [row_map, row_map]; rfl

theorem main : AdelicBasicFactsHold → AdelicAnalysis.St_cmp → WeakApproximationDivisible → St_cell → St_dens := by
  intro _ hc hapx hcell k _ _ m S M g hM hg U hU
  have C := hc k (m + 1)
  obtain ⟨U', hU'U, hU'o, hgU'⟩ := mem_nhds_iff.1 hU
  have hcont : Continuous fun x : GL (Fin (m + 1)) (EE k) => g * jE ((glInfiniteComponent g)⁻¹ * x) :=
    continuous_const.mul (C.cont.2.1.comp (continuous_const.mul continuous_id))
  have hVo := hU'o.preimage hcont
  obtain ⟨ρ, p, hp, hρ⟩ := hcell k m (glInfiniteComponent g) _ (hVo.mem_nhds (by simpa using hgU'))
  have hcont2 : Continuous fun ρ' : Fin m → EE k => row ρ' * p := cont_row.mul continuous_const
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 ((hVo.preimage hcont2).mem_nhds hρ)
  choose r hr1 hr2 using fun i => hapx k S M (ε / 2) (ρ i) (half_pos hε)
  have hin : (fun i => pinf (algebraMap k (Ad k) (r i))) ∈ Metric.ball ρ ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (hr1 i) (half_lt_self hε)
  have hg'U : g * jE ((glInfiniteComponent g)⁻¹ * (row (fun i => pinf (algebraMap k (Ad k) (r i))) * p)) ∈ U' := hball hin
  obtain ⟨κ, hκ1, hκ2⟩ := C.ex 1 (fun v => if v ∈ S then gv v (rat (row r)) else 1) (by
    filter_upwards [S.finite_toSet.compl_mem_cofinite] with v hv
    have : v ∉ S := hv
    simp only [if_neg this]
    exact one_mem _)
  refine ⟨r, (rat (row r))⁻¹ * (g * jE ((glInfiniteComponent g)⁻¹ * (row (fun i => pinf (algebraMap k (Ad k) (r i))) * p))) * κ,
    g * jE ((glInfiniteComponent g)⁻¹ * (row (fun i => pinf (algebraMap k (Ad k) (r i))) * p)), κ, hU'U hg'U, ?_, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro u hu
    rw [map_mul, hg u hu, (C.jE _).2 u, one_mul]
  · have : glInfiniteComponent ((rat (row r))⁻¹ * (g * jE ((glInfiniteComponent g)⁻¹ * (row (fun i => pinf (algebraMap k (Ad k) (r i))) * p))) * κ) = p := by
      rw [map_mul, map_mul, map_mul, map_inv, hκ1, (C.jE _).1, archComponent_rat_row]
      group
    rw [this]; exact hp
  · intro u hu
    rw [map_mul, map_mul, map_mul, map_inv, hκ2, if_pos hu, hg u hu, (C.jE _).2 u]
    group
  · rw [hκ1, Units.val_one, sub_self, norm_zero]
  · intro v hv
    have : v ∉ S := hv
    rw [hκ2, if_neg this]
  · intro v
    rw [hκ2]
    by_cases hv : v ∈ S
    · rw [if_pos hv, localComponent_rat_row]
      have c1 : ‖pv v M.val‖ ≤ 1 := hM.2.1 v
      have B := row_bd (fun x : v.adicCompletion k => ‖x‖) norm_zero (le_of_eq norm_one) ‖pv v M.val‖ (norm_nonneg _) c1
        (fun i => pv v (algebraMap k (Ad k) (r i))) (fun i => hr2 i v hv)
      have B' := row_bd (fun x : v.adicCompletion k => ‖x‖) norm_zero (le_of_eq norm_one) ‖pv v M.val‖ (norm_nonneg _) c1
        (-fun i => pv v (algebraMap k (Ad k) (r i))) (fun i => by
          simp only [Pi.neg_apply, norm_neg]; exact hr2 i v hv)
      refine ⟨(C.ko v _).2 fun a b => ⟨(B a b).1, ?_⟩, fun a b => (B a b).2⟩
      have e : (row fun i => pv v (algebraMap k (Ad k) (r i))).inv = (row (-fun i => pv v (algebraMap k (Ad k) (r i)))).val := by
        rw [← GeneralLinearForms.Proofs₂.UnitEntryDecomposition.row_inv]; rfl
      rw [e]; exact (B' a b).1
    · rw [if_neg hv]
      exact ⟨one_mem _, fun a b => by simp⟩
  · group

end GeneralLinearForms.Proofs₂.GluingDensity
