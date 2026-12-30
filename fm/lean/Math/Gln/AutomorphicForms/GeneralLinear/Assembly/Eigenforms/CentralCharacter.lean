import Gln.AutomorphicForms.GeneralLinear.Assembly.Statements.RationalField
import Gln.AutomorphicForms.GeneralLinear.EveryPlace.Assembly

open NumberField Filter Complex RamanujanSelberg Matrix Topology
open scoped Classical Matrix.Norms.Operator

namespace GeneralLinearForms.LanglandsGroupStatements
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.Main.Top GeneralLinearForms.Proofs₂.TwistCentralCharacter
open GeneralLinearForms.Proofs₂.IdeleCharacters

def scalarGroup {n : ℕ} (φ : G ℚ n → ℂ) (h0 : φ ≠ 0) : Subgroup (Ad ℚ)ˣ where
  carrier := {z | ∃ c : ℂ, ∀ g, φ (blockScalarDiagonal n z * g) = c * φ g}
  one_mem' := ⟨1, fun g => by rw [dia_one_eq_one, one_mul, one_mul]⟩
  mul_mem' := by
    rintro z w ⟨c, hc⟩ ⟨d, hd⟩
    exact ⟨c * d, fun g => by rw [partialScalar_mul₆, mul_assoc, hc, hd, mul_assoc]⟩
  inv_mem' := by
    rintro z ⟨c, hc⟩
    have key : ∀ g, φ g = c * φ (blockScalarDiagonal n z⁻¹ * g) := fun g => by
      rw [← hc, ← mul_assoc, ← partialScalar_mul₆, mul_inv_cancel, dia_one_eq_one, one_mul]
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact h0 (funext fun g => by rw [key g, zero_mul]; rfl)
    exact ⟨c⁻¹, fun g => by rw [key g, inv_mul_cancel_left₀ hc0]⟩

theorem scalarGroup_closed {n : ℕ} (φ : G ℚ n → ℂ) (h0 : φ ≠ 0) (hφ : Continuous φ) :
    IsClosed (scalarGroup φ h0 : Set (Ad ℚ)ˣ) := by
  obtain ⟨g₀, hg⟩ := Function.ne_iff.1 h0
  have hg' : φ g₀ ≠ 0 := hg
  have e : (scalarGroup φ h0 : Set (Ad ℚ)ˣ) = ⋂ g, {z | φ (blockScalarDiagonal n z * g) = φ (blockScalarDiagonal n z * g₀) / φ g₀ * φ g} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_setOf_eq]
    refine ⟨fun ⟨c, hc⟩ g => ?_, fun h => ⟨_, h⟩⟩
    rw [hc, hc, mul_div_cancel_right₀ _ hg']
  have hd : ∀ g, Continuous fun z : (Ad ℚ)ˣ => φ (blockScalarDiagonal n z * g) := fun g => hφ.comp ((continuous_scalarBlock n n).mul continuous_const)
  rw [e]
  exact isClosed_iInter fun g => isClosed_eq (hd g) (((hd g₀).div_const _).mul continuous_const)

theorem s_cen : St_cen := by
  intro den n hn E z
  have top := den E.S (scalarGroup E.φ E.cusp.ne) (scalarGroup_closed _ _ E.cusp.cont) (fun x => ⟨1, fun g => ?_⟩) fun v hv t => ?_
  · have : z ∈ scalarGroup E.φ E.cusp.ne := top ▸ Subgroup.mem_top z
    exact this
  · have e := partialScalar_map (algebraMap ℚ (Ad ℚ)) (n := n) n x
    erw [e, E.cusp.inv, one_mul]
  · obtain ⟨⟨ϖ, hϖ⟩, -, h3, -, h5, h6⟩ := s_Ve_uniformiserAndDetCompatibility ℚ n v
    have hs := E.sat v hv
    let e : (v.adicCompletion ℚ)ˣ →* (Ad ℚ)ˣ :=
      { toFun := fun t => GeneralLinearGroup.det (finitePlaceEmbedding v (blockScalarDiagonal 1 t) : G ℚ 1)
        map_one' := by rw [dia_one_eq_one, map_one, map_one]
        map_mul' := fun s t => by rw [partialScalar_mul₆, map_mul, map_mul] }
    have descentField1 : ∀ t g, E.φ (blockScalarDiagonal n (e t) * g) = E.φ (g * finitePlaceEmbedding v (blockScalarDiagonal n t)) := fun t g => by
      rw [h3, scalarMatrix_comm₃]; rfl
    have hpi : e ϖ ∈ scalarGroup E.φ E.cusp.ne :=
      ⟨_, fun g => by rw [descentField1, ← (h6 E.φ ϖ hs.unr g).1, hs.eig ϖ hϖ n hn le_rfl g]⟩
    have h0 : Valued.v t.val ≠ 0 := by rw [Valuation.ne_zero_iff]; exact t.ne_zero
    obtain ⟨j, hj⟩ : ∃ j : ℤ, Valued.v t.val = WithZero.exp j := ⟨_, (WithZero.exp_log h0).symm⟩
    have hu : Valued.v ((t * ϖ ^ j : (v.adicCompletion ℚ)ˣ) : v.adicCompletion ℚ) = 1 := by
      rw [Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_zpow₀, hj]
      unfold Unif at hϖ
      rw [hϖ, ← WithZero.exp_zsmul, ← WithZero.exp_add]
      simp
    have h := h5 _ (scalarBlock_unit_mem_integralGL v _ hu)
    rw [det_dia_one₃] at h
    have hm : e (t * ϖ ^ j) ∈ scalarGroup E.φ E.cusp.ne := ⟨1, fun g => by rw [descentField1, hs.unr _ h, one_mul]⟩
    rw [map_mul, map_zpow] at hm
    exact (Subgroup.mul_mem_cancel_right _ (zpow_mem hpi j)).1 hm

end GeneralLinearForms.LanglandsGroupStatements
