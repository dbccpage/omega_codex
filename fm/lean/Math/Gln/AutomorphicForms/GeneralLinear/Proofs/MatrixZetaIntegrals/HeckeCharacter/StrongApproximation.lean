import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.HeckeCharacter.TrivialAtInfinity

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.DeepCharacters GeneralLinearForms.Proofs₂.AdelicWeakApproximation GeneralLinearForms.Proofs₂.TwistCentralCharacter GeneralLinearForms.Proofs₂.DirichletNormCharacter

variable {k : Type} [Field k] [NumberField k]

theorem exU (hb : AdeleComponentProperties k) (e : (EE k)ˣ) (f : ∀ v : Pl k, (v.adicCompletion k)ˣ) (hf : ∀ᶠ v in cofinite, ‖(f v).val‖ = 1) :
    ∃ b : (Ad k)ˣ, pinf b.val = e.val ∧ ∀ v, pv v b.val = (f v).val := by
  obtain ⟨x, hx, hxv⟩ := hb.ex e.val (fun v => (f v).val) (hf.mono fun v h => h.le)
  obtain ⟨x', hx', hxv'⟩ := hb.ex (e⁻¹).val (fun v => ((f v)⁻¹).val) (hf.mono fun v h => by
    rw [Units.val_inv_eq_inv_val, norm_inv, h, inv_one])
  have h1 : x * x' = 1 := hb.ext _ _ (by rw [map_mul, hx, hx', map_one, Units.mul_inv]) fun v => by
    rw [map_mul, hxv, hxv', map_one, Units.mul_inv]
  exact ⟨⟨x, x', h1, by rw [mul_comm]; exact h1⟩, hx, hxv⟩

theorem finPart (hb : AdeleComponentProperties k) (c : (Ad k)ˣ) : ∃ b : (Ad k)ˣ, pinf b.val = 1 ∧ ∀ v, pv v b.val = pv v c.val :=
  exU hb 1 (fun v => Units.map (pv v).toMonoidHom c) (unit_ae hb c)

theorem strong (hb : AdeleComponentProperties k) (hs : St_sa) (y : Ad k) (L : (Ad k)ˣ) :
    ∃ ξ : k, ∀ v, ‖algebraMap k (v.adicCompletion k) ξ - pv v y‖ ≤ ‖pv v L.val‖ := by
  have ho : IsOpen {x : Ad k | IsIntegralAdele₂ ((L⁻¹).val * (x - y))} :=
    hb.opn.isOpen.preimage (continuous_const.mul (continuous_id.sub continuous_const))
  obtain ⟨⟨ξ, e⟩, h⟩ := (hs k).2.2.2.2.1.exists_mem_open ho ⟨y, fun v => by simp⟩
  refine ⟨ξ, fun v => ?_⟩
  have h1 := h v
  have hL : pv v (L⁻¹).val * pv v L.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
  have hL0 : 0 < ‖pv v L.val‖ := by
    rw [norm_pos_iff]; exact right_ne_zero_of_mul_eq_one hL
  have hL1 : ‖pv v (L⁻¹).val‖ * ‖pv v L.val‖ = 1 := by rw [← norm_mul, hL, norm_one]
  rw [map_mul, map_sub, map_add, (hb.alg ξ).2.1, (hb.infiniteEmbeddingComponents e).2, add_zero, norm_mul] at h1
  calc _ = ‖pv v (L⁻¹).val‖ * ‖algebraMap k (v.adicCompletion k) ξ - pv v y‖ * ‖pv v L.val‖ := by
        rw [mul_right_comm, hL1, one_mul]
    _ ≤ 1 * ‖pv v L.val‖ := mul_le_mul_of_nonneg_right h1 hL0.le
    _ = _ := one_mul _

end GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
