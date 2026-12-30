import Gln.AutomorphicForms.GeneralLinear.Proofs.MatrixZetaIntegrals.HeckeCharacter.StrongApproximation

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.DeepCharacters GeneralLinearForms.Proofs₂.AdelicWeakApproximation GeneralLinearForms.Proofs₂.TwistCentralCharacter GeneralLinearForms.Proofs₂.DirichletNormCharacter

variable {k : Type} [Field k] [NumberField k]

theorem norm_eq_of (v : Pl k) (x y : v.adicCompletion k) (h : ‖x - y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have : x = y + (x - y) := by ring
  rw [this, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne', max_eq_left h.le]

theorem fin_val (hb : AdeleComponentProperties k) (hc : AdelicGLComponentProperties k 1) (hs : St_sa) (m : ℕ) (hm : m ≠ 0) (χ : DirichletCharacter ℂ m)
    (he : χ.Even) (S : Finset (Pl k)) (hne : S.Nonempty) (hSm : ∀ v : Pl k, (m : 𝓞 k) ∈ v.asIdeal → v ∈ S)
    (χ' : (Ad k)ˣ →* ℂ) (hχ : IsChar χ') (hS : ∀ v ∉ S, IsUnramifiedWithValueAt χ' v (dc χ v)) (ε : ℝ) (M : (Ad k)ˣ) (hε : 0 < ε)
    (hM : IsModulus₂ Set.univ M) (hN : ∀ y : G k 1, Near Set.univ ε M y → ph χ' y = 1) (L : (Ad k)ˣ) (hL : IsIntegralAdele₂ L.val)
    (hLS : ∀ v ∈ S, ‖pv v L.val‖ < 1) (y : (Ad k)ˣ) (hy : ∀ v, ‖pv v y.val‖ = 1) :
    ∃ ξ : 𝓞 k, (∀ v, ‖algebraMap k (v.adicCompletion k) (ξ : k) - pv v y.val‖ ≤ ‖pv v L.val‖) ∧
      χ' y = (χ ((Algebra.norm ℤ ξ : ℤ) : ZMod m))⁻¹ := by
  obtain ⟨ξ₀, h0⟩ := strong hb hs y.val (M * L)
  have h0' : ∀ v, ‖algebraMap k (v.adicCompletion k) ξ₀ - pv v y.val‖ ≤ ‖pv v M.val‖ * ‖pv v L.val‖ := fun v => by
    have := h0 v; rwa [Units.val_mul, map_mul, norm_mul] at this
  have hA : ∀ v, ‖algebraMap k (v.adicCompletion k) ξ₀ - pv v y.val‖ ≤ ‖pv v M.val‖ := fun v =>
    (h0' v).trans (mul_le_of_le_one_right (norm_nonneg _) (hL v))
  have hB : ∀ v, ‖algebraMap k (v.adicCompletion k) ξ₀ - pv v y.val‖ ≤ ‖pv v L.val‖ := fun v =>
    (h0' v).trans (mul_le_of_le_one_left (norm_nonneg _) (hM.2.1 v))
  have hint : IsIntegralAdele₂ (algebraMap k (Ad k) ξ₀) := fun v => by
    rw [(hb.alg ξ₀).2.1]
    have : algebraMap k (v.adicCompletion k) ξ₀ = (algebraMap k (v.adicCompletion k) ξ₀ - pv v y.val) + pv v y.val := by ring
    rw [this]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hB v).trans (hL v)) (hy v).le)
  obtain ⟨ξ, rfl⟩ := (hb.alg ξ₀).2.2.1 hint
  have hSu : ∀ v ∈ S, ‖algebraMap k (v.adicCompletion k) (ξ : k)‖ = 1 := fun v hv => by
    rw [← hy v]; exact norm_eq_of v _ _ (by rw [hy v]; exact (hB v).trans_lt (hLS v hv))
  have hξ0 : ξ ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := hne
    have := hSu v hv
    simp at this
  have hξk : (ξ : k) ≠ 0 := by simpa using hξ0
  refine ⟨ξ, hB, ?_⟩
  obtain ⟨b, hb1, hbv⟩ := finPart hb (y * (iot (Units.mk0 (ξ : k) hξk))⁻¹)
  have hbv' : ∀ v, pv v b.val = pv v y.val * (algebraMap k (v.adicCompletion k) (ξ : k))⁻¹ := fun v => by
    rw [hbv, Units.val_mul, map_mul]
    congr 1
    have h1 : pv v ((iot (Units.mk0 (ξ : k) hξk))⁻¹).val * algebraMap k (v.adicCompletion k) (ξ : k) = 1 := by
      rw [← (hb.alg (ξ : k)).2.1 v, ← map_mul]
      have : ((iot (Units.mk0 (ξ : k) hξk))⁻¹).val * algebraMap k (Ad k) (ξ : k) = 1 :=
        Units.inv_mul (iot (Units.mk0 (ξ : k) hξk))
      rw [this, map_one]
    exact eq_inv_of_mul_eq_one_left h1
  have hyb : χ' y = χ' b := by
    have h1 : χ' (y * (iot (Units.mk0 (ξ : k) hξk))⁻¹ * b⁻¹) = 1 :=
      inf_triv hb hc hs m hm χ he S hSm χ' hχ hS ε M hε hM hN _ fun v => by
        have : pv v (b⁻¹).val * pv v b.val = 1 := by rw [← map_mul, Units.inv_mul, map_one]
        rw [Units.val_mul, map_mul, ← hbv, mul_comm]; exact this
    have h2 : χ' (iot (Units.mk0 (ξ : k) hξk)) = 1 := hχ.triv _
    have h3 : y = y * (iot (Units.mk0 (ξ : k) hξk))⁻¹ * b⁻¹ * b * (iot (Units.mk0 (ξ : k) hξk)) := by group
    conv_lhs => rw [h3, map_mul, map_mul, h1, h2, one_mul, mul_one]
  have hak : ∀ v : Pl k, algebraMap k (v.adicCompletion k) (ξ : k) ≠ 0 := fun v => by
    rw [Ne, map_eq_zero]; exact hξk
  have hf := character_idele_eq_finprod hb hc χ' (dc χ) ε M hN S hS b (by rw [hb1, sub_self, norm_zero]; exact hε.le) (fun v hv1 => ?_)
    fun v hvS => ?_
  · rw [hyb, hf, ← even_abs m χ he, ← (prod_int m χ ξ hξ0).2, ← finprod_inv_distrib]
    refine finprod_congr fun v => ?_
    rw [hbv', map_mul, map_inv₀, val_one hb v _ (hy v), one_mul, val_alg, val_int v ξ hξ0, ← WithZero.exp_neg,
      WithZero.log_exp, neg_neg, _root_.zpow_neg, zpow_natCast]
    rfl
  · rw [hbv', norm_mul, hy, one_mul, norm_inv, inv_eq_one] at hv1
    have : pv v b.val - 1 = (pv v y.val - algebraMap k (v.adicCompletion k) (ξ : k)) *
        (algebraMap k (v.adicCompletion k) (ξ : k))⁻¹ := by
      rw [hbv', sub_mul, mul_inv_cancel₀ (hak v)]
    rw [this, norm_mul, norm_inv, hv1, inv_one, mul_one, norm_sub_rev]
    exact hA v
  · rw [hbv', norm_mul, hy, one_mul, norm_inv, hSu v hvS, inv_one]

end GeneralLinearForms.Proofs₂.MatrixZetaHeckeCharacter
