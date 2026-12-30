import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.OneRoot.Equivariance

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.OneRootIntegration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {d : Bool} {θ : ℤ} {ε : ℂ} {χ : Fin n → ℂ} {α : RadicalRoot d n}
  {F : SpinorGL (kv v) n → ℂ}

theorem cont_nn (hcont : St_cont) (α : RadicalRoot d n) : Continuous fun y : kv v => nn (Pi.single α y : RadicalRoot d n → kv v) := by
  have h : Continuous fun y : kv v => (Pi.single α y : RadicalRoot d n → kv v) := by
    refine continuous_pi fun β => ?_
    by_cases e : β = α
    · subst e; simp only [Pi.single_eq_same]; exact continuous_id
    · simp only [Pi.single_eq_of_ne e]; exact continuous_const
  exact (hcont (kv v) n d).2.1.comp h

theorem continuous_oppositeUnipotent_single_mul (hcont : St_cont) (α : RadicalRoot d n) (g : SpinorGL (kv v) n) :
    Continuous fun y : kv v => nb (Pi.single α y : RadicalRoot d n → kv v) * g := by
  unfold nb
  exact ((continuous_const.mul (cont_nn hcont α)).mul continuous_const).mul continuous_const

theorem contF (hN : UnipotentElementProperties (kv v) n d) (hcont : St_cont) (hsec : St_sec) {τ : ℤ} (hC : ChamberTransformationLaws d θ ε χ τ F) (g : SpinorGL (kv v) n) (hg : g ∈ SpinorNormaliser _ n d) :
    Continuous fun y : kv v => F (nb (Pi.single α y) * g) := by
  have hF : ContinuousOn F (SpinorNormaliser (kv v) n d) := (hsec k v n d θ 1 1 one_ne_zero one_ne_zero).2 F fun g hg κ hκ hK => by
    rw [hC.rt g hg κ hκ 0 hK, zpow_zero, one_mul]
  exact hF.comp_continuous (continuous_oppositeUnipotent_single_mul hcont α g) fun y => mul_mem (hN.mem _).2 hg

theorem norm_rootSign (α : RadicalRoot d n) (y : kv v) : ‖sg α y‖ = ‖y‖ := by
  unfold sg; split_ifs
  · exact norm_neg y
  · rfl

theorem far (hN : UnipotentElementProperties (kv v) n d) (hq1 : NumberFieldPlaces.St_q1) (hmu : LocalHaarMeasureProperties) (hcont : St_cont) (hkv : LocalSphericalDataStatement) (α : RadicalRoot d n) (θ : ℤ) (g : SpinorGL (kv v) n) :
    ∃ m : ℕ, ∀ (y : (kv v)ˣ) (j : ℕ), m ≤ j → od y.val = -j → Kv θ 0 (g⁻¹ * nn (Pi.single α (-sg α (y⁻¹).val)) * g) := by
  have hc : Continuous fun x : kv v => g⁻¹ * nn (Pi.single α x : RadicalRoot d n → kv v) * g :=
    (continuous_const.mul (cont_nn hcont α)).mul continuous_const
  have hU : {x : kv v | Kv θ 0 (g⁻¹ * nn (Pi.single α x : RadicalRoot d n → kv v) * g)} ∈ 𝓝 (0 : kv v) := by
    refine hc.continuousAt.preimage_mem_nhds (((hkv k v n d θ).top 0).1.mem_nhds ?_)
    show Kv θ 0 (g⁻¹ * nn (Pi.single α (0 : kv v) : RadicalRoot d n → kv v) * g)
    rw [Pi.single_zero, hN.mul.1, mul_one, inv_mul_cancel]
    exact (hkv k v n d θ).one
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hU
  have hq : (2 : ℝ) ≤ q v := (hq1 k).1 v
  have hq0 : 0 < q v := by linarith
  have hq' : (q v)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hδ hq'
  refine ⟨m, fun y j hj hy => hb ?_⟩
  rw [mem_ball_zero_iff, norm_neg, norm_rootSign, norm_eq_zpow_neg_order_of_haar hmu, order_inv_of_haar hmu, hy, neg_neg, _root_.zpow_neg, zpow_natCast, ← inv_pow]
  exact lt_of_le_of_lt (pow_le_pow_of_le_one (inv_nonneg.2 hq0.le) hq'.le hj) hm

theorem F_far (hN : UnipotentElementProperties (kv v) n d) (hmu : LocalHaarMeasureProperties) (hrot : St_rot) (hwall : St_wall) (hχ : ∀ i, χ i ≠ 0)
    (hC : ChamberTransformationLaws d θ ε χ (wall α - 1) F) (g : SpinorGL (kv v) n) (hg : g ∈ SpinorNormaliser _ n d) (c y₀ : (kv v)ˣ) (j : ℕ) (hj : od c.val = -j)
    (hK : Kv θ 0 (g⁻¹ * nn (Pi.single α (-sg α ((c * y₀)⁻¹).val)) * g)) :
    F (nb (Pi.single α (c * y₀).val) * g) = F (mm α y₀ * g) * (χ α.1.1 * χ α.1.2 / ε ^ 2) ^ j := by
  rw [F_big hN hrot hwall hC g hg _ hK, apply_rootWeylElement_mul_scale hN hmu hrot hχ hC g hg, hj, _root_.zpow_neg, zpow_natCast, ← inv_pow, inv_div, mul_comm]

theorem integ (hN : UnipotentElementProperties (kv v) n d) (hq1 : NumberFieldPlaces.St_q1) (hmu : LocalHaarMeasureProperties) (hgeo : St_geo) (hcont : St_cont) (hkv : LocalSphericalDataStatement) (hsec : St_sec)
    (hrot : St_rot) (hwall : St_wall) (hχ : ∀ i, χ i ≠ 0) (hC : ChamberTransformationLaws d θ ε χ (wall α - 1) F)
    (hY : ‖q v * (χ α.1.1 * χ α.1.2 / ε ^ 2)‖ < 1) (g : SpinorGL (kv v) n) (hg : g ∈ SpinorNormaliser _ n d) :
    Integrable (fun y => F (nb (Pi.single α y) * g)) (normalizedLocalHaarMeasure v) := by
  obtain ⟨m, hm⟩ := far hN hq1 hmu hcont hkv α θ g
  refine (hgeo k v _ _ hY).2 (contF hN hcont hsec hC g hg) ⟨‖F (mm α 1 * g)‖, m, fun y j hj hy => ?_⟩
  have h := F_far hN hmu hrot hwall hχ hC g hg y 1 j hy (by rw [mul_one]; exact hm y j hj hy)
  rw [mul_one] at h
  rw [h, norm_mul, norm_pow]

end GeneralLinearForms.Proofs₂.OneRootIntegration
