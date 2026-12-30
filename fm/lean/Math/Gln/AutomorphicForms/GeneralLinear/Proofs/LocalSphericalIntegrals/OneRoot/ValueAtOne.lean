import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalSphericalIntegrals.OneRoot.IntegratedFunction

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate BoundedContinuousFunction ENNReal Matrix.Norms.Operator Topology symmDiff

noncomputable section
namespace GeneralLinearForms.Proofs₂.OneRootIntegration
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.SpinorGroup GeneralLinearForms.LocalSphericalIntegrals

variable {k : Type} [Field k] [NumberField k] {v : Pl k} {n : ℕ} {d : Bool} {θ : ℤ} {ε : ℂ} {χ : Fin n → ℂ} {α : RadicalRoot d n}
  {F : SpinorGL (kv v) n → ℂ}

theorem compactOpenSet_oppositeUnipotent_single (hq1 : NumberFieldPlaces.St_q1) (hkv : LocalSphericalDataStatement) (α : RadicalRoot d n) (θ : ℤ) (y : kv v)
    (h : ‖y‖ ^ 2 ≤ q v ^ (θ * ({α.1.1, α.1.2} : Finset (Fin n)).card)) : Kv θ 0 (nb (Pi.single α y : RadicalRoot d n → kv v)) := by
  have hq : (0 : ℝ) < q v := by linarith [(hq1 k).1 v]
  refine ((hkv k v n d θ).nn _).2 fun β => ?_
  by_cases e : β = α
  · subst e; simpa using h
  · rw [Pi.single_eq_of_ne e, norm_zero]
    have := zpow_pos hq (θ * (({β.1.1, β.1.2} : Finset (Fin n)).card : ℤ))
    simpa using this.le

theorem compactOpenSet_unipotent_single (hq1 : NumberFieldPlaces.St_q1) (hkv : LocalSphericalDataStatement) (α : RadicalRoot d n) (θ : ℤ) (y : kv v)
    (h : ‖y‖ ^ 2 ≤ q v ^ (-θ * ({α.1.1, α.1.2} : Finset (Fin n)).card)) : Kv θ 0 (nn (Pi.single α y : RadicalRoot d n → kv v)) := by
  have hq : (0 : ℝ) < q v := by linarith [(hq1 k).1 v]
  refine ((hkv k v n d θ).nn _).1 fun β => ?_
  by_cases e : β = α
  · subst e; simpa using h
  · rw [Pi.single_eq_of_ne e, norm_zero]
    have := zpow_pos hq (-θ * (({β.1.1, β.1.2} : Finset (Fin n)).card : ℤ))
    simpa using this.le

theorem norm_sq (hmu : LocalHaarMeasureProperties) (c : (kv v)ˣ) : ‖c.val‖ ^ 2 = q v ^ (-2 * od c.val) := by
  rw [norm_eq_zpow_neg_order_of_haar hmu, ← zpow_natCast, ← _root_.zpow_mul]
  congr 1
  push_cast; ring

theorem Kv_zero_nn_single (hq1 : NumberFieldPlaces.St_q1) (hmu : LocalHaarMeasureProperties) (hkv : LocalSphericalDataStatement) (α : RadicalRoot d n) (θ : ℤ) (y : (kv v)ˣ)
    (h : 2 * od y.val ≤ -θ * ({α.1.1, α.1.2} : Finset (Fin n)).card) (s : kv v) (hs : ‖s‖ = ‖(y⁻¹).val‖) :
    Kv θ 0 (nn (Pi.single α s : RadicalRoot d n → kv v)) := by
  have hq : (1 : ℝ) ≤ q v := by linarith [(hq1 k).1 v]
  refine compactOpenSet_unipotent_single hq1 hkv α θ _ ?_
  rw [hs, norm_sq hmu, order_inv_of_haar hmu]
  exact zpow_le_zpow_right₀ hq (by linarith)

theorem Kv_zero_nb_single (hq1 : NumberFieldPlaces.St_q1) (hkv : LocalSphericalDataStatement) (α : RadicalRoot d n) (θ m : ℤ) (y : kv v)
    (h : 2 * m ≤ θ * ({α.1.1, α.1.2} : Finset (Fin n)).card) (hy : ‖y‖ ≤ q v ^ m) : Kv θ 0 (nb (Pi.single α y : RadicalRoot d n → kv v)) := by
  have hq : (1 : ℝ) ≤ q v := by linarith [(hq1 k).1 v]
  refine compactOpenSet_oppositeUnipotent_single hq1 hkv α θ _ ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) hy 2).trans ?_
  rw [← zpow_natCast, ← _root_.zpow_mul]
  exact zpow_le_zpow_right₀ hq (by push_cast; linarith)

theorem value (hN : UnipotentElementProperties (kv v) n d) (hq1 : NumberFieldPlaces.St_q1) (hmu : LocalHaarMeasureProperties) (hgeo : St_geo) (hkv : LocalSphericalDataStatement) (hrot : St_rot) (hwall : St_wall)
    (hχ : ∀ i, χ i ≠ 0) (hC : ChamberTransformationLaws d θ ε χ (wall α - 1) F) (hY : ‖q v * (χ α.1.1 * χ α.1.2 / ε ^ 2)‖ < 1) (m : ℤ) (y₀ : (kv v)ˣ)
    (h0 : od y₀.val = -m) (h1 : 2 * m ≤ θ * ({α.1.1, α.1.2} : Finset (Fin n)).card)
    (h2 : θ * ({α.1.1, α.1.2} : Finset (Fin n)).card ≤ 2 * m + 2) :
    ∫ y, F (nb (Pi.single α y)) ∂normalizedLocalHaarMeasure v = (q v : ℂ) ^ m * (F 1 + F (mm α y₀) * (1 - (q v : ℂ)⁻¹) *
      (q v * (χ α.1.1 * χ α.1.2 / ε ^ 2) / (1 - q v * (χ α.1.1 * χ α.1.2 / ε ^ 2)))) := by
  refine (hgeo k v _ _ hY).1 (F 1) (F (mm α y₀)) m (fun y hy => ?_) (fun y j hj => ?_)
  · have := hC.rt 1 (one_mem _) _ (hN.mem _).2 0 (Kv_zero_nb_single hq1 hkv α θ m y h1 hy)
    rwa [one_mul, zpow_zero, one_mul] at this
  · have hc : od (y * y₀⁻¹).val = -((j + 1 : ℕ) : ℤ) := by
      rw [order_mul_of_haar hmu, order_inv_of_haar hmu, hj, h0]; push_cast; ring
    have e : y * y₀⁻¹ * y₀ = y := inv_mul_cancel_right y y₀
    have hK : Kv θ 0 (nn (Pi.single α (-sg α (y⁻¹).val) : RadicalRoot d n → kv v)) :=
      Kv_zero_nn_single hq1 hmu hkv α θ y (by rw [hj]; linarith) _ (by rw [norm_neg, norm_rootSign])
    have := F_far hN hmu hrot hwall hχ hC 1 (one_mem _) (y * y₀⁻¹) y₀ (j + 1) hc (by rw [e]; simpa using hK)
    rw [e, mul_one, mul_one] at this
    exact this

theorem apply_rootWeylElement_eq_apply_one (hN : UnipotentElementProperties (kv v) n d) (hq1 : NumberFieldPlaces.St_q1) (hmu : LocalHaarMeasureProperties) (hkv : LocalSphericalDataStatement) {τ : ℤ} (hC : ChamberTransformationLaws d θ ε χ τ F) (y₀ : (kv v)ˣ)
    (h0 : -2 * od y₀.val = θ * ({α.1.1, α.1.2} : Finset (Fin n)).card) : F (mm α y₀) = F 1 := by
  have K := hkv k v n d θ
  have a1 : Kv θ 0 (nn (Pi.single α (sg α (y₀⁻¹).val) : RadicalRoot d n → kv v)) :=
    Kv_zero_nn_single hq1 hmu hkv α θ y₀ (by linarith) _ (norm_rootSign _ _)
  have a2 : Kv θ 0 (nb (Pi.single α y₀.val : RadicalRoot d n → kv v)) := compactOpenSet_oppositeUnipotent_single hq1 hkv α θ _ (by rw [norm_sq hmu, h0])
  have a3 : Kv θ (0 + 0 + 0) (mm α y₀) := (K.mul _ _ _ _ ((K.mul _ _ _ _ a1).1 a2)).1 a1
  have := hC.rt 1 (one_mem _) _ (rootWeylElement_mem hN α y₀) _ a3
  rwa [one_mul, add_zero, add_zero, zpow_zero, one_mul] at this

theorem zpow_mul_apply_rootWeylElement_one (hN : UnipotentElementProperties (kv v) n d) (hmt : AllLeviEmbeddingProperties) (hmu : LocalHaarMeasureProperties) (hpl : TwistsAndConjugates.UniformiserAndDetCompatibility) (hkv : LocalSphericalDataStatement) {τ : ℤ} (hC : ChamberTransformationLaws d θ ε χ τ F)
    (hα : α.1.1 = α.1.2) : χ α.1.1 ^ θ * F (mm α 1) = ε ^ θ * F 1 := by
  obtain ⟨t, ht⟩ := exists_order_eq₂ (v := v) hmu hpl θ
  have a := (hkv k v n d θ).m1 t α ht hα
  have hl : lv (dg fun i => if i = α.1.1 then t else 1) ∈ SpinorNormaliser (kv v) n d := ((hmt (kv v) n).mem d _ 1).1
  have h1 := hC.rt 1 (one_mem _) _ (mul_mem hl (rootWeylElement_mem hN α 1)) _ a
  have hd : (blockScalarDiagonal (2 ^ n) (1 : (kv v)ˣ) : SpinorGL (kv v) n) = 1 := by
    apply Units.ext
    rw [((hmt (kv v) n).mem d 1 1).2.2.1]; simp
  have h2 := hC.tor _ (rootWeylElement_mem hN α 1) 1 (fun i => if i = α.1.1 then t else 1)
  rw [hd, one_mul, order_units_one_of_haar hmu, mul_zero, zpow_zero, one_mul,
    prod_one χ α.1.1 _ θ (fun l => by rw [od_ite_one_eq_ite hmu, ht])] at h2
  rw [← h2, ← h1, one_mul]

end GeneralLinearForms.Proofs₂.OneRootIntegration
