import Gln.AnabelianGeometry.Foundations.TraceFormula.TwistedConjugacy.CommutantTensorProduct
noncomputable section
open Classical Matrix Polynomial Pointwise TensorProduct
namespace PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
open OrbitSumCombinatorics Function
variable {ka K : Type} [Field ka] [Field K] [Algebra ka K] {k : ℕ} {X : Ce ka K} {x : P ka K} {t : K} {V : P X.kb X.L}
  {Om : Type} [Field Om] {γ : GL (Fin k) K} {δ c : G X k}
attribute [local instance] Algebra.TensorProduct.rightAlgebra

theorem conj_mem_boundedValuationMatrices (H : LocalExtensionProperties X x t) (g : GL (Fin k) K) : ∃ r : ℕ, ∀ (N : ℤ) y V, liesOverPlace₄ X x V →
    y ∈ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L t) ^ (N + r)) →
    (io X g)⁻¹.val * y * (io X g).val ∈ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L t) ^ N) := by
  obtain ⟨r, hr⟩ := exists_mem_boundedValuationMatrices H.ok.2.1 H.un g.val
  obtain ⟨s, hs⟩ := exists_mem_boundedValuationMatrices H.ok.2.1 H.un g⁻¹.val
  refine ⟨r + s, fun N y V hV h => ?_⟩
  have := mul_mem_boundedValuationMatrices (mul_mem_boundedValuationMatrices ((baseChange_mem_boundedValuationMatrices_iff H hV).2 hs) h) ((baseChange_mem_boundedValuationMatrices_iff H hV).2 hr)
  rw [← zpow_add₀ (valuation_unif_pos₃ (H.up V hV)).ne', ← zpow_add₀ (valuation_unif_pos₃ (H.up V hV)).ne'] at this
  rwa [show -(s : ℤ) + (N + (r + s : ℕ)) + -r = N by push_cast; ring] at this

theorem integral_iff_pow_smul_bounded (H : LocalExtensionProperties X x t) (m : ℕ) (y) : y ∈ IntegralMatricesOverPlace X x k ↔
    ∀ V, liesOverPlace₄ X x V → algebraMap K X.L (t ^ m) • y ∈ BoundedValuationMatrices k V (V.1.valuation (algebraMap K X.L t) ^ (m : ℤ)) :=
  forall₄_congr fun V hV a b => by
    rw [valuation_le_unif_zpow_iff_div_mem (H.up V hV), Matrix.smul_apply, smul_eq_mul, map_pow, zpow_natCast,
      mul_div_cancel_left₀ _ (pow_ne_zero _ (ne_zero_of_isUnif₁₂ (H.up V hV)))]

theorem twistedConjugacy_of_hilbertNinety : E0 → ClosureApproximationDescent → TwistedClassNorms → AdjoinRingOverPlace → HilbertNinetyModulo → CloseNormsCloseTwistedClasses := by
  intro h0 hB hC _ _ ka K _ _ _ X _ _ _ k hX hk γ δ x c hP
  have := finite_constantField_of_extension hX
  have := hX.1
  obtain ⟨⟨s, hs, -⟩, -⟩ := PadicSections.H.placesDiscreteFiniteDegree_holds ka K hX.2.1 x
  obtain ⟨V, hV⟩ := (localExtensionProperties_of_isUnif h0 hX hs).ex
  obtain ⟨t, H⟩ := exists_isPlaceCycleAbove h0 hX hV
  obtain ⟨E, _, _, _, _, _, ρ, e, ha, D⟩ := exists_ellipticElementLatticeData ka hX.2.1 hk hP.1
  obtain ⟨g, v₀, D⟩ := D x
  obtain ⟨s, μ, m1, m2, m3, m4, m5, m6⟩ := commutant_eq_range_tensorProduct (matrixToTensorAlgebra_of_premises h0 hB hC) hX hk hP D.eq ha
  obtain ⟨p1, p2, p3⟩ := integralClosure_semilocal_isPrincipalIdealRing E hX.2.1 x
  let R : Subalgebra ka E := { (integralClosure x.1 E).toSubsemiring with
    algebraMap_mem' := fun c => by
      rw [IsScalarTower.algebraMap_apply ka K E]; exact (integralClosure x.1 E).algebraMap_mem ⟨_, x.2.1 c⟩ }
  obtain ⟨tr, b, b', κ, Q⟩ := exists_cyclicCoverData_tensor (E := E) s m1
  have Q := Q R
  have key : ∀ u, u ∈ R.baseChange X.kb ↔ (io X g)⁻¹.val * μ u * (io X g).val ∈ IntegralMatricesOverPlace X x k := fun u =>
    ⟨baseChange_submodule_induction (Y := R.toSubmodule) (p := fun u => (io X g)⁻¹.val * μ u * (io X g).val ∈ IntegralMatricesOverPlace X x k)
      (fun a y h => by rw [m3, mul_smul_comm, smul_mul_assoc]; exact smul_mem_integralMatricesOverPlace a ((mem_iff_conj_mem_integralMatricesOverPlace D hV y).1 h))
      (fun _ _ h h' => by rw [map_add, mul_add, add_mul]; exact add_mem h h') u, fun h => by
      rw [← Q.sum_trace_smul_dual_basis u]
      refine sum_mem fun j _ => Q.sm ((mem_iff_conj_mem_integralMatricesOverPlace D hV _).2 ?_) (Q.b j).1
      rw [← one_smul X.kb (MatrixBaseChangeHom X _), ← m3, ← Algebra.TensorProduct.right_algebraMap_apply, Q.sum, map_sum, Finset.mul_sum, Finset.sum_mul]
      refine sum_mem fun a ha => ?_
      clear ha
      induction a with
      | zero => simpa [m3] using smul_mem_integralMatricesOverPlace (b' j) h
      | succ a ih =>
        have := matrixTwistHom_mem_integralMatricesOverPlace H ih
        rw [map_mul, map_mul, ← m4] at this
        rw [← apply_pow_apply, ← twist_baseChange_generalLinear]; exact this⟩
  obtain ⟨r, hr⟩ := conj_mem_boundedValuationMatrices H.H g
  obtain ⟨r', hr'⟩ := conj_mem_boundedValuationMatrices H.H g⁻¹
  have t0 := (x.1.valuation_le_one_iff _).1 H.H.un.1.le
  have jR : algebraMap x.1 _ (⟨t, t0⟩ ^ (c + r' + 1)) ∈ (⊥ : Ideal (integralClosure x.1 E)).jacobson := Ideal.mem_sInf.2 fun {I} h => by
    have := h.2
    refine (IsLocalRing.eq_maximalIdeal (I := I.under x.1) inferInstance).ge (Ideal.pow_mem_of_mem _ ?_ _ (by omega))
    exact (x.1.valuation_lt_one_iff _).2 H.H.un.1
  have sc : ∀ u, μ (1 ⊗ₜ algebraMap K E (t ^ (c + r' + 1)) * u) = algebraMap K X.L (t ^ (c + r' + 1)) • μ u := fun u => by
    rw [map_mul, m3, one_smul, AlgHom.commutes, Algebra.smul_def]
    congr 1; exact Matrix.map_algebraMap _ _ (map_zero _) rfl
  refine ⟨c + r' + 1 + r, fun η h1 h2 _ => ?_⟩
  obtain ⟨δ₀, e1⟩ := (m5 δ).1 hP.2.1
  obtain ⟨η₀, e2⟩ := (m5 η).1 h1
  obtain ⟨η₁, e3⟩ := (m5 η⁻¹).1 h1.inv_right
  have e4 : η₀ * η₁ = 1 := m2 (by rw [map_mul, e2, e3, Units.mul_inv, map_one])
  have e5 : μ (nm (tt s) (Module.finrank ka X.kb) (η₁ * δ₀)) = ((io X γ)⁻¹ * TwistedNorm₃ X η)⁻¹.val := by
    rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, Units.eq_inv_mul_iff_mul_eq, ← m6 _ _ e2, ← map_mul, ← hP.2.2, ← m6 _ _ e1]
    have := partialNorm_mul (θ := TensorTwistAlgHom s) η₀ (η₁ * δ₀) (Module.finrank ka X.kb)
    rw [← mul_assoc, e4, one_mul] at this
    exact congrArg μ this.symm
  obtain ⟨q, e6⟩ : ∃ q, 1 ⊗ₜ algebraMap K E (t ^ (c + r' + 1)) * q = nm (tt s) (Module.finrank ka X.kb) (η₁ * δ₀) - 1 :=
    (((pow_ne_zero _ (ne_zero_of_isUnif₁₂ H.H.un)).isUnit.map (algebraMap K E)).map (algebraMap E (X.kb ⊗[ka] E))).smul_bijective.2 _
  obtain ⟨u, q', hq, ⟨u, rfl⟩, e7⟩ := @CyclicCoverData.h90 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q p3 p2 (@exists_denominator_baseChange _ _ _ _ _ _ _ _ R p1) _ jR (η₁ * δ₀) q
    ((key q).2 ((integral_iff_pow_smul_bounded H.H (c + r' + 1) _).2 fun W hW => by
      rw [← smul_mul_assoc, ← mul_smul_comm, ← sc, e6, map_sub, e5, map_one]
      exact hr _ _ W hW (Nat.cast_add (R := ℤ) _ r ▸ (mem_kb_iff_cong.1 (inv_mem h2) W hW).2 _ (H.H.up W hW))))
    (eq_add_of_sub_eq' e6.symm)
  have e7 : η₁ * δ₀ * tt s u.1 = u.1 * (1 + 1 ⊗ₜ algebraMap K E (t ^ (c + r' + 1)) * q') := e7
  refine ⟨Units.map μ u, (m5 _).2 ⟨u, rfl⟩, mem_kb_iff_cong.2 fun W hW => congruence_mono (show (c : ℤ) ≤ c + 1 by omega)
    (mem_kb_iff_cong.1 (mem_congruenceSubgroup_of_sub_one_mem H.H (by omega) fun W hW => ?_) W hW)⟩
  have := hr' (c + 1) _ W hW (by convert (integral_iff_pow_smul_bounded H.H (c + r' + 1) _).1 ((key q').1 hq) W hW using 3; push_cast; ring)
  convert this using 1
  rw [← smul_mul_assoc, ← mul_smul_comm, ← sc, map_inv, inv_inv, ← mul_assoc (io X g).val, Units.mul_inv_cancel_right, Units.mul_inv_cancel_left]
  show η⁻¹.val * (μ u⁻¹.val * δ.val * MatrixTwistHom X (μ u)) - 1 = _
  rw [← e3, ← e1, ← m4, ← map_one μ, ← map_mul, ← map_mul, ← map_mul, ← map_sub]
  congr 1
  linear_combination u⁻¹.val * e7 + (1 + 1 ⊗ₜ algebraMap K E (t ^ (c + r' + 1)) * q') * u.inv_mul
end PadicSections.G.FunctionFieldLanglands.ConstantExtensionBaseChange
