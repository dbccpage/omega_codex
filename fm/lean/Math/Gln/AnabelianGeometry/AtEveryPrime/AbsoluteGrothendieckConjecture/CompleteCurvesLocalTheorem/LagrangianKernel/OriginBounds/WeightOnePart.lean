import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.WeightOnePart
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.Jets

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} {L : Type} [NontriviallyNormedField L] [CharZero L]

theorem exists_bound_norm_beta_add_mul_gamma_atEveryPrime (D : PBAtEveryPrime p h) {φ : D.K →+* L} (hφ : ∀ a, ‖φ a‖ = ‖a‖) [IsUltrametricDist L] (t : L) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ξ, ‖φ (D.β ξ) + t * φ (D.γ ξ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (Set.finite_range fun i : Fin h =>
    ‖φ (D.β (Pi.single i 1)) + t * φ (D.γ (Pi.single i 1))‖).bddAbove
  refine ⟨|M|, abs_nonneg M, fun ξ => ?_⟩
  have e : φ (D.β ξ) + t * φ (D.γ ξ) = ∑ i, φ (D.io (GaussFieldAbelConverse.zc p (ξ i))) *
      (φ (D.β (Pi.single i 1)) + t * φ (D.γ (Pi.single i 1))) := by
    rw [D.β_lin ξ, D.γ_lin ξ]
    simp only [map_sum, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e, ← one_mul |M|]
  exact norm_sum_mul_le_mul _ _ _ zero_le_one (abs_nonneg M) (fun i _ => by rw [hφ, D.norm_embedding_padicInt]; exact PadicInt.norm_le_one _)
    fun i _ => (hM ⟨i, rfl⟩).trans (le_abs_self M)

theorem weight_one_part_norm_bound_atEveryPrime [CompleteSpace L] (D : ConstantClassModuloVectorDataAtEveryPrime p h R) (φ : D.K →+* L) (t : L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (om Δ : Fin h → Fin R → L) (a1 a2 : Fin R → L) (T : Matrix (Fin R) (Fin R) L),
      (om = fun i r => φ (padicIntToFieldAtEveryPrime D (∑ a ∈ D.S, D.nn r a * a i))) → (Δ = fun i r => φ (padicIntToFieldAtEveryPrime D (D.δ r i))) →
      (a1 = fun r => φ (co (D.cu r) 1 0)) → (a2 = fun r => φ (co (D.cu r) 0 1)) → T = (operatorMatrixAtOriginAtEveryPrime D).map φ →
      ∀ (E : Fin h → Fin R → Fin R → L) (w : Fin R → L) (η : ℝ), 0 ≤ η →
      (∀ i j x b c, ‖E i x b * om j c + E i b c * om j x + E i c x * om j b +
        (E j x b * om i c + E j b c * om i x + E j c x * om i b)‖ ≤ η) →
      (∀ i j b, ‖∑ x, (E i x b * Δ j x + E j x b * Δ i x)‖ ≤ η) →
      (∀ i j b, ‖∑ x, (E i b x * Δ j x + E j b x * Δ i x)‖ ≤ η) →
      (∀ x b, ‖w x * (a1 b + t * a2 b) - w b * (a1 x + t * a2 x) -
        ∑ i, (φ (D.β (Pi.single i 1)) + t * φ (D.γ (Pi.single i 1))) * E i x b‖ ≤ η) →
      (∀ i j, (T *ᵥ w - w) i * a2 j = (T *ᵥ w - w) j * a2 i) → ∀ r, ‖(T *ᵥ w) r‖ ≤ C * η := by
  obtain ⟨Lm, TB, l1, l2⟩ := D.lft
  obtain ⟨a0, e1, e2⟩ := co_cu_first_order_eigenvectors_atEveryPrime D
  obtain ⟨-, c1, c2⟩ := co_cu_first_order_eq_sum_atEveryPrime D
  obtain ⟨C, hC, hb⟩ := weightOnePart_le_defect (linearIndependent_map_sum_nn_mul_atEveryPrime D φ)
    (Δ := (Matrix.of fun (i : Fin h) (r : Fin R) => D.io (GaussFieldAbelConverse.zc p (D.δ r i))).map φ)
    (fun i j => by
      have := congrArg (fun z => φ (padicIntToFieldAtEveryPrime D z)) (D.form_alternating i j)
      simp only [map_zero, map_add, map_mul, map_sum (s := Finset.univ)] at this
      exact this)
    (θ := fun i => φ (D.β (Pi.single i 1)) + t * φ (D.γ (Pi.single i 1))) (a1 := fun r => φ (co (D.cu r) 1 0))
    (a2 := fun r => φ (co (D.cu r) 0 1)) (t := t)
    (fun h0 => a0 (funext fun r => (map_eq_zero φ).1 (congrFun h0 r)))
    (fun r => by
      rw [c1, c2, map_sum φ, map_sum φ, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [map_mul, map_mul]; ring)
    (T := (operatorMatrixAtOriginAtEveryPrime D).map φ) (Lm := Lm.map φ) (TB := TB.map φ)
    (by rw [← Matrix.map_mul, ← Matrix.map_mul]; exact congrArg (·.map φ) l1)
    (by rw [← Matrix.map_mul, ← Matrix.map_mul]; exact congrArg (·.map φ) l2)
    (funext fun r => (φ.map_mulVec _ _ r).symm.trans (by rw [e1]; exact map_zero φ))
    (funext fun r => (φ.map_mulVec _ _ r).symm.trans (by rw [e2]))
    (fun h0 => funext fun r => (congrArg φ (D.a12 (fun i => (map_eq_zero φ).1
      ((φ.map_mulVec _ (fun r => co (D.cu r) 1 0) i).trans (congrFun h0 i))) r)).trans (map_zero φ))
  refine ⟨C, hC, ?_⟩
  rintro _ _ _ _ _ rfl rfl rfl rfl rfl
  exact hb

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
