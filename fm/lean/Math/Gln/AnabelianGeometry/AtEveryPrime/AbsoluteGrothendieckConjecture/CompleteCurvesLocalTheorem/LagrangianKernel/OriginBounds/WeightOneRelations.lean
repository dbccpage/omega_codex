import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.WeightOneRelations
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.LineCoefficients
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.CompleteCurvesLocalTheorem.LagrangianKernel.OriginBounds.WeightOnePart

namespace AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
open AbsoluteGrothendieck.L0 AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.ConstantClassPlane AbsoluteGrothendieck.ConstantClassPlane.Line Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime] {h R m : ℕ} {L : Type} [NontriviallyNormedField L] [CharZero L]

theorem sum_wedge_cu_mul_br_sub_eq_zero_atEveryPrime (D : ConstantClassModuloVectorDataAtEveryPrime p h R) {v : Fin R → IteratedPowerSeries D.K} (hv : D.d v = 0) (b : Fin R) :
    ∑ x, (v x * D.cu b - v b * D.cu x) * ∑ l : Bool, kC (padicIntToFieldAtEveryPrime D (bif l then 1 else -1)) *
      D.br (bif l then D.δ x else 0) = 0 := by
  have h1 : ∑ r, v r * (D.br (D.δ r) - 1) = 0 := hv
  have h2 : ∑ r, D.cu r * (D.br (D.δ r) - 1) = 0 := D.classVectorDerivEqZero
  have h3 : (∑ r, v r * (D.br (D.δ r) - 1)) * D.cu b - v b * ∑ r, D.cu r * (D.br (D.δ r) - 1) = 0 := by
    rw [h1, h2]; simp
  rw [← h3, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Fintype.sum_bool, cond_true, cond_false, map_neg, map_one, D.bracket_zero₂]
  ring

theorem norm_weight_one_value_le_div_radius_atEveryPrime [IsUltrametricDist L] [CompleteSpace L] (D : ConstantClassModuloVectorDataAtEveryPrime p h R) {φ : D.K →+* L} (hφ : ∀ a, ‖φ a‖ = ‖a‖)
    (t : L) : ∃ C0 : ℝ, 0 ≤ C0 ∧ ∀ (n : ℕ) (Ξ : Finset (Fin h → ℤ_[p])), D.IsLevelTransversal n Ξ → ∀ (e : Fin m → Fin R → IteratedPowerSeries D.K)
      (f : Fin m → Fin (R * R) → (Fin h → ℤ_[p]) → IteratedPowerSeries D.K) (G : Fin m → PowerSeries L) (b : ℝ), 0 ≤ b →
      (∀ k, IsPlaneEigenvectorModulo D.T D.cu D.x (e k) ∧ D.d (e k) = 0) → (∀ k q, D.IsLevelDecomposition₂ n D.F (wg D.cu (e k) q) Ξ (f k q)) →
      (∀ q, ∀ ξ ∈ Ξ, ∀ i, ‖PowerSeries.coeff i (∑ k, G k * restrictToLine₂ φ t (f k q ξ))‖ * D.r n ^ i ≤ b) →
      ∀ r, ‖∑ k, φ (∑ r', co (D.T r r') 0 0 * co (e k r') 0 0) * PowerSeries.constantCoeff (G k)‖ ≤ C0 / D.r n * b := by
  classical
  obtain ⟨C, hC, hb⟩ := weight_one_part_norm_bound_atEveryPrime D φ t
  obtain ⟨ω, hω, hm⟩ := norm_lineCoefficient_relation_le_atEveryPrime (m := m) D hφ
  obtain ⟨c0, -, -⟩ := co_cu_first_order_eq_sum_atEveryPrime D
  refine ⟨C * (ω + 1), by positivity, fun n Ξ hΞ e f G b hb0 he hf hu r => ?_⟩
  have hr := D.r_pos n
  let c : Fin R → Fin R → (Fin h → ℤ_[p]) → L := fun x y ξ =>
    ∑ k, PowerSeries.constantCoeff (G k) * φ (co (f k (finProdFinEquiv (x, y)) ξ) 0 0)
  have hc : ∀ x y, ∀ ξ ∈ Ξ, ‖c x y ξ‖ ≤ b := fun x y ξ hξ => by
    have := hu (finProdFinEquiv (x, y)) ξ hξ 0
    rwa [pow_zero, mul_one, coeff_zero_sum_mul_restrictToLine] at this
  have hle : ω / D.r n * b ≤ (ω + 1) / D.r n * b := by gcongr; linarith
  have hw0 : ∀ k q, co (wg D.cu (e k) q) 0 0 = 0 := fun k q => (co_wedge_first_order c0 _ q).1
  let w : Fin R → L := fun r => ∑ k, PowerSeries.constantCoeff (G k) * φ (co (e k r) 0 0)
  have hT : ∀ r, ((operatorMatrixAtOriginAtEveryPrime D).map φ *ᵥ w) r =
      ∑ k, PowerSeries.constantCoeff (G k) * φ ((operatorMatrixAtOriginAtEveryPrime D *ᵥ fun r => co (e k r) 0 0) r) := fun r => by
    simp only [w, Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => by ring
  have h1 := hb _ _ _ _ _ rfl rfl rfl rfl rfl (fun i x y => ∑ ξ ∈ Ξ, c x y ξ * φ (padicIntToFieldAtEveryPrime D (ξ i))) w
    ((ω + 1) / D.r n * b) (by positivity)
    (fun i j x y z => by
      have h2 := hm n Ξ hΞ (Fin 3) _ Finset.univ D.S (fun s => D.nn (![z, x, y] s)) (fun _ l => l)
        (fun k s => wg D.cu (e k) (finProdFinEquiv (![x, y, z] s, ![y, z, x] s)))
        (fun k s => f k (finProdFinEquiv (![x, y, z] s, ![y, z, x] s))) _ (fun s => c (![x, y, z] s) (![y, z, x] s))
        b hb0 (fun k s => hf k _) (fun k s => hw0 k _) (fun s => D.nn_0 _)
        (fun k => by
          have hcu : ∀ r, ∑ a ∈ D.S, kC (padicIntToFieldAtEveryPrime D (D.nn r a)) * D.br a = D.cu r := fun r => (D.classVectorEqSum r).symm
          simp only [hcu, wedge_finProdFinEquiv₂, Fin.sum_univ_three]
          simp
          ring)
        (fun s ξ => rfl) (fun s => hc _ _) i j
      refine le_trans (le_of_eq (congrArg norm ?_)) (h2.trans hle)
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring)
    (fun i j y => by
      have h2 := hm n Ξ hΞ (Fin R) Bool Finset.univ Finset.univ (fun _ l => bif l then 1 else -1)
        (fun x l => bif l then D.δ x else 0) (fun k x => wg D.cu (e k) (finProdFinEquiv (x, y)))
        (fun k x => f k (finProdFinEquiv (x, y))) _ (fun x => c x y) b hb0 (fun k s => hf k _) (fun k s => hw0 k _)
        (fun s => by simp) (fun k => by simp only [wedge_finProdFinEquiv₂]; exact sum_wedge_cu_mul_br_sub_eq_zero_atEveryPrime D (he k).2 y)
        (fun s ξ => rfl) (fun s => hc _ _) i j
      refine le_trans (le_of_eq (congrArg norm ?_)) (h2.trans hle)
      simp)
    (fun i j y => by
      have h2 := hm n Ξ hΞ (Fin R) Bool Finset.univ Finset.univ (fun _ l => bif l then 1 else -1)
        (fun x l => bif l then D.δ x else 0) (fun k x => wg D.cu (e k) (finProdFinEquiv (y, x)))
        (fun k x => f k (finProdFinEquiv (y, x))) _ (fun x => c y x) b hb0 (fun k s => hf k _) (fun k s => hw0 k _)
        (fun s => by simp) (fun k => by
          rw [← neg_eq_zero, ← sum_wedge_cu_mul_br_sub_eq_zero_atEveryPrime D (he k).2 y, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun x _ => by rw [wedge_finProdFinEquiv₂]; ring)
        (fun s ξ => rfl) (fun s => hc _ _) i j
      refine le_trans (le_of_eq (congrArg norm ?_)) (h2.trans hle)
      simp)
    (fun x y => by
      have h2 := (coeff_expansion_sum_restrictToLine_atEveryPrime D.toPBAtEveryPrime φ t (fun k => hf k (finProdFinEquiv (x, y))) G).1
      simp only [coeff_zero_sum_mul_restrictToLine, Finset.sum_add_distrib] at h2
      have h3 : PowerSeries.coeff 1 (∑ k, G k * restrictToLine₂ φ t (wg D.cu (e k) (finProdFinEquiv (x, y)))) =
          w x * (φ (co (D.cu y) 1 0) + t * φ (co (D.cu y) 0 1)) -
            w y * (φ (co (D.cu x) 1 0) + t * φ (co (D.cu x) 0 1)) := by
        simp only [w, map_sum, powerSeries_coeff_one_mul, coeff_zero_restrictToLine, coeff_one_restrictToLine, co_wedge_first_order c0, map_zero, mul_zero, add_zero,
          Finset.sum_mul, ← Finset.sum_sub_distrib, PowerSeries.coeff_zero_eq_constantCoeff_apply (G _)]
        exact Finset.sum_congr rfl fun k _ => by simp only [wedge_finProdFinEquiv₂, map_sub, map_mul]; ring
      have h4 : ∑ i, (φ (D.β (Pi.single i 1)) + t * φ (D.γ (Pi.single i 1))) *
          ∑ ξ ∈ Ξ, c x y ξ * φ (padicIntToFieldAtEveryPrime D (ξ i)) = ∑ ξ ∈ Ξ, (φ (D.β ξ) + t * φ (D.γ ξ)) * c x y ξ := by
        simp only [Finset.mul_sum (s := Ξ)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ξ _ => ?_
        rw [D.β_lin ξ, D.γ_lin ξ, map_sum, map_sum, Finset.mul_sum (a := t), ← Finset.sum_add_distrib, Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by simp only [map_mul, padicIntToFieldAtEveryPrime, RingHom.comp_apply]; ring
      rw [← h3, h4, h2, add_sub_cancel_right]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) fun ξ hξ => ?_
      have h5 := hu (finProdFinEquiv (x, y)) ξ hξ 1
      rw [pow_one, ← le_div_iff₀ hr] at h5
      refine h5.trans ?_
      rw [div_mul_eq_mul_div]
      gcongr
      nlinarith)
    (fun i j => by
      simp only [Pi.sub_apply, hT, w, ← Finset.sum_sub_distrib, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 := congrArg φ (wedge_eq_zero_iff.1 (wedge_first_order_co_origin_eq_zero c0 (he k).1).2 i j)
      simp only [Pi.sub_apply, map_mul, map_sub] at h2
      rw [← mul_sub, ← mul_sub, mul_assoc, mul_assoc]
      exact congrArg _ h2) r
  rw [hT] at h1
  refine le_trans (le_of_eq (congrArg norm (Finset.sum_congr rfl fun k _ => mul_comm _ _))) (h1.trans (le_of_eq ?_))
  ring

end

end AbsoluteGrothendieck.CompleteCurveLocalTheorem₂.LagrangianKernel
