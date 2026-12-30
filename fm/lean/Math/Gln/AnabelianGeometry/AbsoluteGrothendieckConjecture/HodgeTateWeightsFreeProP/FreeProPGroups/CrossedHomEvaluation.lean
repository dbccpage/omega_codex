import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.EvaluationHom
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.DenseSubgroup

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem continuous_evalPadicIntSeries_of_locallyConstant {X : Type} [TopologicalSpace X] {d : ℕ} (z : Fin d → ℂ_[p])
    (hz : ∀ k, ‖z k‖ < 1) (G : X → padicIntMvPowerSeries p d)
    (hG : ∀ k, IsLocallyConstant fun x => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (G x)) :
    Continuous fun x => evalPadicIntSeries p z (G x) := by
  obtain ⟨s, -, hs1, hs⟩ := exists_norm_evalPadicIntSeries_le_pow p z hz
  rw [Metric.continuous_iff']
  intro a ε hε
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε hs1
  filter_upwards [(hG k).eventually_eq a] with x hx
  rw [dist_eq_norm, ← seriesEvalRingHom_apply p z hz, ← seriesEvalRingHom_apply p z hz, ← map_sub,
    seriesEvalRingHom_apply]
  exact (hs k _ (Ideal.Quotient.eq.mp hx)).trans_lt hk

theorem crossedHom_eq_sum_mul_evalPadicIntSeries {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [CompactSpace F] [T2Space F] [TotallyDisconnectedSpace F] {x y : F} (hF : isFreeProPOnPair p F x y)
    {V : Subgroup F} (hV : IsOpen (V : Set F)) {d : ℕ} {g : Fin d → V} (hg : IsFreeProPBasis p V d g)
    (D : V → Fin d → padicIntMvPowerSeries p d) (θ : V →* padicIntMvPowerSeries p d)
    (hD : ∀ v w i, D (v * w) i = D v i + θ v * D w i)
    (hDg : ∀ j, D (g j) = Pi.single j 1) (hθg : ∀ j, θ (g j) = 1 + X j)
    (hDlc : ∀ k i, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (D v i))
    (hθlc : ∀ k, IsLocallyConstant fun v => Ideal.Quotient.mk (padicSeriesMaximalIdeal p d ^ k) (θ v))
    (ψ : V →* ℂ_[p]ˣ) (hψ : IsPPowerOrderChar p V ψ) (φ : V → ℂ_[p]) (hφ : φ ∈ crossedHomSubmodule p V ψ) (v : V) :
    φ v = ∑ i, φ (g i) * evalPadicIntSeries p (fun k => (ψ (g k) : ℂ_[p]) - 1) (D v i) := by
  set z : Fin d → ℂ_[p] := fun k => (ψ (g k) : ℂ_[p]) - 1 with hzdef
  obtain ⟨n, hn⟩ := hψ.2
  have hz : ∀ k, ‖z k‖ < 1 := fun k =>
    norm_sub_one_lt_one_of_pow_prime_pow_eq_one₃ p (n := n) (by rw [← Units.val_pow_eq_pow_val, hn, Units.val_one])
  have ev : ∀ f, evalPadicIntSeries p z f = seriesEvalRingHom p z hz f := fun f => rfl
  have hψc : Continuous fun v => (ψ v : ℂ_[p]) := Units.continuous_val.comp hψ.1.continuous
  have h1 : ∀ v, evalPadicIntSeries p z (θ v) = ψ v := by
    let K : Subgroup V :=
      { carrier := {v | evalPadicIntSeries p z (θ v) = ψ v}
        mul_mem' := fun {a b} (ha : evalPadicIntSeries p z (θ a) = ψ a) (hb : evalPadicIntSeries p z (θ b) = ψ b) => by
          show evalPadicIntSeries p z (θ (a * b)) = ψ (a * b)
          rw [map_mul, ev, map_mul, ← ev, ← ev, ha, hb, map_mul, Units.val_mul]
        one_mem' := by
          show evalPadicIntSeries p z (θ 1) = ψ 1
          rw [map_one, ev, map_one, map_one, Units.val_one]
        inv_mem' := fun {a} (ha : evalPadicIntSeries p z (θ a) = ψ a) => by
          show evalPadicIntSeries p z (θ a⁻¹) = ψ a⁻¹
          have e1 : evalPadicIntSeries p z (θ a) * evalPadicIntSeries p z (θ a⁻¹) = 1 := by
            rw [ev, ev, ← map_mul, ← map_mul θ, mul_inv_cancel, map_one, map_one]
          have e2 : (ψ a : ℂ_[p]) * ψ a⁻¹ = 1 := by
            rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
          rw [ha] at e1
          exact mul_left_cancel₀ (Units.ne_zero (ψ a)) (e1.trans e2.symm) }
    have hKc : IsClosed (K : Set V) := isClosed_eq (continuous_evalPadicIntSeries_of_locallyConstant p z hz _ hθlc) hψc
    refine fun v => mem_closed_subgroup_of_freeProPBasis_mem p hF hV hg K hKc (fun i => ?_) v
    show evalPadicIntSeries p z (θ (g i)) = ψ (g i)
    rw [hθg, ev, map_add, map_one, ← ev, evalPadicIntSeries_X]
    simp [hzdef]
  have hval : ∀ v w i, evalPadicIntSeries p z (D (v * w) i) =
      evalPadicIntSeries p z (D v i) + ψ v * evalPadicIntSeries p z (D w i) := by
    intro v w i
    rw [hD, ev, map_add, map_mul, ← ev, ← ev, ← ev, h1]
  set S : V → ℂ_[p] := fun v => ∑ i, φ (g i) * evalPadicIntSeries p z (D v i) with hSdef
  have hS : ∀ v w, S (v * w) = S v + ψ v * S w := by
    intro v w
    simp only [hSdef, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hval]; ring
  set δ : V → ℂ_[p] := fun v => φ v - S v with hδdef
  have hδ : ∀ v w, δ (v * w) = δ v + ψ v * δ w := by
    intro v w
    simp only [hδdef, hφ.2, hS]; ring
  have hδ1 : δ 1 = 0 := by
    have := hδ 1 1
    rw [mul_one, map_one, Units.val_one, one_mul] at this
    linear_combination -this
  let K' : Subgroup V :=
    { carrier := {v | δ v = 0}
      mul_mem' := fun {a b} (ha : δ a = 0) (hb : δ b = 0) => by
        show δ (a * b) = 0
        rw [hδ, ha, hb, mul_zero, add_zero]
      one_mem' := hδ1
      inv_mem' := fun {a} (ha : δ a = 0) => by
        show δ a⁻¹ = 0
        have := hδ a⁻¹ a
        rw [inv_mul_cancel, hδ1, ha, mul_zero, add_zero] at this
        exact this.symm }
  have hSc : Continuous S := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    exact continuous_evalPadicIntSeries_of_locallyConstant p z hz (fun v => D v i) fun k => hDlc k i
  have hKc : IsClosed (K' : Set V) := isClosed_eq (hφ.1.sub hSc) continuous_const
  have hv := mem_closed_subgroup_of_freeProPBasis_mem p hF hV hg K' hKc (fun j => ?_) v
  · exact sub_eq_zero.mp hv
  show φ (g j) - ∑ i, φ (g i) * evalPadicIntSeries p z (D (g j) i) = 0
  rw [hDg, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, ev, map_one, mul_one, sub_self]
  · intro i _ hij
    rw [Pi.single_eq_of_ne hij, ev, map_zero, mul_zero]
  · simp

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
