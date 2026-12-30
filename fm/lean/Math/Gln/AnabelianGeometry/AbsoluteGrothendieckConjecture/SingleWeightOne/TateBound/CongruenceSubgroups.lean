import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SingleWeightOne.TateBound.IntermediateStatements

namespace AbsoluteGrothendieck.MultivariableSenOperator.TA

open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal Filter Topology

noncomputable section

variable {p : ℕ} [Fact p.Prime]

def cyclotomicCongrSubgroup (m : ℕ) : Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | cyclotomicCongrOne p m σ}
  one_mem' := by
    show ‖((inertiaCyclotomicChar p 1 : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ _
    rw [map_one, Units.val_one, sub_self, norm_zero]; positivity
  mul_mem' := by
    intro σ τ hσ hτ
    show ‖((inertiaCyclotomicChar p (σ * τ) : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ _
    have e : ((inertiaCyclotomicChar p (σ * τ) : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
        (((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1) * ((inertiaCyclotomicChar p τ : ℤ_[p]ˣ) : ℤ_[p]) +
        (((inertiaCyclotomicChar p τ : ℤ_[p]ˣ) : ℤ_[p]) - 1) := by
      rw [map_mul, Units.val_mul]; ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ hτ)
    rw [norm_mul, PadicInt.norm_units, mul_one]; exact hσ
  inv_mem' := by
    intro σ hσ
    show ‖((inertiaCyclotomicChar p σ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1‖ ≤ _
    have e : ((inertiaCyclotomicChar p σ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) - 1 =
        -((((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) - 1) * ((inertiaCyclotomicChar p σ⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) := by
      have h1 : ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p]) * ((inertiaCyclotomicChar p σ⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) = 1 := by
        rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
      linear_combination h1
    rw [e, norm_neg, norm_mul, PadicInt.norm_units, mul_one]; exact hσ

theorem mem_clS {m : ℕ} {σ : padicInertiaSubgroup p} : σ ∈ cyclotomicCongrSubgroup m ↔ cyclotomicCongrOne p m σ := Iff.rfl

theorem cyclotomicCongrSubgroup_open (m : ℕ) : IsOpen (cyclotomicCongrSubgroup (p := p) m : Set (padicInertiaSubgroup p)) := by
  have e : (cyclotomicCongrSubgroup (p := p) m : Set (padicInertiaSubgroup p)) =
      (fun σ : padicInertiaSubgroup p => ((inertiaCyclotomicChar p σ : ℤ_[p]ˣ) : ℤ_[p])) ⁻¹'
        Metric.closedBall 1 ((p : ℝ) ^ (-(m : ℤ))) := by
    ext σ
    simp only [SetLike.mem_coe, mem_clS, cyclotomicCongrOne, Set.mem_preimage, Metric.mem_closedBall,
      dist_eq_norm]
  rw [e]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  exact (IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp0 _).ne').preimage (inertiaCyclotomicChar_cont (p := p))

theorem linearMap_apply_eq_sum_mul_single {r : ℕ} (f : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p]))
    (v : Fin r → ℤ_[p]) (i : Fin r) :
    f v i = ∑ j, v j * f (Pi.single j 1) i := by
  have hs : ∀ j : Fin r, (fun k => if j = k then (1 : ℤ_[p]) else 0) = Pi.single j 1 := by
    intro j; funext k; simp [Pi.single_apply, eq_comm]
  conv_lhs => rw [pi_eq_sum_univ v]
  simp only [hs, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem norm_linearMap_apply_le_zpow_neg {r : ℕ} (f : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p]))
    (ν : ℕ) (w : Fin r → ℤ_[p]) (hw : ∀ j, ‖w j‖ ≤ (p : ℝ) ^ (-(ν : ℤ))) (i : Fin r) :
    ‖f w i‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) := by
  rw [linearMap_apply_eq_sum_mul_single]
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_pos hp0 _).le fun j _ => ?_
  rw [norm_mul]
  calc ‖w j‖ * ‖f (Pi.single j 1) i‖ ≤ (p : ℝ) ^ (-(ν : ℤ)) * 1 :=
        mul_le_mul (hw j) (PadicInt.norm_le_one _) (norm_nonneg _) (zpow_pos hp0 _).le
    _ = _ := mul_one _

section Rho

variable {H : Subgroup (padicInertiaSubgroup p)} {r : ℕ} (ρ : H →* ((Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p])))

def repCongrSubgroup (ν : ℕ) : Subgroup (padicInertiaSubgroup p) where
  carrier := {σ | repCongrOne p ρ ν σ}
  one_mem' := ⟨H.one_mem, fun v i => by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    have e : ρ ⟨1, H.one_mem⟩ = 1 := map_one ρ
    rw [e]
    simp only [LinearEquiv.coe_one, id_eq, sub_self, Pi.zero_apply, norm_zero]
    exact (zpow_pos hp0 _).le⟩
  mul_mem' := by
    rintro σ τ ⟨hσ, h1⟩ ⟨hτ, h2⟩
    refine ⟨H.mul_mem hσ hτ, fun v i => ?_⟩
    have e : ρ ⟨σ * τ, H.mul_mem hσ hτ⟩ = ρ ⟨σ, hσ⟩ * ρ ⟨τ, hτ⟩ := by
      rw [← map_mul]; rfl
    rw [e, LinearEquiv.mul_apply]
    have e2 : (ρ ⟨σ, hσ⟩) ((ρ ⟨τ, hτ⟩) v) - v =
        (ρ ⟨σ, hσ⟩) ((ρ ⟨τ, hτ⟩) v - v) + ((ρ ⟨σ, hσ⟩) v - v) := by
      rw [map_sub]; abel
    rw [e2, Pi.add_apply]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ (h1 v i))
    exact norm_linearMap_apply_le_zpow_neg (ρ ⟨σ, hσ⟩).toLinearMap ν _ (h2 v) i
  inv_mem' := by
    rintro σ ⟨hσ, h1⟩
    refine ⟨H.inv_mem hσ, fun v i => ?_⟩
    have e : ρ ⟨σ⁻¹, H.inv_mem hσ⟩ = (ρ ⟨σ, hσ⟩)⁻¹ := by
      rw [← map_inv]; rfl
    rw [e]
    set g := ρ ⟨σ, hσ⟩
    have e2 : g⁻¹ v - v = g⁻¹ (-(g v - v)) := by
      rw [map_neg, map_sub]
      have : g⁻¹ (g v) = v := by
        show (g⁻¹ * g) v = v
        rw [inv_mul_cancel]; rfl
      rw [this]; abel
    rw [e2]
    exact norm_linearMap_apply_le_zpow_neg (g⁻¹ : (Fin r → ℤ_[p]) ≃ₗ[ℤ_[p]] (Fin r → ℤ_[p])).toLinearMap ν _
      (fun j => by rw [Pi.neg_apply, norm_neg]; exact h1 v j) i

theorem mem_rlS {ν : ℕ} {σ : padicInertiaSubgroup p} : σ ∈ repCongrSubgroup ρ ν ↔ repCongrOne p ρ ν σ := Iff.rfl

theorem repCongrSubgroup_open (hH : IsOpen (H : Set (padicInertiaSubgroup p))) (hρ : ∀ v, Continuous fun σ : H => ρ σ v)
    (ν : ℕ) : IsOpen (repCongrSubgroup ρ ν : Set (padicInertiaSubgroup p)) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set U : Set H := {x | ∀ j i, ‖((ρ x (Pi.single j (1 : ℤ_[p])) - Pi.single j 1 : Fin r → ℤ_[p]) i)‖ ≤ (p : ℝ) ^ (-(ν : ℤ))}
  have hU : IsOpen U := by
    have e : U = ⋂ j, ⋂ i, (fun x : H => ((ρ x (Pi.single j (1 : ℤ_[p])) - Pi.single j 1 : Fin r → ℤ_[p]) i)) ⁻¹'
        Metric.closedBall 0 ((p : ℝ) ^ (-(ν : ℤ))) := by
      ext x
      simp only [Set.mem_iInter, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right]
      rfl
    rw [e]
    refine isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun i => ?_
    exact (IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp0 _).ne').preimage
      ((continuous_apply i).comp ((hρ _).sub continuous_const))
  have hU1 : (1 : H) ∈ U := by
    intro j i
    rw [map_one]
    simp only [LinearEquiv.coe_one, id_eq, sub_self, Pi.zero_apply, norm_zero]
    exact (zpow_pos hp0 _).le
  have hsub : Subtype.val '' U ⊆ (repCongrSubgroup ρ ν : Set (padicInertiaSubgroup p)) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨x.2, fun v i => ?_⟩
    have e : (ρ ⟨(x : padicInertiaSubgroup p), x.2⟩) v - v =
        ((ρ x).toLinearMap - LinearMap.id : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p])) v := rfl
    rw [e, linearMap_apply_eq_sum_mul_single]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (zpow_pos hp0 _).le fun j _ => ?_
    rw [norm_mul]
    calc ‖v j‖ * ‖((ρ x).toLinearMap - LinearMap.id : (Fin r → ℤ_[p]) →ₗ[ℤ_[p]] (Fin r → ℤ_[p])) (Pi.single j 1) i‖
        ≤ 1 * (p : ℝ) ^ (-(ν : ℤ)) :=
          mul_le_mul (PadicInt.norm_le_one _) (hx j i) (norm_nonneg _) zero_le_one
      _ = _ := one_mul _
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  exact Filter.mem_of_superset ((hH.isOpenMap_subtype_val U hU).mem_nhds ⟨1, hU1, rfl⟩) hsub

end Rho

end

end AbsoluteGrothendieck.MultivariableSenOperator.TA
