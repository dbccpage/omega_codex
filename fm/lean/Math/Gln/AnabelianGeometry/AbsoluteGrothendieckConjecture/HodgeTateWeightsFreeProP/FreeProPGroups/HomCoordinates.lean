import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeightsFreeProP.FreeProPGroups.UniversalCrossedHom

namespace AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices

open AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.MultivariableSenOperator.MultiplicativeLeafOperator AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {d : ℕ}

theorem isLocallyConstant_toZModPow₃ (k : ℕ) : IsLocallyConstant (PadicInt.toZModPow (p := p) k) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  refine ⟨Metric.ball x ((p : ℝ) ^ (-(k : ℤ))), Metric.isOpen_ball,
    Metric.mem_ball_self (zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _), fun y hy => ?_⟩
  rw [toZModPow_eq_iff_pow_dvd_sub₂, ← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow]
  rw [Metric.mem_ball, dist_eq_norm] at hy
  exact hy.le

def galoisSubstRingHom (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]) (σ : padicInertiaSubgroup p) :
    padicIntMvPowerSeries p d →+* padicIntMvPowerSeries p d :=
  (substAlgHom (R := ℤ_[p]) (galoisSubstSeries_hasSubst a σ)).toRingHom

theorem galoisSubstRingHom_apply (a : padicInertiaSubgroup p → Matrix (Fin d) (Fin d) ℤ_[p]) (σ : padicInertiaSubgroup p)
    (f : padicIntMvPowerSeries p d) : galoisSubstRingHom a σ f = galoisSubst p a σ f := by
  rw [galoisSubst_ringHom]; rfl

theorem binomialPower_zero (j : Fin d) : onePlusXPadicPow p j 0 = 1 := by
  have := binomialPower_natCast p j 0
  simpa using this

theorem binomialPower_sum (j : Fin d) {ι : Type} (s : Finset ι) (c : ι → ℤ_[p]) :
    onePlusXPadicPow p j (∑ i ∈ s, c i) = ∏ i ∈ s, onePlusXPadicPow p j (c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [binomialPower_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, binomialPower_add, ih]

variable {F : Type} [Group F] [TopologicalSpace F] {V : Subgroup F} {g : Fin d → V}

theorem padicFoxDerivative_one (hg : IsFreeProPBasis p V d g) : padicFoxDerivative hg 1 = 0 := by
  funext i
  have h := padicFoxDerivative_crossed hg 1 1 i
  rw [mul_one, map_one, one_mul] at h
  exact add_eq_left.mp h.symm

theorem abelianizationModPow_one (hg : IsFreeProPBasis p V d g) (k : ℕ) : abelianizationModPow hg k 1 = 0 := by
  have h := abelianizationModPow_mul hg k 1 1
  rw [mul_one] at h
  exact add_eq_left.mp h.symm

theorem hom_eq_sum_mul_padicAbelianization (hg : IsFreeProPBasis p V d g) (f : V → ℤ_[p])
    (hadd : ∀ v w, f (v * w) = f v + f w)
    (hlc : ∀ k, IsLocallyConstant fun v => PadicInt.toZModPow k (f v)) (v : V) :
    f v = ∑ j, f (g j) * padicAbelianization hg v j := by
  have h1 : f 1 = 0 := by
    have := hadd 1 1
    rw [mul_one] at this
    exact add_eq_left.mp this.symm
  refine PadicInt.ext_of_toZModPow.mp fun k => ?_
  haveI : Finite (Multiplicative (ZMod (p ^ k))) := inferInstanceAs (Finite (ZMod (p ^ k)))
  have hP : IsPGroup p (Multiplicative (ZMod (p ^ k))) :=
    IsPGroup.of_card (n := k) (show Nat.card (ZMod (p ^ k)) = p ^ k from Nat.card_zmod _)
  let F1 : V →* Multiplicative (ZMod (p ^ k)) :=
    { toFun := fun v => Multiplicative.ofAdd (PadicInt.toZModPow k (f v))
      map_one' := by simp [h1]
      map_mul' := fun v w => by simp [hadd] }
  let F2 : V →* Multiplicative (ZMod (p ^ k)) :=
    { toFun := fun v => Multiplicative.ofAdd
        (∑ j, PadicInt.toZModPow k (f (g j)) * abelianizationModPow hg k v j)
      map_one' := by simp [abelianizationModPow_one]
      map_mul' := fun v w => by
        simp [abelianizationModPow_mul, mul_add, Finset.sum_add_distrib] }
  have e : F1 = F2 := by
    refine locallyConstant_hom_ext_of_isPGroup hg hP ?_ ?_ fun i => ?_
    · exact (hlc k).comp Multiplicative.ofAdd
    · exact (abelianizationModPow_lc hg k).comp
        fun c => Multiplicative.ofAdd (∑ j, PadicInt.toZModPow k (f (g j)) * c j)
    · show Multiplicative.ofAdd (PadicInt.toZModPow k (f (g i))) =
        Multiplicative.ofAdd (∑ j, PadicInt.toZModPow k (f (g j)) * abelianizationModPow hg k (g i) j)
      rw [abelianizationModPow_gen]
      simp [Pi.single_apply]
  have := DFunLike.congr_fun e v
  change Multiplicative.ofAdd (PadicInt.toZModPow k (f v)) =
    Multiplicative.ofAdd (∑ j, PadicInt.toZModPow k (f (g j)) * abelianizationModPow hg k v j) at this
  rw [Multiplicative.ofAdd.injective this, map_sum]
  simp only [map_mul, padicAbelianization_spec]

end

end AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices
