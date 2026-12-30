import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SecondMomentCircles.SupportOnEigenvectors.PresentationsHeisenberg

namespace AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
open AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SecondMomentDistributions.MM
noncomputable section
variable (p : ℕ) [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F]

theorem tw_lift (V : Subgroup F) (hS : Surf p V) (f : F → ℤ_[p]) (hf : Continuous f) (h1 : f 1 = 0) (m : ℕ)
    (hadd : ∀ u ∈ V, ∀ v ∈ V, (p : ℤ_[p]) ^ m ∣ f (u * v) - f u - f v) :
    ∃ lam : F → ℤ_[p], IsHom p V lam ∧ ∀ u ∈ V, ‖f u - lam u‖ ≤ (p : ℝ) ^ (-(m : ℤ)) := by
  obtain ⟨g, a, b, hS⟩ := hS
  have hG := gen_of_surf p hS
  obtain ⟨lam, hlam, he⟩ := exists_isHom_of_isAbelianPPowerBasis p hG (fun i => f (Sum.elim a b i : V))
  let t : V →* Multiplicative (ZMod (p ^ m)) :=
    { toFun := fun y => Multiplicative.ofAdd (PadicInt.toZModPow m (f y))
      map_one' := by simp [h1]
      map_mul' := fun y z => by
        have e : PadicInt.toZModPow m (f (y * z) - f y - f z) = 0 := by
          rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
          exact hadd y y.2 z z.2
        rw [map_sub, map_sub] at e
        rw [← ofAdd_add, Subgroup.coe_mul]
        congr 1
        linear_combination e }
  have ht : IsLocallyConstant t := by
    show IsLocallyConstant (fun y : V => Multiplicative.ofAdd (PadicInt.toZModPow m (f y)))
    exact ((isLocallyConstant_toZModPow₄ p m).comp_continuous (hf.comp continuous_subtype_val)).comp
      Multiplicative.ofAdd
  have e : t = homReductionModPow p hlam m := zmodHom_ext_of_isAbelianPPowerBasis p hG ht (red_lc p hlam m) fun i => by
    rw [homReductionModPow_apply, he i]; rfl
  refine ⟨lam, hlam, fun u hu => ?_⟩
  rw [← toZModPow_eq_zero_iff_norm_le, map_sub, sub_eq_zero]
  have e1 := DFunLike.congr_fun e ⟨u, hu⟩
  rw [homReductionModPow_apply] at e1
  exact Multiplicative.ofAdd.injective e1

end
end AbsoluteGrothendieck.CharacterOnH2FromWeights.WeightOneNotAlone
