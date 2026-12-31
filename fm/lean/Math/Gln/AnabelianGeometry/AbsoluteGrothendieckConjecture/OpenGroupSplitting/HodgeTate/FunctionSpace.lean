import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.HodgeTate.HomomorphismLinearity
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.WeightVectors
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.FoxCalculus.ActionMatrixDefs

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions AbsoluteGrothendieck.SenSplittingMarkedGroup AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate AbsoluteGrothendieck.SenSplittingMarkedGroup.OpenGroupFoxCalculus

noncomputable section

variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)}
  {ρ : H0 →* MulAut F} {V : Subgroup F} {h : ℕ} {act : OpenInertiaAction p h} {ab : F → Fin h → ℤ_[p]}

variable (p V ab) in
def ht_L : (Fin h → ℂ_[p]) →ₗ[ℂ_[p]] (V → ℂ_[p]) where
  toFun l := fun v => ∑ k, l k * (rankOneBaseCp p).ι (ab (v : F) k)
  map_add' l l' := by funext v; simp [add_mul, Finset.sum_add_distrib]
  map_smul' c l := by funext v; simp [Finset.mul_sum, mul_assoc]

theorem ht_L_apply (l : Fin h → ℂ_[p]) (v : V) :
    ht_L p V ab l v = ∑ k, l k * (rankOneBaseCp p).ι (ab (v : F) k) := rfl

theorem ht_sum_single (l : Fin h → ℂ_[p]) (j : Fin h) :
    ∑ k, l k * (rankOneBaseCp p).ι ((Pi.single j (1 : ℤ_[p]) : Fin h → ℤ_[p]) k) = l j := by
  rw [Finset.sum_eq_single j (fun k _ hk => by rw [Pi.single_eq_of_ne hk, map_zero, mul_zero])
    (by simp)]
  simp

theorem ht_L_inj (hon : ∀ a, ∃ v ∈ V, ab v = a) : Function.Injective (ht_L p V ab) := by
  intro l l' hll
  funext j
  obtain ⟨v, hv, hab⟩ := hon (Pi.single j 1)
  have := congrFun hll ⟨v, hv⟩
  rw [ht_L_apply, ht_L_apply] at this
  simp only [hab, ht_sum_single] at this
  exact this

theorem ht_L_hom (hab : ∀ i : Fin h, AbsoluteGrothendieck.SecondMomentDistributions.IsHom p V fun y => ab y i) (l : Fin h → ℂ_[p]) :
    isContinuousHomToCp p V (ht_L p V ab l) := by
  refine ⟨?_, fun u v => ?_⟩
  · change Continuous fun v : V => ∑ k, l k * (rankOneBaseCp p).ι (ab (v : F) k)
    exact continuous_finset_sum _ fun k _ => continuous_const.mul
      ((rankOneBaseCp p).ι_cont.comp (hab k).1.restrict)
  simp only [ht_L_apply, Subgroup.coe_mul, ht_ab_mul hab u.2 v.2, Pi.add_apply, map_add, mul_add,
    Finset.sum_add_distrib]

theorem ht_E_le (hP : Pair p ρ V act ab)
    (hsp : ∀ φ : V → ℂ_[p], isContinuousHomToCp p V φ → φ ∈ Submodule.span ℂ_[p]
      {ψ : V → ℂ_[p] | isCyclotomicEigenHom p ρ V act.G 0 ψ ∨ isCyclotomicEigenHom p ρ V act.G 1 ψ}) :
    LinearMap.range (ht_L p V ab) ≤ WeightFunctionSpan p (acW p ρ V) act.G {0, 1} := by
  rintro f ⟨l, rfl⟩
  refine Submodule.span_mono ?_ (hsp _ (ht_L_hom hP.2.2.1 l))
  rintro ψ (hψ | hψ)
  · exact ⟨0, by simp, weightVector_of_eigenvector p ρ hP.1 hP.2.1 hψ⟩
  · exact ⟨1, by simp, weightVector_of_eigenvector p ρ hP.1 hP.2.1 hψ⟩

theorem ht_fix (σ : padicInertiaSubgroup p) (x : ℤ_[p]) : σ • (rankOneBaseCp p).ι x = (rankOneBaseCp p).ι x :=
  AbsoluteGrothendieck.LeafBundles.LeafBundleExample.ι_fix (rankOneBaseCp p) σ x

theorem ht_E_stab (hP : Pair p ρ V act ab) : ∀ σ ∈ act.G, ∀ f ∈ LinearMap.range (ht_L p V ab),
    (fun y : V => σ⁻¹ • f (acW p ρ V σ y)) ∈ LinearMap.range (ht_L p V ab) := by
  rintro σ hσ f ⟨l, rfl⟩
  refine ⟨fun i => ∑ k, (σ⁻¹ • l k) * (rankOneBaseCp p).ι (openActionMatrixEntry p act σ i k), ?_⟩
  funext y
  have hm : ρ ⟨σ, hP.1 hσ⟩ (y : F) ∈ V := (hP.2.1 ⟨σ, hP.1 hσ⟩ hσ y).2 y.2
  rw [restrictedAction_eq_of_mem p ρ (hP.1 hσ) y hm]
  simp only [ht_L_apply, abelianCoords_action_eq_sum hP ⟨σ, hP.1 hσ⟩ hσ y.2]
  simp only [cl_smul_sum, cl_smul_mul, ht_fix, map_sum, map_mul, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.HodgeTateAction
