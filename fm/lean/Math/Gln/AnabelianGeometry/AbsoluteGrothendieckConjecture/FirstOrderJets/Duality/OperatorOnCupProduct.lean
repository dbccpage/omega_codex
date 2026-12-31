import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FirstOrderJets.Duality.LeibnizRule
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ClosedSurfaceGroups.ModuleJets.SenOperator

namespace AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Arch AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.MagnusFoxCusps
  AbsoluteGrothendieck.MagnusFoxCusps.Top AbsoluteGrothendieck.TruncatedMagnusSeries AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions Filter Topology
noncomputable section
variable {p : ℕ} [Fact p.Prime] {F : Type} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
  {W : Submodule ℂ_[p] (F → ℂ_[p])}
  {H0 : Subgroup (padicInertiaSubgroup p)} {ρ : H0 →* MulAut F} {T : Module.End ℂ_[p] (F → ℂ_[p])}
  (p2 : p ≠ 2) (hT : IsSen p (ac p ρ) T)
include p2 hT

theorem operator_cupProduct_mul [ClosedNormalSubgroupData F] (hW : IsStableFunctionSpace p T W) (hE : ∀ f ∈ DifferencesInSpace p W, f ∈ Fn p (ac p ρ)) (hWF : ∀ m ∈ W, m ∈ Fn p (ac p ρ))
    {Φ : W →ₗ[ℂ_[p]] (F → ℂ_[p])} (hΦ : ∀ m, Φ m ∈ DifferencesInSpace p W) {f h : F → ℂ_[p]} (hf : f ∈ DifferencesInSpace p W)
    (hh : coboundaryEqCupProduct Φ f h) (hhF : h ∈ Fn p (ac p ρ)) (y z : F) (m m' : W) (hm : (m : F → ℂ_[p]) = inverseDifference f y)
    (hm' : (m' : F → ℂ_[p]) = inverseDifference (T f) y) :
    T h (y * z) = T h y + T h z + adT T W hW.st Φ m z + Φ m' z := by
  have := hW.fin
  obtain ⟨A, hA⟩ := (Top.senFunctions_innerNilpotentAlgebraStep_holds p p2 F _ T hT).1
  let b := Module.finBasis ℂ_[p] W
  let a : Fin (Module.finrank ℂ_[p] W) → F → ℂ_[p] := fun i y => b.coord i ⟨inverseDifference f y, inverseDifference_mem hW hf y⟩
  have ha : ∀ i, a i ∈ Fn p (ac p ρ) := fun i => coord_inverseDifference_finite p2 hT hW hE hf (b.coord i)
  have hc : ∀ y, (⟨inverseDifference f y, inverseDifference_mem hW hf y⟩ : W) = ∑ i, a i y • b i := fun y => (b.sum_repr _).symm
  obtain ⟨hi1, hi2⟩ := comp_inv_mem_and_operator_comm p2 hT (hE f hf)
  have e1 : m' = ∑ i, (T (a i) y • b i + a i y • T.restrict hW.st (b i)) := by
    refine Subtype.ext (funext fun w => ?_)
    have := operator_leibniz_on_square p2 hT ha (fun i => hWF _ (b i).2) hi1 (hA.le A.zero_mem) hi1 (fun u v => by
      have := congrFun (congrArg Subtype.val (hc u)) v
      simpa [inverseDifference, Finset.sum_apply] using this) y w
    rw [hi2, map_zero] at this
    rw [hm']
    simpa [inverseDifference, Finset.sum_apply] using this
  have e2 := operator_leibniz_on_square p2 hT ha (fun i => hE _ (hΦ (b i))) hhF hhF hhF (fun u v => by
    rw [hh.2 u v ⟨_, inverseDifference_mem hW hf u⟩ rfl, hc u]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    ring) y z
  have e3 : m = ∑ i, a i y • b i := (Subtype.ext hm).trans (hc y)
  rw [e1, e3]
  simp only [adT, map_sum, map_add, map_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.sub_apply, LinearMap.llcomp_apply, LinearMap.lcomp_apply, Pi.sub_apply, mul_sub,
    Finset.sum_sub_distrib, Finset.sum_add_distrib] at e2 ⊢
  linear_combination e2

theorem operator_eq_self_at_cusp_of_additive [T2Space F] (hH0 : IsOpen (H0 : Set (padicInertiaSubgroup p))) (hAct : isJointlyContinuousAction p H0 F ρ)
    (e : Multiplicative ℤ_[p] →* F) (he : Continuous e)
    (hσe : ∀ σ : H0, ρ σ (e (Multiplicative.ofAdd 1)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p (σ : padicInertiaSubgroup p))))
    {h : F → ℂ_[p]} (hc : Continuous h) (hf : h ∈ Fn p (ac p ρ))
    (hadd : ∀ s t, h (e s * e t) = h (e s) + h (e t)) :
    T h (e (Multiplicative.ofAdd 1)) = h (e (Multiplicative.ofAdd 1)) := by
  have hec : Continuous fun a : ℤ_[p] => e (Multiplicative.ofAdd a) := he.comp continuous_ofAdd
  have hen : ∀ (m : ℕ) (a : ℤ_[p]), e (Multiplicative.ofAdd (a * m)) = e (Multiplicative.ofAdd a) ^ m :=
    fun m a => by rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_comm]
  have hρe : ∀ (σ : H0) a, ρ σ (e (Multiplicative.ofAdd a)) = e (Multiplicative.ofAdd (inertiaCyclotomicCharVal p σ * a)) :=
    fun σ a => PadicInt.denseRange_natCast.induction_on a (isClosed_eq
      ((hAct.comp (continuous_const.prodMk continuous_id)).comp hec) (hec.comp (continuous_const_mul _)))
      fun m => by rw [hen, ← hσe, ← one_mul (m : ℤ_[p]), hen, map_pow]
  let a' : padicInertiaSubgroup p → ℤ_[p] → ℤ_[p] := fun σ q => inertiaCyclotomicCharVal p σ * q
  obtain ⟨T', hT'⟩ := SenOperatorExistence.ext_main p p2 _ a'
  obtain ⟨A, hA⟩ := (Top.senFunctions_innerNilpotentAlgebraStep_holds p p2 _ a' T' hT').1
  obtain ⟨n1, n2⟩ := FiniteFunctionAlgebra.senOperatorEquivariance_holds p p2 F _ _ a' T T' (fun q => e (Multiplicative.ofAdd q)) H0 hH0
    (fun σ hσ q => by simp only [ac, dif_pos hσ, a', hρe]) hT hT' h hf
  have hv : (h ∘ fun q => e (Multiplicative.ofAdd q)) = h (e (Multiplicative.ofAdd 1)) • fun q => padicIntToComplexPadic p q :=
    funext fun q => (W.map_ofAdd_eq_mul_map_ofAdd_one (ψ := fun s => h (e s)) (hc.comp he) (fun s t => by rw [map_mul, hadd])
      (MonoidHom.id _) continuous_id q).trans (mul_comm _ _)
  have e1 := congrFun n2 1
  rw [hv] at e1 n1
  by_cases h0 : h (e (Multiplicative.ofAdd 1)) = 0
  · rw [h0] at e1 ⊢
    simpa using e1.symm
  have h3 : (fun q : ℤ_[p] => padicIntToComplexPadic p q) ∈ Fn p a' := by
    have := A.smul_mem (hA.ge n1) (h (e (Multiplicative.ofAdd 1)))⁻¹
    rw [smul_smul, inv_mul_cancel₀ h0, one_smul] at this
    exact hA.le this
  have h4 := Top.weightVectorIsEigenvector_holds p p2 _ a' T' hT' _ h3 ⊤ 1 (by simp) fun σ _ q => by
    rw [SenSplittingMarkedGroup.Top.inertia_smul_padicIntToComplexPadic₂, chiPow_eq, zpow_one]; exact map_mul _ _ _
  rw [map_smul, h4] at e1
  simpa using e1.symm

end
end AbsoluteGrothendieck.FirstOrderJetsCompleteCurves.JetDuality₂
