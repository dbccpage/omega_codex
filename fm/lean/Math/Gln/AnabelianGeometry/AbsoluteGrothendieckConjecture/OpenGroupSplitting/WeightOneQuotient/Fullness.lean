import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.KernelStability
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.QuotientMatrices
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.OpenGroupSplitting.WeightOneQuotient.IntegralAction

namespace AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.ActionMatrices AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.SenOperatorFreeProP AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.SenOperatorTraceBound AbsoluteGrothendieck.SenOperatorOnFunctions
  AbsoluteGrothendieck.SenSplittingMarkedGroup Matrix

noncomputable section

variable (p : ℕ) [Fact p.Prime]

variable {F : Type} [Group F] [TopologicalSpace F] {H0 : Subgroup (padicInertiaSubgroup p)} (ρ : H0 →* MulAut F)

theorem cl_ab_vecMul (hAct : isJointlyContinuousAction p H0 F ρ) {V : Subgroup F} {R : ℕ} {b : Fin R → V}
    (hb : IsFreeProPBasis p V R b) {G : Subgroup (padicInertiaSubgroup p)} (hKG : actionPreservesSubgroup p ρ G V) (σ : H0)
    (hσ : (σ : padicInertiaSubgroup p) ∈ G) (v : V) :
    padicAbelianization hb v ᵥ* abelianizationMatrix hb hKG σ = padicAbelianization hb (restrictedAutomorphism hKG σ hσ v) := by
  funext j
  rw [padicAbelianization_restrictedAutomorphism hb hKG hAct σ hσ v j]
  rfl

theorem cl_lin_cont {R h : ℕ} (κ : (Fin R → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) : Continuous κ := by
  have e : (κ : (Fin R → ℤ_[p]) → Fin h → ℤ_[p]) =
      fun a => ∑ r, a r • κ fun j => if r = j then 1 else 0 :=
    funext (LinearMap.pi_apply_eq_sum_univ κ)
  rw [e]
  exact continuous_finsetSum _ fun r _ => (continuous_apply r).smul continuous_const

open Classical in
def cl_ab {V : Subgroup F} {R h : ℕ} {b : Fin R → V} (hb : IsFreeProPBasis p V R b)
    (κ : (Fin R → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (y : F) : Fin h → ℤ_[p] :=
  if hy : y ∈ V then κ (padicAbelianization hb ⟨y, hy⟩) else 0

theorem cl_ab_V {V : Subgroup F} {R h : ℕ} {b : Fin R → V} (hb : IsFreeProPBasis p V R b)
    (κ : (Fin R → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (v : V) :
    cl_ab p hb κ (v : F) = κ (padicAbelianization hb v) := by
  rw [cl_ab, dif_pos v.2]

theorem cl_ab_hom {V : Subgroup F} {R h : ℕ} {b : Fin R → V} (hb : IsFreeProPBasis p V R b)
    (κ : (Fin R → ℤ_[p]) →ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (i : Fin h) :
    IsHom p V fun y => cl_ab p hb κ y i := by
  refine ⟨?_, fun x hx y hy => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    show Continuous fun v : V => cl_ab p hb κ (v : F) i
    have e : (fun v : V => cl_ab p hb κ (v : F) i) = fun v : V => κ (padicAbelianization hb v) i := by
      funext v
      rw [cl_ab_V]
    rw [e]
    exact (continuous_apply i).comp ((cl_lin_cont p κ).comp (cl_ab_cont p hb))
  · have h1 : cl_ab p hb κ x = κ (padicAbelianization hb ⟨x, hx⟩) := cl_ab_V p hb κ ⟨x, hx⟩
    have h2 : cl_ab p hb κ y = κ (padicAbelianization hb ⟨y, hy⟩) := cl_ab_V p hb κ ⟨y, hy⟩
    have h3 : cl_ab p hb κ (x * y) = κ (padicAbelianization hb (⟨x, hx⟩ * ⟨y, hy⟩)) :=
      cl_ab_V p hb κ (⟨x, hx⟩ * ⟨y, hy⟩)
    show cl_ab p hb κ (x * y) i = cl_ab p hb κ x i + cl_ab p hb κ y i
    rw [h3, h1, h2, padicAbelianization_mul, map_add, Pi.add_apply]

end

end AbsoluteGrothendieck.SenSplittingMarkedGroup.CleanQuotientHodgeTate
