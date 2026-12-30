import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisCohomology.CrossedHomomorphismTrace.QuotientByCoboundaries

noncomputable section

namespace PadicSections
namespace G
namespace CrossedHomTraceRelation

open B CurveTraceFormula CocycleConjugation CrossedHomEndomorphism CrossedHomGroupAction SaturatedRange TraceQuotientSublattice CrossedHomQuotientAction

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)} {O : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
  {n : ℕ} {G : Type} [Group G]
  (hAlg : Algebra.IsAlgebraic L A) (act : G →* RingAut (twT k L A l S))
  (ρ : Representation O (towerGaloisGroup₂ k L A l S) (Fin n → O))
  (Ψ : G →* ((Fin n → O) ≃ₗ[O] (Fin n → O)))
  (hcomp : ∀ σ g g', twIsConj (act σ) g g' → ∀ v, Ψ σ (ρ g v) = ρ g' (Ψ σ v))
  (hconj : ∀ σ g, ∃ g', twIsConj (act σ) g g')
  (hker : ∀ c : ℕ, ∃ V : Subgroup (towerGaloisGroup₂ k L A l S), IsOpen (V : Set (towerGaloisGroup₂ k L A l S)) ∧
      ∀ u ∈ V, ∀ v, ρ u v - v ∈ (Ideal.span {(l : O) ^ c}) • (⊤ : Submodule O (Fin n → O)))

omit [IsPrincipalIdealRing O] [IsDomain O] in
theorem coboundaryToCocycles_injective
    (hinv : ∀ v : Module.Dual O (Fin n → O), (∀ g, dualRep ρ g v = v) → v = 0) :
    Function.Injective (coboundaryToCocycles ρ hker) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply hinv
  intro g
  have := congrArg (fun z : Z1 ρ => z.1 g) hv
  simp only [coboundaryToCocycles, LinearMap.codRestrict_apply, dualCoboundary, LinearMap.coe_mk,
    AddHom.coe_mk, ZeroMemClass.coe_zero, Pi.zero_apply] at this
  exact sub_eq_zero.1 this

theorem trace_crossedHomEnd_eq_add [Module.Free O (Z1 ρ)] [Module.Finite O (Z1 ρ)]
    (hinv : ∀ v : Module.Dual O (Fin n → O), (∀ g, dualRep ρ g v = v) → v = 0) (σ : G) :
    LinearMap.trace O (Z1 ρ) (crossedHomEnd hAlg act ρ Ψ hcomp hconj σ) =
      LinearMap.trace O _ (((Ψ σ).symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap) +
      LinearMap.trace O _ (cohomologyQuotientEnd hAlg act ρ Ψ hcomp hconj hker σ) := by
  have : Module.IsTorsionFree O (Z1 ρ ⧸ saturatedRange₂ (coboundaryToCocycles ρ hker)) :=
    isTorsionFree_quotient_saturatedRange _
  rw [trace_quot (saturatedRange₂ (coboundaryToCocycles ρ hker)) _
    (crossedHomEnd_mem_saturatedRange hAlg act ρ Ψ hcomp hconj hker σ)]
  congr 1
  have : IsNoetherian O (Z1 ρ) := isNoetherian_of_isNoetherianRing_of_finite O (Z1 ρ)
  obtain ⟨d, hd, hden⟩ := exists_smul_saturatedRange_mem_range (coboundaryToCocycles ρ hker)
  refine trace_eq_of_finiteIndex_intertwining (LinearMap.codRestrict _ (coboundaryToCocycles ρ hker)
    (apply_mem_saturatedRange _)) ?_ d hd ?_ _ _ ?_
  · intro v w h
    exact coboundaryToCocycles_injective ρ hker hinv (congrArg Subtype.val h)
  · intro z
    obtain ⟨v, hv⟩ := hden z.1 z.2
    exact ⟨v, Subtype.ext hv⟩
  · refine LinearMap.ext fun v => Subtype.ext ?_
    exact crossedHomEnd_coboundaryToCocycles hAlg act ρ Ψ hcomp hconj hker σ v

omit [IsPrincipalIdealRing O] in
theorem cohomologyQuotientEnd_eq_one_of_inner (σ : G) (g0 : towerGaloisGroup₂ k L A l S) (h1 : ∀ x, act σ x = g0 x)
    (h2 : ∀ v, Ψ σ v = ρ g0 v) : cohomologyQuotientEnd hAlg act ρ Ψ hcomp hconj hker σ = 1 := by
  have hsymm : ∀ x, (act σ).symm x = g0.symm x := fun x =>
    (act σ).injective (by rw [RingEquiv.apply_symm_apply, h1, AlgEquiv.apply_symm_apply])
  have hb : ∀ g', towerConjInverse act hconj σ g' = g0⁻¹ * g' * g0 := by
    intro g'
    refine towerIsConj_left_unique (towerConjInverse_spec act hconj σ g') ?_
    intro x
    rw [h1, hsymm]
    simp [AlgEquiv.mul_apply, AlgEquiv.aut_inv]
  have hΨs : ∀ v, (Ψ σ).symm v = ρ g0⁻¹ v := fun v => by
    rw [LinearEquiv.symm_apply_eq, h2, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have hdm : ∀ w : Module.Dual O (Fin n → O),
      ((Ψ σ).symm : (Fin n → O) →ₗ[O] (Fin n → O)).dualMap w = dualRep ρ g0 w := fun w =>
    LinearMap.ext fun r => by
      simp [dualRep, LinearMap.dualMap_apply, hΨs]
  refine Submodule.linearMap_qext _ (LinearMap.ext fun z => ?_)
  change Submodule.Quotient.mk (crossedHomEnd hAlg act ρ Ψ hcomp hconj σ z) =
    Submodule.Quotient.mk z
  rw [Submodule.Quotient.eq]
  refine ⟨1, one_ne_zero, z.1 g0, ?_⟩
  rw [one_smul]
  apply Subtype.ext
  funext g'
  have hz := z.2.1
  have e1 := hz g0 (g0⁻¹ * g' * g0)
  have e3 : g0 * (g0⁻¹ * g' * g0) = g' * g0 := by group
  rw [e3, hz g' g0] at e1
  show dualRep ρ g' (z.1 g0) - z.1 g0 =
    (crossedHomEnd hAlg act ρ Ψ hcomp hconj σ z).1 g' - z.1 g'
  rw [crossedHomEnd_apply, hb, hdm]
  have e4 : dualRep ρ g0 (z.1 (g0⁻¹ * g' * g0)) = z.1 g' + dualRep ρ g' (z.1 g0) - z.1 g0 := by
    rw [e1]; abel
  rw [e4]; abel

theorem exists_matrix_trace_eq_cohomologyQuotientEnd [Module.Free O (Z1 ρ)] [Module.Finite O (Z1 ρ)] :
    ∃ (r : ℕ) (ta : G →* Matrix.GeneralLinearGroup (Fin r) O),
      (∀ σ, cohomologyQuotientEnd hAlg act ρ Ψ hcomp hconj hker σ = 1 → ta σ = 1) ∧
      ∀ σ, Matrix.trace (ta σ : Matrix (Fin r) (Fin r) O) =
        LinearMap.trace O _ (cohomologyQuotientEnd hAlg act ρ Ψ hcomp hconj hker σ) := by
  have : Module.IsTorsionFree O (Z1 ρ ⧸ saturatedRange₂ (coboundaryToCocycles ρ hker)) :=
    isTorsionFree_quotient_saturatedRange _
  let b := Module.finBasis O (Z1 ρ ⧸ saturatedRange₂ (coboundaryToCocycles ρ hker))
  refine ⟨_, (Units.map (LinearMap.toMatrixAlgEquiv b).toRingEquiv.toMonoidHom).comp
    (MonoidHom.toHomUnits (cohomologyQuotientHom hAlg act ρ Ψ hcomp hconj hker)), ?_, ?_⟩
  · intro σ hσ
    apply Units.ext
    change LinearMap.toMatrixAlgEquiv b (cohomologyQuotientEnd hAlg act ρ Ψ hcomp hconj hker σ) = 1
    rw [hσ, map_one]
  · intro σ
    change Matrix.trace (LinearMap.toMatrixAlgEquiv b
      (cohomologyQuotientEnd hAlg act ρ Ψ hcomp hconj hker σ)) = _
    rw [LinearMap.trace_eq_matrix_trace O b]
    rfl

end CrossedHomTraceRelation
end G
end PadicSections
