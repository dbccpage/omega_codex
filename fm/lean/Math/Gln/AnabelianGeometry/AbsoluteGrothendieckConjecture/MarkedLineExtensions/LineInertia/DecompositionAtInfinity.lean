import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.DecompositionAtPoint
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.InertiaElements

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch AbsoluteGrothendieck.CurveSurfaceGroup
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] [CharZero K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem ge_inf_neg {O : ValuationSubring Ω} (hK : ∀ c : K, algebraMap K Ω c ∈ O)
    (hX : algebraMap (RatFunc K) Ω RatFunc.X ∉ O) (hne : O.comap (algebraMap (RatFunc (AA K Ω)) Ω) ≠ ⊤) :
    ord (pl O hK hne) (RatFunc.X : RatFunc (AA K Ω)) < 0 := by
  have hXc : (RatFunc.X : RatFunc (AA K Ω)) ∉ O.comap (algebraMap (RatFunc (AA K Ω)) Ω) := by
    rw [ValuationSubring.mem_comap, ge_phi_X]; exact hX
  exact not_le.1 fun h ↦ hXc ((mem_iff_ord (pl O hK hne) _).2 h)

theorem exists_decomposition_lift_at_infinity : ∀ (K : Type) [Field K] [CharZero K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
    [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω] (O : ValuationSubring Ω) (τ : Ω ≃ₐ[RatFunc K] Ω),
    ((∀ c : K, algebraMap K Ω c ∈ O) ∧ algebraMap (RatFunc K) Ω RatFunc.X ∉ O) →
    ∃ δ : Ω ≃ₐ[RatFunc K] Ω, (∀ z : Ω, z ∈ O ↔ δ z ∈ O) ∧ ∀ z : Ω, IsAlgebraic K z → δ z = τ z := by
  intro K _ _ Ω _ _ _ _ _ O τ hO
  have hfix : ∀ f : RatFunc K, τ (algebraMap (RatFunc K) Ω f) = algebraMap (RatFunc K) Ω f := τ.commutes
  have hKO : ∀ c : K, τ (algebraMap K Ω c) = algebraMap K Ω c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply K (RatFunc K) Ω, hfix]
  let O' : ValuationSubring Ω := O.comap (τ : Ω →+* Ω)
  have hO' : ∀ z, z ∈ O' ↔ τ z ∈ O := fun z ↦ Iff.rfl
  have hK' : ∀ c : K, algebraMap K Ω c ∈ O' := fun c ↦ by rw [hO', hKO]; exact hO.1 c
  have hX' : algebraMap (RatFunc K) Ω RatFunc.X ∉ O' := by rw [hO', hfix]; exact hO.2
  obtain ⟨hne1, -⟩ := ge_inf hO.1 hO.2
  obtain ⟨hne2, -⟩ := ge_inf hK' hX'
  have hp1 := ge_inf_neg hO.1 hO.2 hne1
  have hp2 := ge_inf_neg hK' hX' hne2
  have hpl : pl O hO.1 hne1 = pl O' hK' hne2 := by
    by_contra hne
    exact absurd hp2 (not_lt.2 ((in_pole hp1).2 _ (Ne.symm hne)))
  have heq := congrArg Subtype.val hpl
  have := ge_gal (K := K) (Ω := Ω)
  obtain ⟨g, hg⟩ := valuationSubring_conj_of_isGalois (L := RatFunc (AA K Ω)) O O' fun x ↦ by
    rw [← ValuationSubring.mem_comap, ← ValuationSubring.mem_comap]
    exact Iff.of_eq (congrArg (x ∈ ·) heq)
  refine ⟨τ * iota K Ω g, fun z ↦ ?_, fun z hz ↦ ?_⟩
  · rw [AlgEquiv.mul_apply, ge_iota_apply, ← hO', ← hg]
  · rw [AlgEquiv.mul_apply, ge_iota_geo g z hz]

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
