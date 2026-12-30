import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.QuotientPigeonhole.GenericRatios
import Gln.AnabelianGeometry.Foundations.Curves.CurveWithForm.PlaceDivisors
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ClosureOfCompositum

noncomputable section

open Classical

namespace PadicSections.G.ZarhinThetaJacobians

open PadicSections.B PadicSections.G.ThetaVarieties IntermediateField

theorem freeFamiliesConjugate_of (hXs : PlaceDivisorTenthStatement) : FreeFamiliesConjugate := by
  intro p K k Ω _ _ _ _ _ _ _ hp hU h x τ hx hτ
  have hU' := hU
  obtain ⟨-, hKk, hΩ, -⟩ := hU'
  haveI : IsAlgClosed Ω := hΩ
  haveI : Algebra.IsAlgebraic K k := hKk.isAlgebraic
  set F := k0 K k Ω with hFdef
  let E : IntermediateField F Ω := IntermediateField.adjoin F (Set.range x)
  let Eτ : IntermediateField F Ω := IntermediateField.adjoin F (Set.range τ)
  let φ₀ : E →ₐ[F] Ω := (IntermediateField.val Eτ).comp
    ((hτ.aevalEquivField : FractionRing (MvPolynomial (Fin h) F) ≃ₐ[F] Eτ).toAlgHom.comp hx.reprField)
  have hxE : ∀ a, x a ∈ E := fun a => IntermediateField.subset_adjoin F _ ⟨a, rfl⟩
  have hφx : ∀ a, φ₀ ⟨x a, hxE a⟩ = τ a := by
    intro a
    have h1 : hx.reprField ⟨x a, hxE a⟩ =
        algebraMap (MvPolynomial (Fin h) F) (FractionRing (MvPolynomial (Fin h) F)) (MvPolynomial.X a) := by
      show hx.aevalEquivField.symm _ = _
      rw [AlgEquiv.symm_apply_eq]
      apply Subtype.ext
      rw [hx.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
    show ((hτ.aevalEquivField (hx.reprField ⟨x a, hxE a⟩) : Eτ) : Ω) = τ a
    rw [h1, hτ.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  have hk0 : ∀ c ∈ F, ∃ d : k, algebraMap k Ω d = c := by
    rintro c ⟨d, rfl⟩
    exact ⟨d, (IsScalarTower.toAlgHom_apply K k Ω d).symm⟩
  let L0 : IntermediateField K Ω := E.restrictScalars K
  let e : L0 ≃ₐ[K] E :=
    { toFun := fun z => ⟨z.1, z.2⟩, invFun := fun z => ⟨z.1, z.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl,
      map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl, commutes' := fun _ => rfl }
  let φ : L0 →ₐ[K] Ω := (φ₀.restrictScalars K).comp e.toAlgHom
  let s : Set Ω := Set.range x
  have hs : s.Finite := Set.finite_range x
  let Y : IntermediateField K Ω :=
    (algebraicClosure (IntermediateField.adjoin K s) Ω).restrictScalars K
  have hY := PadicSections.G.TranscendenceDegreeOfClosure.trdeg_cl (K := K) s hs
  have memY : ∀ y : Ω, IsAlgebraic (IntermediateField.adjoin K s) y → y ∈ Y := fun y hy =>
    (IntermediateField.mem_restrictScalars K).2 (mem_algebraicClosure_iff.2 hy)
  have inY : ∀ y ∈ s, y ∈ Y := fun y hy =>
    memY y (isAlgebraic_algebraMap (⟨y, IntermediateField.subset_adjoin K s hy⟩ :
      IntermediateField.adjoin K s))
  have hFY : ∀ c ∈ F, c ∈ Y := by
    intro c hc
    obtain ⟨d, rfl⟩ := hk0 c hc
    apply memY
    have h1 : IsAlgebraic K (IsScalarTower.toAlgHom K k Ω d) :=
      (Algebra.IsAlgebraic.isAlgebraic d).algHom _
    rw [IsScalarTower.toAlgHom_apply] at h1
    exact h1.extendScalars (algebraMap K (IntermediateField.adjoin K s)).injective
  have hLY : L0 ≤ Y := by
    show (IntermediateField.adjoin F (Set.range x)).restrictScalars K ≤ Y
    rw [IntermediateField.restrictScalars_adjoin]
    exact IntermediateField.adjoin_le_iff.2 (Set.union_subset (fun y hy => hFY y hy) (fun y hy => inY y hy))
  have hL0 : Algebra.trdeg K L0 < Cardinal.aleph0 :=
    (trdeg_le_of_injective (IntermediateField.inclusion hLY)
      (IntermediateField.inclusion hLY).injective).trans_lt hY
  obtain ⟨σ, hσ⟩ := hXs p K k Ω hp hU L0 hL0 φ
  refine ⟨σ, fun c hc => ?_, fun a => ?_⟩
  · have hcL : c ∈ L0 := (IntermediateField.mem_restrictScalars K).2 (E.algebraMap_mem ⟨c, hc⟩)
    rw [hσ ⟨c, hcL⟩]
    show φ₀ ⟨c, _⟩ = c
    exact φ₀.commutes ⟨c, hc⟩
  · have haL : x a ∈ L0 := (IntermediateField.mem_restrictScalars K).2 (hxE a)
    rw [hσ ⟨x a, haL⟩]
    exact hφx a

end PadicSections.G.ZarhinThetaJacobians
