import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.GroupStatement
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.FourPuncturedLine.RestrictionOfScalars

noncomputable section

namespace PadicSections
namespace G
namespace TameCoverOfLine

open IntermediateField HE FixedFieldOpenNormal GeometricGroupComap

theorem openNormalSubgroupTameQuotient_holds : OpenNormalSubgroupTameQuotient := by
  intro p hp F _ _ _ c _ _ N _ hU _ _ hsol hcop hin
  obtain ⟨U, hUo, h1U, hU3⟩ := hU
  have : ExpChar F p := ExpChar.prime hp
  have : ExpChar (RatFunc F) p :=
    expChar_of_injective_algebraMap (algebraMap F (RatFunc F)).injective p
  have : ExpChar (kz (F := F) p) p :=
    expChar_of_injective_algebraMap (algebraMap (RatFunc F) (kz (F := F) p)).injective p
  have : ExpChar (Cl (RatFunc F)) p :=
    expChar_of_injective_algebraMap (algebraMap (RatFunc F) (Cl (RatFunc F))).injective p
  have : Algebra.IsAlgebraic (kz (F := F) p) (Cl (RatFunc F)) :=
    Algebra.IsAlgebraic.tower_top (K := RatFunc F) (kz (F := F) p)
  have : IsAlgClosure (kz (F := F) p) (Cl (RatFunc F)) := ⟨inferInstance, inferInstance⟩
  have : (N.comap (toG (F := F) p)).Normal := comap_normal p N
  obtain ⟨S, hSf, hS⟩ := finite_fix p N U hUo h1U hU3
  have : FiniteDimensional (kz (F := F) p) (SeparableFixedField₃ (N.comap (toG (F := F) p))) := finiteDimensional_EN_of_finite p _ S hSf hS
  have : IsGalois (kz (F := F) p) (SeparableFixedField₃ (N.comap (toG (F := F) p))) := isGalois_EN_of_normal_subgroup _
  have : Normal (kz (F := F) p) (SeparableFixedField₃ (N.comap (toG (F := F) p))) := normal_EN_of_normal_subgroup _
  let E := SeparableFixedField₃ (N.comap (toG (F := F) p))
  let φ : (kz (F := F) p).fixingSubgroup →* (E ≃ₐ[kz (F := F) p] E) :=
    (AlgEquiv.restrictNormalHom E).comp (fromHom p)
  have hφs : Function.Surjective φ := by
    intro τ
    obtain ⟨σ, rfl⟩ := (AlgEquiv.restrictNormalHom_surjective (F := kz (F := F) p) (K₁ := E)
      (E := Cl (RatFunc F))) τ
    refine ⟨⟨toG p σ, toG_mem p σ⟩, ?_⟩
    show AlgEquiv.restrictNormalHom E (fixingSubgroupToAlgEquiv p ⟨toG p σ, toG_mem p σ⟩) = _
    rw [fixingSubgroupToAlgEquiv_toG]
  have hker : N.subgroupOf (kz (F := F) p).fixingSubgroup ≤ φ.ker := by
    intro g hg
    rw [MonoidHom.mem_ker]
    apply AlgEquiv.ext
    intro y
    apply Subtype.ext
    change algebraMap E (Cl (RatFunc F)) ((fixingSubgroupToAlgEquiv p g).restrictNormal E y) = algebraMap E _ y
    rw [AlgEquiv.restrictNormal_commutes]
    exact (mem_EN_iff_isSeparable_and_fixed.mp y.2).2 _ (by rw [Subgroup.mem_comap, toG_fixingSubgroupToAlgEquiv]; exact Subgroup.mem_subgroupOf.mp hg)
  let ψ := QuotientGroup.lift (N.subgroupOf (kz (F := F) p).fixingSubgroup) φ hker
  have hψs : Function.Surjective ψ := by
    intro τ
    obtain ⟨g, hg⟩ := hφs τ
    exact ⟨QuotientGroup.mk g, by rw [QuotientGroup.lift_mk]; exact hg⟩
  have : Group.IsSolvable ((kz (F := F) p).fixingSubgroup ⧸
      N.subgroupOf (kz (F := F) p).fixingSubgroup) := hsol
  have hsolv : Group.IsSolvable (E ≃ₐ[kz (F := F) p] E) := Group.isSolvable_of_surjective hψs
  have hd := Subgroup.card_dvd_of_surjective ψ hψs
  have hcopE : Nat.Coprime (Module.finrank (kz (F := F) p) E) p := by
    rw [← IsGalois.card_aut_eq_finrank]
    exact Nat.Coprime.coprime_dvd_left hd hcop
  have hinE : ∀ w : ValuationSubring (Cl (RatFunc F)), w ≠ ⊤ → OffFour c w →
      ∀ g : GK (RatFunc F), (∀ x ∈ kz (F := F) p, g x = x) → InertAt g w → ∀ x ∈ E.1, g x = x := by
    intro w hw hoff g hg hI x hx
    have hgG : g ∈ (kz (F := F) p).fixingSubgroup := (mem_fixingSubgroup_iff _ _).mpr hg
    have hgN := hin w hw hoff g hgG hI
    exact (mem_EN_iff_isSeparable_and_fixed.mp hx).2 (fixingSubgroupToAlgEquiv p ⟨g, hgG⟩) (by rw [Subgroup.mem_comap, toG_fixingSubgroupToAlgEquiv]; exact hgN)
  have hEMV : ∀ x ∈ E, x ∈ MaximalSolvablePrimeToPExtension₂ p c := by
    intro x hx
    have hle : E.restrictScalars (RatFunc F) ≤ MaximalSolvablePrimeToPExtension₂ p c := by
      unfold MaximalSolvablePrimeToPExtension₂
      exact le_iSup_of_le ⟨E, inferInstance, inferInstance, hsolv, hcopE, hinE⟩ le_rfl
    exact hle hx
  refine ⟨fun g hg hfix => ?_, fun x hxs hxN => ?_⟩
  · have := mem_of_fixes_EN p _ S hSf hS (fixingSubgroupToAlgEquiv p ⟨g, hg⟩) (fun x hx => hfix x (hEMV x hx))
    rw [Subgroup.mem_comap, toG_fixingSubgroupToAlgEquiv] at this
    exact this
  · exact hEMV x (mem_EN_iff_isSeparable_and_fixed.mpr ⟨hxs, fun σ hσ => hxN _ hσ⟩)

end TameCoverOfLine
end G
end PadicSections
