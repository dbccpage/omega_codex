import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.FinitelyGeneratedSubfield
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.SubfieldAction
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.IntersectionStatement
import Gln.AnabelianGeometry.Foundations.FieldTheory.Subfields.AlgebraicMonotone
import Gln.AnabelianGeometry.Foundations.FinitenessOfRationalPoints.FieldTransport.FunctionField
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.PlacesDegreeOne

noncomputable section

open Classical

namespace PadicSections.G.Mv

open RestrictedSubfieldAction

theorem infIsFunctionField_of : InfIsFunctionField := by
  intro p l _ _ K _ _ k _ _ _ hlp hK 𝒯 hT N hN hNn Z hZ hZf hkeep hfix
  have hT1 := hT.1.1
  have hl : l.Prime := Fact.out
  have hWZ : ∀ g ∈ 𝒯.d.ker, ∀ w ∈ Z, 𝒯.ρ g w ∈ Z := fun g hg w hw => by
    obtain ⟨z₁, hz₁⟩ := hkeep g hg ⟨w, hw⟩
    rw [← hz₁]; exact z₁.2
  obtain ⟨J', hJ'⟩ := hN
  have hNd : N ≤ 𝒯.d.ker := fun g hg => by rw [hJ'] at hg; exact (Subgroup.mem_inf.1 hg).1
  have hidx : N.relIndex 𝒯.d.ker ≠ 0 := by
    obtain ⟨a, ha⟩ := (hT.2.1.2 J').2.1
    rw [← hJ'] at ha
    rw [ha]; exact pow_ne_zero _ hl.ne_zero
  have _ := hNn
  have hfin := finite_range 𝒯 hT1 Z hWZ N hidx
    (fun g hg w hw => LevelInvolutionRestriction.apply_eq_of_mem_fx 𝒯 hT1 N hNd g hg w (hZ hw))
  set L := IntermediateField.fixedField (restrictActionHom 𝒯 hT1 Z hWZ).range with hLdef
  have hL : L = (IntermediateField.inclusion (inf_le_left : (Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) ≤ Z)).fieldRange := by
    ext x
    rw [hLdef, mem_fixed, AlgHom.mem_fieldRange]
    constructor
    · intro h
      have hx : (x : 𝒯.T) ∈ (Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := IntermediateField.mem_inf.2 ⟨x.2, IntermediateField.subset_adjoin k _
          (fun g hg => h g ((LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ g).1 hg))⟩
      exact ⟨⟨x, hx⟩, Subtype.ext (IntermediateField.coe_inclusion _ (⟨(x : 𝒯.T), hx⟩ : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅))))⟩
    · rintro ⟨w, rfl⟩ g hg
      rw [IntermediateField.coe_inclusion]
      exact LevelInvolutionRestriction.apply_eq_of_mem_fx 𝒯 hT1 _ (fun g hg => (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ g).1 hg) g
        ((LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ g).2 hg) w (IntermediateField.mem_inf.1 w.2).2
  have hint : ∀ a : Z, IsIntegral L a := fun a => FixedPoints.isIntegral (restrictActionHom 𝒯 hT1 Z hWZ).range Z a
  have hLfg := FiniteGenerationOfIntegral.fg_of_integral hZf.1 L hint
  have hx : ∃ x ∈ L, Transcendental k x := by
    by_contra hno
    push Not at hno
    have hLalg : Algebra.IsAlgebraic k L := ⟨fun x => by
      have h1 := hno x x.2
      rw [Transcendental, not_not] at h1
      exact (isAlgebraic_algebraMap_iff (algebraMap L Z).injective).1 h1⟩
    obtain ⟨-, ⟨t, ht, -⟩, -⟩ := hZf
    exact ht ((hint t).isAlgebraic.restrictScalars k)
  obtain ⟨x, hxL, hxt⟩ := hx
  have halg := PadicSections.V.CPDeg1_alg hZf hxt
  have hLf : B.IsFunField k L := SubfieldIsFunctionField.isFunField_sub L hLfg x hxL hxt
    (fun e _ => halg.isAlgebraic e) (fun a _ ha => hZf.2.2 a ha)
  let e : L ≃ₐ[k] ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) := ((AlgEquiv.ofInjectiveField (IntermediateField.inclusion (inf_le_left : (Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ ∅)) ≤ Z))).trans
    (IntermediateField.equivOfEq hL.symm)).symm
  exact B.UnivA.isFunField_transfer (RingEquiv.refl k) e.toRingEquiv (fun c => e.commutes c) hLf

end PadicSections.G.Mv
