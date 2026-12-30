import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.BaseChange
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.DegreeNonzero
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.KummerMultiples
import Gln.AnabelianGeometry.Foundations.Curves.InvolutionDescent.KummerCharacterLevel
import Gln.AnabelianGeometry.Foundations.Curves.PicardTorsion.TorsionCountDivisible
import Gln.AnabelianGeometry.Foundations.CurvesGoodReduction.Curves.BasicProperties

noncomputable section

open Classical

namespace PadicSections.G.Mv

namespace StableFixedFields

variable {K k : Type} [Field K] [Field k] [Algebra K k]

theorem fixedField_antitone₅ (𝒯 : T2 K k) {X : Type} [Field X] [Algebra k X] (ρ : 𝒯.Pg →* RingAut X) {M₁ M₂ : Subgroup 𝒯.Pg}
    (h : M₁ ≤ M₂) : fx k ρ M₂ ≤ fx k ρ M₁ :=
  IntermediateField.adjoin.mono k _ _ (fun x hx g hg => hx g (h hg))

theorem stable (𝒯 : T2 K k) (hT1 : ∀ (g : 𝒯.Pg) (c : k), 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T (𝒯.d g c))
    (N : Subgroup 𝒯.Pg) (hNn : N.Normal) : ∀ g ∈ 𝒯.d.ker, ∀ w ∈ fx k 𝒯.ρ N, 𝒯.ρ g w ∈ fx k 𝒯.ρ N := by
  intro g hg w hw
  let σ : 𝒯.T ≃ₐ[k] 𝒯.T := AlgEquiv.ofRingEquiv (f := 𝒯.ρ g) (fun c => by rw [hT1, show 𝒯.d g = 1 from hg]; rfl)
  have hle : fx k 𝒯.ρ N ≤ (fx k 𝒯.ρ N).comap σ.toAlgHom := by
    refine IntermediateField.adjoin_le_iff.2 (fun x hx => ?_)
    change 𝒯.ρ g x ∈ fx k 𝒯.ρ N
    refine IntermediateField.subset_adjoin k _ (fun h hh => ?_)
    have h1 : g⁻¹ * h * g ∈ N := by
      have := hNn.conj_mem h hh g⁻¹
      rwa [inv_inv] at this
    have h2 := hx _ h1
    rw [map_mul, map_mul] at h2
    change 𝒯.ρ g⁻¹ (𝒯.ρ h (𝒯.ρ g x)) = x at h2
    have h3 := congrArg (𝒯.ρ g) h2
    have h4 : ∀ t, 𝒯.ρ g (𝒯.ρ g⁻¹ t) = t := fun t => by
      have h5 : 𝒯.ρ (g * g⁻¹) t = t := by rw [mul_inv_cancel, map_one]; rfl
      rw [map_mul] at h5
      exact h5
    rw [h4] at h3
    exact h3
  exact hle hw

theorem fixedField_range_eq_fieldRange (𝒯 : T2 K k) (hT1 : ∀ (g : 𝒯.Pg) (c : k), 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T (𝒯.d g c))
    (E : IntermediateField k 𝒯.T) (hWE : ∀ g ∈ 𝒯.d.ker, ∀ w ∈ E, 𝒯.ρ g w ∈ E) (hle : fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅) ≤ E) :
    IntermediateField.fixedField (RestrictedSubfieldAction.restrictActionHom 𝒯 hT1 E hWE).range =
      (IntermediateField.inclusion hle).fieldRange := by
  ext x
  rw [RestrictedSubfieldAction.mem_fixed, AlgHom.mem_fieldRange]
  constructor
  · intro h
    have hx : (x : 𝒯.T) ∈ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅) :=
      IntermediateField.subset_adjoin k _ (fun g hg => h g ((LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).1 hg))
    exact ⟨⟨x, hx⟩, Subtype.ext (IntermediateField.coe_inclusion hle ⟨x, hx⟩)⟩
  · rintro ⟨w, rfl⟩ g hg
    rw [IntermediateField.coe_inclusion]
    exact LevelInvolutionRestriction.apply_eq_of_mem_fx 𝒯 hT1 _ (fun g hg => (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).1 hg) g
      ((LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).2 hg) w w.2

theorem fixedField_range_eq_fieldRange_inf (𝒯 : T2 K k) (hT1 : ∀ (g : 𝒯.Pg) (c : k), 𝒯.ρ g (algebraMap k 𝒯.T c) = algebraMap k 𝒯.T (𝒯.d g c))
    (Z : IntermediateField k 𝒯.T) (hWZ : ∀ g ∈ 𝒯.d.ker, ∀ w ∈ Z, 𝒯.ρ g w ∈ Z) :
    IntermediateField.fixedField (RestrictedSubfieldAction.restrictActionHom 𝒯 hT1 Z hWZ).range =
      (IntermediateField.inclusion (inf_le_left : (Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) ≤ Z)).fieldRange := by
  ext x
  rw [RestrictedSubfieldAction.mem_fixed, AlgHom.mem_fieldRange]
  constructor
  · intro h
    have hx : (x : 𝒯.T) ∈ (Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅)) := IntermediateField.mem_inf.2 ⟨x.2, IntermediateField.subset_adjoin k _
        (fun g hg => h g ((LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).1 hg))⟩
    exact ⟨⟨x, hx⟩, Subtype.ext (IntermediateField.coe_inclusion _ (⟨(x : 𝒯.T), hx⟩ : ↥(Z ⊓ fx k 𝒯.ρ (Sab 𝒯.d 𝒯.ρ' ∅))))⟩
  · rintro ⟨w, rfl⟩ g hg
    rw [IntermediateField.coe_inclusion]
    exact LevelInvolutionRestriction.apply_eq_of_mem_fx 𝒯 hT1 _ (fun g hg => (LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).1 hg) g
      ((LevelInvolutionRestriction.mem_sab_empty_iff_mem_ker 𝒯 𝒯.ρ' g).2 hg) w (IntermediateField.mem_inf.1 w.2).2

end StableFixedFields

end PadicSections.G.Mv



