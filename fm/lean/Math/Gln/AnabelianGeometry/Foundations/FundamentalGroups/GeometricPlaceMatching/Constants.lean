import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.GeometricPlaceMatching.Uniformizers

noncomputable section

namespace PadicSections
namespace G

open B

section
variable {ka K : Type} [Finite ka] [Field K] {l : ℕ}

theorem mem_geometricLevelField_of_isProLTowerConstant {c : proL ka K l} (hc : IsProLTowerConstant c) (H : Subgroup (proLGeometricGroup ka K l)) :
    c ∈ geometricLevelField H := by
  have hK : (c : AlgebraicClosure K) ∈ ConstantFieldCompositum₃ ka K := IntermediateField.subset_adjoin K _ hc
  have e : algebraMap (ConstantFieldCompositum₃ ka K) (proL ka K l) ⟨(c : AlgebraicClosure K), hK⟩ = c := rfl
  rw [IntermediateField.mem_fixedField_iff]
  intro g _
  rw [← e]
  exact g.commutes _

end

section
variable {ka K : Type} [Field ka] [Finite ka] [Field K] [Algebra ka K] {l : ℕ}

theorem isProLTowerConstant_of_pow_eq_one (hl : l.Prime) (hlk : (l : ka) ≠ 0) (z : proL ka K l) (hz : z ^ l = 1) :
    IsProLTowerConstant z := by
  haveI := Fact.mk hl
  refine ⟨l - 1, by have := hl.two_le; omega, ?_⟩
  have hF : ((Nat.card ka ^ (l - 1) : ℕ) : ZMod l) = 1 := by
    rw [Nat.cast_pow]; exact ZMod.pow_card_sub_one_eq_one (aRes5H2_card_ne hl hlk)
  have hmod : Nat.card ka ^ (l - 1) % l = 1 := by
    rw [← ZMod.val_natCast, hF, ZMod.val_one]
  have hzz : z ^ (Nat.card ka ^ (l - 1)) = z := by
    rw [← Nat.div_add_mod (Nat.card ka ^ (l - 1)) l, pow_add, pow_mul, hz, one_pow, one_mul, hmod,
      pow_one]
  have := congrArg (fun w : proL ka K l => (w : AlgebraicClosure K)) hzz
  simpa using this

theorem exists_proLLayerConstants_coe_eq (hL : GeometricLevelProperties) (H : Subgroup (proLGeometricGroup ka K l)) {c : proL ka K l}
    (hc : IsProLTowerConstant c) : ∃ ck : proLLayerConstants (geometricLevelField H), ((ck : geometricLevelField H) : proL ka K l) = c := by
  have hm := mem_geometricLevelField_of_isProLTowerConstant hc H
  obtain ⟨ck, hck⟩ := ((mapsOntoLevelConstants_proLLayerConstants hL H) ⟨c, hm⟩).2 hc
  exact ⟨ck, by rw [show ((ck : geometricLevelField H)) = algebraMap (proLLayerConstants (geometricLevelField H)) (geometricLevelField H) ck from rfl, hck]⟩

end

end G
end PadicSections

end
