import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.TowerIsomorphism
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.CoverOfLine.FixingSubgroupTopology
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.Transport.Automorphisms
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G
namespace PuncturedLineFrobeniusOrbits

open B HR

variable {k k1 : Type} [Field k] [Field k1] [IsAlgClosed k]
variable (l : ℕ) {n n1 : ℕ} (b : Fin n → Option k) (b1 : Fin n1 → Option k1) (th : k1 ≃+* k)
    (z : MarkedLineTower l b) (ht : tM l b ∈ Subfield.closure (Set.range (cM l b) ∪ {z}))

omit [IsAlgClosed k] in
theorem lineCoverFixingSubgroup_fix_eq :
    (IntermediateField.fixedField (lineCoverFixingSubgroup l b z)).fixingSubgroup = lineCoverFixingSubgroup l b z := by
  rw [lineCoverFixingSubgroup_fixed]

omit [IsAlgClosed k] in
theorem lineCoverFixingSubgroup_fd : FiniteDimensional (RatFunc k) (IntermediateField.fixedField (lineCoverFixingSubgroup l b z)) := by
  rw [lineCoverFixingSubgroup_fixed]; exact lineCoverField_fin l b z

def fixedFieldFixingEquiv : (IntermediateField.fixedField (lineCoverFixingSubgroup l b z)).fixingSubgroup ≃ₜ* lineCoverFixingSubgroup l b z :=
  { MulEquiv.subgroupCongr (lineCoverFixingSubgroup_fix_eq l b z) with
    continuous_toFun := Continuous.subtype_mk continuous_subtype_val _
    continuous_invFun := Continuous.subtype_mk continuous_subtype_val _ }

def coverConjEquiv (Th : MarkedLineTower l b1 ≃+* MarkedLineTower l b) (hc : CompatibleAutomorphismTransport.Compat (ratFuncEquivFixedField l b th z ht) Th) :
    MarkedLineGaloisGroup l b1 ≃ₜ* lineCoverFixingSubgroup l b z :=
  haveI := lineCoverFixingSubgroup_fd l b z
  haveI : CompactSpace (MarkedLineGaloisGroup l b) := (compact_totallyDisconnected_towerGroup _ _ _ l (ptS b)).1
  ({ CompatibleAutomorphismTransport.conjAutMulEquiv (ratFuncEquivFixedField l b th z ht) Th hc with
      continuous_toFun := CompatibleAutomorphismTransport.continuous_conjAutMulEquiv _ _ hc
      continuous_invFun := CompatibleAutomorphismTransport.continuous_conjAutMulEquiv_symm _ _ hc } :
      MarkedLineGaloisGroup l b1 ≃ₜ* (MarkedLineTower l b ≃ₐ[IntermediateField.fixedField (lineCoverFixingSubgroup l b z)] MarkedLineTower l b)).trans
    ((fixingSubgroupContinuousEquiv (IntermediateField.fixedField (lineCoverFixingSubgroup l b z))).symm.trans (fixedFieldFixingEquiv l b z))

theorem coverConjEquiv_apply (Th : MarkedLineTower l b1 ≃+* MarkedLineTower l b) (hc : CompatibleAutomorphismTransport.Compat (ratFuncEquivFixedField l b th z ht) Th)
    (σ : MarkedLineGaloisGroup l b1) (x : MarkedLineTower l b) :
    ((coverConjEquiv l b b1 th z ht Th hc σ : lineCoverFixingSubgroup l b z) : MarkedLineGaloisGroup l b) x = Th (σ (Th.symm x)) := rfl

theorem coverConjEquiv_stab (Th : MarkedLineTower l b1 ≃+* MarkedLineTower l b) (hc : CompatibleAutomorphismTransport.Compat (ratFuncEquivFixedField l b th z ht) Th)
    (W' : towerPlace k1 (RatFunc k1) (AlgebraicClosure (RatFunc k1)) l (ptS b1))
    (W : towerPlace k (RatFunc k) (AlgebraicClosure (RatFunc k)) l (ptS b))
    (hW : W.1 = W'.1.comap Th.symm.toRingHom) :
    (twStab W').map (coverConjEquiv l b b1 th z ht Th hc).toMulEquiv.toMonoidHom =
      (twStab W).subgroupOf (lineCoverFixingSubgroup l b z) := by
  have hm : ∀ a, a ∈ W.1 ↔ Th.symm a ∈ W'.1 := fun a => by rw [hW]; rfl
  ext g
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨σ, hσ, rfl⟩ a
    change (coverConjEquiv l b b1 th z ht Th hc σ : MarkedLineGaloisGroup l b) a ∈ W.1 ↔ a ∈ W.1
    rw [coverConjEquiv_apply, hm, hm, RingEquiv.symm_apply_apply]
    exact hσ _
  · intro hg
    refine ⟨(coverConjEquiv l b b1 th z ht Th hc).symm g, fun a => ?_, (coverConjEquiv l b b1 th z ht Th hc).apply_symm_apply g⟩
    set σ := (coverConjEquiv l b b1 th z ht Th hc).symm g with hσ
    have hgσ : coverConjEquiv l b b1 th z ht Th hc σ = g := (coverConjEquiv l b b1 th z ht Th hc).apply_symm_apply g
    have h1 := hg (Th a)
    rw [← hgσ] at h1
    change (coverConjEquiv l b b1 th z ht Th hc σ : MarkedLineGaloisGroup l b) (Th a) ∈ W.1 ↔ Th a ∈ W.1 at h1
    rw [coverConjEquiv_apply, hm, hm, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply] at h1
    exact h1

end PuncturedLineFrobeniusOrbits
end G
end PadicSections
