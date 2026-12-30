import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueFixedField.LayerResidue
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Profinite

noncomputable section

namespace PadicSections
namespace G

open B

section Core

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

def grdOne2T1GenCoreIncl (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (M : IntermediateField L (twT k₁ L A l (Set.range S))) :
    W.comap M.val.toRingHom →+* W :=
  (M.val.toRingHom.comp (W.comap M.val.toRingHom).subtype).codRestrict W.toSubring (fun x => x.2)

theorem grdOne2T1GenCoreIncl_isLocalHom (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (M : IntermediateField L (twT k₁ L A l (Set.range S))) :
    IsLocalHom (grdOne2T1GenCoreIncl W M) := by
  constructor
  intro a ha
  obtain ⟨u, hu⟩ := ha
  have h0 : ((a : M) : twT k₁ L A l (Set.range S)) ≠ 0 := by
    intro h0
    have : ((u : W) : twT k₁ L A l (Set.range S)) = 0 := by
      rw [hu]; exact h0
    exact u.ne_zero (Subtype.ext this)
  have e : ((u : W) : twT k₁ L A l (Set.range S)) = ((a : M) : twT k₁ L A l (Set.range S)) := by
    rw [hu]; rfl
  have h1 : (((u⁻¹ : Wˣ) : W) : twT k₁ L A l (Set.range S)) = ((a : M) : twT k₁ L A l (Set.range S))⁻¹ := by
    rw [← e]; exact eq_inv_of_mul_eq_one_left (by exact_mod_cast congrArg Subtype.val u.inv_mul)
  have hM : ((a : M) : twT k₁ L A l (Set.range S))⁻¹ ∈ M := M.inv_mem (a : M).2
  have hinvW : (⟨_, hM⟩ : M) ∈ W.comap M.val.toRingHom := by
    show ((a : M) : twT k₁ L A l (Set.range S))⁻¹ ∈ W
    rw [← h1]; exact ((u⁻¹ : Wˣ) : W).2
  have ha0 : (a : M) ≠ 0 := fun h => h0 (by rw [h]; rfl)
  refine isUnit_iff_exists_inv.2 ⟨⟨_, hinvW⟩, Subtype.ext (Subtype.ext ?_)⟩
  show ((a : M) : twT k₁ L A l (Set.range S)) * ((a : M) : twT k₁ L A l (Set.range S))⁻¹ = 1
  exact mul_inv_cancel₀ h0

def grdOne2T1GenCorePsi (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (M : IntermediateField L (twT k₁ L A l (Set.range S))) :
    IsLocalRing.ResidueField (W.comap M.val.toRingHom) →+* AlgebraicClosure (IsLocalRing.ResidueField W) :=
  haveI := grdOne2T1GenCoreIncl_isLocalHom W M
  (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
    (IsLocalRing.ResidueField.map (grdOne2T1GenCoreIncl W M))

theorem grdOne2T1GenCorePsi_res (W : ValuationSubring (twT k₁ L A l (Set.range S)))
    (M : IntermediateField L (twT k₁ L A l (Set.range S))) (a : W.comap M.val.toRingHom) :
    grdOne2T1GenCorePsi W M (IsLocalRing.residue _ a) = grdOneRed W ⟨_, a.2⟩ := by
  haveI := grdOne2T1GenCoreIncl_isLocalHom W M
  simp only [grdOne2T1GenCorePsi, RingHom.comp_apply, IsLocalRing.ResidueField.map_residue, grdOneRed]
  rfl

end Core

end G
end PadicSections
