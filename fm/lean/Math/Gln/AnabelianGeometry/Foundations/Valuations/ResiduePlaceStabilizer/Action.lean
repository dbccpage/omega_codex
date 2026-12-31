import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.TrivialCharacter
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.Faithful
import Gln.AnabelianGeometry.Foundations.Valuations.ResiduePlaceStabilizer.ResidueField
import Gln.AnabelianGeometry.Foundations.Assembly.GoodReductionRankOne.Part06
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerGaloisGroup.Main

noncomputable section

namespace PadicSections
namespace G

open B

section Act

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L} {W : ValuationSubring (twT k₁ L A l (Set.range S))}

def stableRingAction (hSt : IsGaloisStableTowerValuation W) : towerGaloisGroup₂ k₁ L A l (Set.range S) →* RingAut W where
  toFun σ :=
    { toFun := fun a => ⟨σ a, (hSt σ a).2 a.2⟩
      invFun := fun a => ⟨σ.symm a, (hSt σ.symm a).2 a.2⟩
      left_inv := fun a => Subtype.ext (σ.symm_apply_apply a.1)
      right_inv := fun a => Subtype.ext (σ.apply_symm_apply a.1)
      map_mul' := fun a b => Subtype.ext (map_mul σ a.1 b.1)
      map_add' := fun a b => Subtype.ext (map_add σ a.1 b.1) }
  map_one' := by ext a; rfl
  map_mul' := fun σ τ => by ext a; rfl

def residuePlaceStabilizer (hSt : IsGaloisStableTowerValuation W)
    (y : ValuationSubring (AlgebraicClosure (IsLocalRing.ResidueField W))) :
    Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)) where
  carrier := {σ | stabilizesResiduePlace hSt σ y}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ a => (hτ a).trans (hσ ⟨τ a, (hSt τ a).2 a.2⟩)
  inv_mem' := fun {σ} hσ a => by
    have h := hσ ⟨σ⁻¹ a, (hSt σ⁻¹ a).2 a.2⟩
    have e : (⟨σ (σ⁻¹ a), (hSt σ _).2 ((hSt σ⁻¹ a).2 a.2)⟩ : W) = a :=
      Subtype.ext (σ.apply_symm_apply a)
    rw [e] at h
    exact h.symm

theorem residue_stableRingAction_eq_zero (hSt : IsGaloisStableTowerValuation W) (σ : towerGaloisGroup₂ k₁ L A l (Set.range S)) (r : W)
    (h : ((algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
      (IsLocalRing.residue W)) r = 0) :
    ((algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
      (IsLocalRing.residue W)) (stableRingAction hSt σ r) = 0 := by
  simp only [RingHom.comp_apply, map_eq_zero_iff _ (RingHom.injective (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W)))),
    IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h ⊢
  rwa [isUnit_map_iff]

theorem residue_algebraicClosure_mul_eq_one (r : W)
    (h : ((algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
      (IsLocalRing.residue W)) r ≠ 0) :
    ∃ r' : W, ((algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W))).comp
      (IsLocalRing.residue W)) r' * ((algebraMap (IsLocalRing.ResidueField W)
        (AlgebraicClosure (IsLocalRing.ResidueField W))).comp (IsLocalRing.residue W)) r = 1 := by
  have hu : IsUnit r := by
    by_contra hu
    apply h
    simp only [RingHom.comp_apply, map_eq_zero_iff _ (RingHom.injective (algebraMap (IsLocalRing.ResidueField W) (AlgebraicClosure (IsLocalRing.ResidueField W)))),
      IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hu
  obtain ⟨u, rfl⟩ := hu
  exact ⟨↑u⁻¹, by rw [← map_mul, Units.inv_mul, map_one]⟩

end Act

end G
end PadicSections
