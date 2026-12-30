import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.UniformiserRoot.PositiveGenus
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.SectionResidues.ProperTrace

noncomputable section

namespace PadicSections
namespace G
namespace RootStabilizerLayer

open B Polynomial

variable {k L A : Type} [Field k] [Field L] [Algebra k L] [Field A] [Algebra L A] {l : ℕ}
  {S : Set (HPlace k L)}

def towerElementStabilizer₂ (y : twT k L A l S) : Subgroup (towerGaloisGroup₂ k L A l S) where
  carrier := {τ | τ y = y}
  one_mem' := rfl
  mul_mem' := fun {a b} ha hb => by
    simp only [Set.mem_ofPred_eq] at *
    rw [AlgEquiv.mul_apply, hb, ha]
  inv_mem' := fun {a} ha => by
    simp only [Set.mem_ofPred_eq] at *
    calc a⁻¹ y = a⁻¹ (a y) := by rw [ha]
      _ = y := by rw [← AlgEquiv.mul_apply, inv_mul_cancel]; rfl

theorem isOpen_towerElementStabilizer (y : twT k L A l S) (f : L) (hl : l ≠ 0) (hy : y ^ l = algebraMap L _ f) :
    IsOpen (towerElementStabilizer₂ y : Set (towerGaloisGroup₂ k L A l S)) := by
  have hint : IsIntegral L y := ⟨X ^ l - C f, monic_X_pow_sub_C f hl, by simp [hy]⟩
  haveI : FiniteDimensional L (IntermediateField.adjoin L {y}) :=
    IntermediateField.adjoin.finiteDimensional hint
  refine Subgroup.isOpen_mono (fun τ hτ => ?_) (IntermediateField.fixingSubgroup_isOpen (IntermediateField.adjoin L {y}))
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).1 hτ y
    (IntermediateField.mem_adjoin_simple_self L y)

theorem one (hT : twTowHyp k L A l S) (hg1 : ∀ g : ℤ, IsGenus k L g → 1 ≤ g) (b : ℕ)
    (W : towerPlace k L A l S) (V : HPlace k L) (hVS : V ∈ S) (hW : W.1.comap (algebraMap L _) = V.1)
    (t : L) (ht : IsUnif V t) :
    ∃ y : twT k L A l S, y ≠ 0 ∧ W.1.valuation (y ^ (l ^ b) * algebraMap L _ t ^ (-1 : ℤ)) = 1 := by
  obtain ⟨D0, f, hf, hfD, hnp⟩ := NonprincipalTorsionRoot.exists_nonprincipal_torsion_divisor hT hg1
  have hT' := hT
  obtain ⟨hk, hFb, hL, hA, halg, hl, hl0, -⟩ := hT'
  have hB : twBase k L A l := ⟨hk, hL, hA, halg, hl, hl0⟩
  obtain ⟨y, hy⟩ := DivisibleDivisorRoot.root (S := S) hB 1 f hf (l • D0) hfD
    (fun U _ => ⟨D0 U, by simp⟩)
  have hy1 : y ^ l = algebraMap L _ f := by simpa using hy
  obtain ⟨σ, hσ⟩ := NonprincipalTorsionRoot.moved hT D0 f hf hfD hnp y hy1
  set K := towerElementStabilizer₂ y with hKdef
  have hKo : IsOpen (K : Set (towerGaloisGroup₂ k L A l S)) := isOpen_towerElementStabilizer y f hl.ne_zero hy1
  letI := layerConstantAlgebra K
  have hyK : y ∈ IntermediateField.fixedField K := fun τ => τ.2
  set W2 : ValuationSubring (twT k L A l S) := W.1.comap σ.toRingEquiv.toRingHom with hW2
  have hW2t : W2 ≠ ⊤ := by
    intro h
    apply W.2.1
    rw [eq_top_iff]
    intro a _
    have h1 : σ.symm a ∈ W2 := h ▸ trivial
    have h2 : σ (σ.symm a) ∈ W.1 := h1
    rwa [AlgEquiv.apply_symm_apply] at h2
  let V1 : HPlace k (towerLayerField K) := ⟨W.1.comap (algebraMap (towerLayerField K) (twT k L A l S)), fun c => W.2.2 c,
    CRdSixC2SecResVal_comap_ne_top (IntermediateField.fixedField K) W.1 W.2.1⟩
  let V2 : HPlace k (towerLayerField K) := ⟨W2.comap (algebraMap (towerLayerField K) (twT k L A l S)), fun c => by
      show σ (algebraMap L _ (algebraMap k L c)) ∈ W.1
      rw [AlgEquiv.commutes]; exact W.2.2 c,
    CRdSixC2SecResVal_comap_ne_top (IntermediateField.fixedField K) W2 hW2t⟩
  have hV1 : V1 ∈ layerPlaces₂ K := ⟨V, hVS, by
    ext a; rw [← hW]; exact Iff.rfl⟩
  have hV2 : V2 ∈ layerPlaces₂ K := ⟨V, hVS, by
    ext a
    show σ (algebraMap L _ a) ∈ W.1 ↔ a ∈ V.1
    rw [AlgEquiv.commutes, ← hW]; exact Iff.rfl⟩
  have hne : V1 ≠ V2 := by
    intro h
    have h' : V1.1 = V2.1 := congrArg Subtype.val h
    have hG : IsGalois L (twT k L A l S) := isGalois_proLTower k L A l S
    have hGK : IsGalois (towerLayerField K) (twT k L A l S) :=
      IsGalois.tower_top_of_isGalois L (towerLayerField K) (twT k L A l S)
    obtain ⟨ρ, hρ⟩ := PadicSections.K.S3ValT.main (towerLayerField K) (twT k L A l S) hGK W.1 W2
      (fun a => SetLike.ext_iff.1 h' a)
    let ρ' : towerGaloisGroup₂ k L A l S := ρ.restrictScalars L
    have hρy : ρ' y = y := by
      show ρ (algebraMap (towerLayerField K) _ ⟨y, hyK⟩) = y
      rw [AlgEquiv.commutes]; rfl
    have hst : σ * ρ' ∈ twStab W := fun a => hρ a
    have := NonprincipalTorsionRoot.stab_fix hT D0 f hf hfD y hy1 W V hW _ hst
    apply hσ
    rw [AlgEquiv.mul_apply, hρy] at this
    exact this
  have ht0 : t ≠ 0 := by
    intro h0; apply Voc_unif_ne_zero V ht; rw [h0, map_zero]
  exact TwoPlacesOverLayer.twoH hT b K hKo V1 V2 hV1 hV2 hne W rfl t ht0

end RootStabilizerLayer

end G
end PadicSections

end
