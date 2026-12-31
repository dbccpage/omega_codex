import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.DecompositionSurjective

noncomputable section

namespace PadicSections
namespace G

open Polynomial

attribute [-instance] IsLocalRing.ResidueField.algebraOfIsIntegral

def valuationDecompositionSubgroup {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring L) :
    Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | ∀ y, σ y ∈ W ↔ y ∈ W}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {σ τ} hσ hτ y => (hσ (τ y)).trans (hτ y)
  inv_mem' := fun {σ} hσ y => by
    have := hσ (σ⁻¹ y)
    rw [show σ (σ⁻¹ y) = y from AlgEquiv.apply_symm_apply σ y] at this
    exact this.symm

def grdResCW {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring L)
    (σ : L ≃ₐ[K] L) (h : ∀ y, σ y ∈ W ↔ y ∈ W) : W ≃+* W where
  toFun y := ⟨σ y, (h y).2 y.2⟩
  invFun y := ⟨σ.symm y, (h _).1 (by rw [AlgEquiv.apply_symm_apply]; exact y.2)⟩
  left_inv y := Subtype.ext (AlgEquiv.symm_apply_apply σ (y : L))
  right_inv y := Subtype.ext (AlgEquiv.apply_symm_apply σ (y : L))
  map_mul' x y := Subtype.ext (map_mul σ (x : L) y)
  map_add' x y := Subtype.ext (map_add σ (x : L) y)

theorem GrdResC1_aut {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring L)
    (σ : L ≃ₐ[K] L) (h : ∀ y, σ y ∈ W ↔ y ∈ W) :
    letI := (grdResGalMap (K := K) W).toAlgebra
    ∃ τ : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K L))]
        IsLocalRing.ResidueField W,
      ∀ (a : L) (ha : a ∈ W) (hs : σ a ∈ W),
        IsLocalRing.residue W ⟨σ a, hs⟩ = τ (IsLocalRing.residue W ⟨a, ha⟩) := by
  letI := (grdResGalMap (K := K) W).toAlgebra
  let τ0 := IsLocalRing.ResidueField.mapEquiv (grdResCW W σ h)
  have hτ0 : ∀ y : W, τ0 (IsLocalRing.residue W y) = IsLocalRing.residue W (grdResCW W σ h y) :=
    fun y => IsLocalRing.ResidueField.map_residue _ y
  refine ⟨AlgEquiv.ofRingEquiv (f := τ0) (fun r => ?_), fun a ha hs => ?_⟩
  · obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective r
    haveI := grdResGalIncl_isLocalHom (K := K) W
    show τ0 (grdResGalMap (K := K) W (IsLocalRing.residue _ a)) = grdResGalMap (K := K) W _
    simp only [grdResGalMap]
    rw [IsLocalRing.ResidueField.map_residue, hτ0]
    congr 1
    exact Subtype.ext (σ.commutes (a : K))
  · show _ = τ0 _
    rw [hτ0]; rfl
