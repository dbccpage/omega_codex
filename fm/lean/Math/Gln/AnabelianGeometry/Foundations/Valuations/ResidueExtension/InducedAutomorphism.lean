import Mathlib
import Gln.AnabelianGeometry.Foundations.Valuations.ResidueExtension.GaloisDefs02

noncomputable section

namespace PadicSections
namespace G

section Generic

variable {K F : Type} [Field K] [Field F] [Algebra K F] (W : ValuationSubring F)

def valuationRingAutOfStable (σ : F ≃ₐ[K] F) (hσ : ∀ y, σ y ∈ W ↔ y ∈ W) : W ≃+* W where
  toFun x := ⟨σ x, (hσ x).2 x.2⟩
  invFun x := ⟨σ.symm x, by
    have := hσ (σ.symm x)
    rw [AlgEquiv.apply_symm_apply] at this
    exact this.1 x.2⟩
  left_inv x := Subtype.ext (σ.symm_apply_apply (x : F))
  right_inv x := Subtype.ext (σ.apply_symm_apply (x : F))
  map_mul' x y := Subtype.ext (map_mul σ (x : F) (y : F))
  map_add' x y := Subtype.ext (map_add σ (x : F) (y : F))

def residueAutOfStable (σ : F ≃ₐ[K] F) (hσ : ∀ y, σ y ∈ W ↔ y ∈ W) :
    letI := (grdResGalMap (K := K) W).toAlgebra
    IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K F))]
      IsLocalRing.ResidueField W :=
  letI := (grdResGalMap (K := K) W).toAlgebra
  AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv (valuationRingAutOfStable W σ hσ)) (by
    intro c
    obtain ⟨c0, rfl⟩ := IsLocalRing.residue_surjective c
    show IsLocalRing.residue W (valuationRingAutOfStable W σ hσ (grdResGalIncl (K := K) W c0)) =
      IsLocalRing.residue W (grdResGalIncl (K := K) W c0)
    congr 1
    exact Subtype.ext (σ.commutes (c0 : K)))

theorem residueAutOfStable_res (σ : F ≃ₐ[K] F) (hσ : ∀ y, σ y ∈ W ↔ y ∈ W) (a : W) :
    residueAutOfStable W σ hσ (IsLocalRing.residue W a) = IsLocalRing.residue W ⟨σ a, (hσ a).2 a.2⟩ := rfl

theorem residueAutOfStable_mul (σ τ : F ≃ₐ[K] F) (hσ : ∀ y, σ y ∈ W ↔ y ∈ W) (hτ : ∀ y, τ y ∈ W ↔ y ∈ W)
    (hστ : ∀ y, (σ * τ) y ∈ W ↔ y ∈ W) :
    residueAutOfStable W (σ * τ) hστ = residueAutOfStable W σ hσ * residueAutOfStable W τ hτ := by
  letI := (grdResGalMap (K := K) W).toAlgebra
  refine AlgEquiv.ext fun x => ?_
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  rfl

theorem residueAutOfStable_eq_one_iff (σ : F ≃ₐ[K] F) (hσ : ∀ y, σ y ∈ W ↔ y ∈ W) :
    residueAutOfStable W σ hσ = 1 ↔ ∀ a ∈ W, W.valuation (σ a - a) < 1 := by
  letI := (grdResGalMap (K := K) W).toAlgebra
  constructor
  · intro h a ha
    have e := congrArg (fun f => f (IsLocalRing.residue W ⟨a, ha⟩)) h
    simp only [residueAutOfStable_res, AlgEquiv.one_apply] at e
    rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff] at e
    exact e
  · intro h
    refine AlgEquiv.ext fun x => ?_
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
    rw [residueAutOfStable_res, AlgEquiv.one_apply, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff,
      ValuationSubring.valuation_lt_one_iff]
    exact h a a.2

end Generic

end G
end PadicSections
