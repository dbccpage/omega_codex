import Mathlib

noncomputable section

namespace PadicSections
namespace G

def grdResGalIncl {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring L) :
    W.comap (algebraMap K L) →+* W :=
  ((algebraMap K L).comp (W.comap (algebraMap K L)).subtype).codRestrict W.toSubring (fun x => x.2)

theorem grdResGalIncl_isLocalHom {K L : Type} [Field K] [Field L] [Algebra K L]
    (W : ValuationSubring L) : IsLocalHom (grdResGalIncl (K := K) W) := by
  constructor
  intro a ha
  obtain ⟨u, hu⟩ := ha
  have h0 : (a : K) ≠ 0 := by
    intro h0
    have : ((u : W) : L) = 0 := by
      rw [hu]; change algebraMap K L (a : K) = 0; rw [h0, map_zero]
    exact u.ne_zero (Subtype.ext this)
  have hinv : algebraMap K L ((a : K)⁻¹) ∈ W := by
    rw [map_inv₀]
    have e : ((u : W) : L) = algebraMap K L (a : K) := by rw [hu]; rfl
    have h1 : (((u⁻¹ : Wˣ) : W) : L) = (algebraMap K L (a : K))⁻¹ := by
      rw [← e]; exact eq_inv_of_mul_eq_one_left (by exact_mod_cast congrArg Subtype.val u.inv_mul)
    rw [← h1]; exact ((u⁻¹ : Wˣ) : W).2
  exact isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext (by simp [h0])⟩

def grdResGalMap {K L : Type} [Field K] [Field L] [Algebra K L] (W : ValuationSubring L) :
    IsLocalRing.ResidueField (W.comap (algebraMap K L)) →+* IsLocalRing.ResidueField W :=
  haveI := grdResGalIncl_isLocalHom (K := K) W
  IsLocalRing.ResidueField.map (grdResGalIncl (K := K) W)

def ResidueExtensionGaloisOfPGroup : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L] (l : ℕ),
    l.Prime → IsPGroup l (L ≃ₐ[K] L) → ∀ W : ValuationSubring L,
    ((l : ℕ) : IsLocalRing.ResidueField W) ≠ 0 →
    letI := (grdResGalMap (K := K) W).toAlgebra
    FiniteDimensional (IsLocalRing.ResidueField (W.comap (algebraMap K L)))
        (IsLocalRing.ResidueField W) ∧
      IsGalois (IsLocalRing.ResidueField (W.comap (algebraMap K L))) (IsLocalRing.ResidueField W) ∧
      IsPGroup l (IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K L))]
        IsLocalRing.ResidueField W)

def DecompositionGroupSurjectsOnResidue : Prop :=
  ∀ (K L : Type) [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [IsGalois K L]
    (W : ValuationSubring L),
    letI := (grdResGalMap (K := K) W).toAlgebra
    Normal (IsLocalRing.ResidueField (W.comap (algebraMap K L))) (IsLocalRing.ResidueField W) ∧
      ∀ τ : IsLocalRing.ResidueField W ≃ₐ[IsLocalRing.ResidueField (W.comap (algebraMap K L))]
          IsLocalRing.ResidueField W,
        ∃ σ : L ≃ₐ[K] L, (∀ y, σ y ∈ W ↔ y ∈ W) ∧
          ∀ (a : L) (ha : a ∈ W) (hs : σ a ∈ W),
            IsLocalRing.residue W ⟨σ a, hs⟩ = τ (IsLocalRing.residue W ⟨a, ha⟩)

end G
end PadicSections
