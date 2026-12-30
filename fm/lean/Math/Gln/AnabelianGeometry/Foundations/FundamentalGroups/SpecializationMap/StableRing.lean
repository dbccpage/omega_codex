import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.ReducedTowerDefs
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TowerBaseChange.RestrictionReduction

noncomputable section

namespace PadicSections
namespace G

open B

def twistedField (Ω : Type) : Type := Ω

instance twistedField.instField (Ω : Type) [Field Ω] : Field (twistedField Ω) := inferInstanceAs (Field Ω)

instance twistedField.instAlgClosed (Ω : Type) [Field Ω] [IsAlgClosed Ω] : IsAlgClosed (twistedField Ω) :=
  inferInstanceAs (IsAlgClosed Ω)

def twistedFieldAlgebra {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (f : K →+* K) :
    Algebra K (twistedField Ω) :=
  ((algebraMap K Ω).comp f).toAlgebra

theorem exists_ringHom_extending_algClosed {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]
    [Algebra.IsAlgebraic K Ω] (f : K →+* K) :
    ∃ ρ : Ω →+* Ω, ∀ x : K, ρ (algebraMap K Ω x) = algebraMap K Ω (f x) := by
  letI := twistedFieldAlgebra (Ω := Ω) f
  let φ : Ω →ₐ[K] twistedField Ω := IsAlgClosed.lift (M := twistedField Ω) (R := K) (S := Ω)
  refine ⟨φ.toRingHom, fun x => ?_⟩
  exact φ.commutes x


section Bar

variable {k₁ L A : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field A] [Algebra L A] {l n : ℕ}
  {S : Fin n → HPlace k₁ L}

def stableRingEquiv (W : ValuationSubring (twT k₁ L A l (Set.range S))) (σ : towerGaloisGroup₂ k₁ L A l (Set.range S))
    (hS : ∀ y, σ y ∈ W ↔ y ∈ W) : W ≃+* W where
  toFun a := ⟨σ a, (hS (a : twT k₁ L A l (Set.range S))).2 a.2⟩
  invFun a := ⟨σ.symm a, by
    have h := hS (σ.symm (a : twT k₁ L A l (Set.range S)))
    rw [AlgEquiv.apply_symm_apply] at h
    exact h.1 a.2⟩
  left_inv a := by ext; simp
  right_inv a := by ext; simp
  map_mul' a b := by ext; simp
  map_add' a b := by ext; simp

theorem exists_residue_endomorphism_of_stable (W : ValuationSubring (twT k₁ L A l (Set.range S))) (σ : towerGaloisGroup₂ k₁ L A l (Set.range S))
    (hS : ∀ y, σ y ∈ W ↔ y ∈ W) :
    ∃ ρ : AlgebraicClosure (IsLocalRing.ResidueField W) →+* AlgebraicClosure (IsLocalRing.ResidueField W),
      (∀ y, ρ (baseResidueToAlgebraicClosure W y) = baseResidueToAlgebraicClosure W y) ∧
      ∀ (a : W) (h : σ a ∈ W), ρ (grdOneRed W a) = grdOneRed W ⟨σ a, h⟩ := by
  let e := stableRingEquiv W σ hS
  let bar : IsLocalRing.ResidueField W ≃+* IsLocalRing.ResidueField W := IsLocalRing.ResidueField.mapEquiv e
  obtain ⟨ρ, hρ⟩ := exists_ringHom_extending_algClosed (K := IsLocalRing.ResidueField W)
    (Ω := AlgebraicClosure (IsLocalRing.ResidueField W)) bar.toRingHom
  have hbar : ∀ a : W, bar (IsLocalRing.residue W a) = IsLocalRing.residue W (e a) := fun a => rfl
  refine ⟨ρ, fun y => ?_, fun a h => ?_⟩
  · obtain ⟨b, rfl⟩ := IsLocalRing.residue_surjective y
    unfold baseResidueToAlgebraicClosure
    rw [RingHom.comp_apply, hρ]
    congr 1
    show bar (grdOneLM W (IsLocalRing.residue _ b)) = grdOneLM W (IsLocalRing.residue _ b)
    unfold grdOneLM grdOneResHom
    rw [IsLocalRing.ResidueField.map_residue]
    rw [hbar]
    congr 1
    apply Subtype.ext
    show σ (algebraMap L _ (b : L)) = algebraMap L _ (b : L)
    exact σ.commutes _
  · unfold grdOneRed
    rw [hρ]
    rfl

end Bar

end G
end PadicSections
