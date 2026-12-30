import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GoodReductionRankOne.LayerSubgroups

noncomputable section

namespace PadicSections
namespace G

open B

def MovesRingsOffDecompositionClosure : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
  ∀ H1 : Subgroup (towerGaloisGroup₂ k₁ L A l (Set.range S)), H1 = grdOneH0 (l := l) N ⊔ ⨆ (W : ValuationSubring (twT k₁ L A l (Set.range S)))
      (_ : ∃ gW : ℤ, 1 ≤ gW ∧ grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW),
      grdOneD W ⊓ grdOneH N →
  ∀ σ ∈ grdOneH N, σ ∉ H1.topologicalClosure → ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
    ∃ y ∈ IntermediateField.fixedField H1, ¬ (σ y ∈ W ↔ y ∈ W)

def LayerReductionIsGood : Prop :=
  UltralimitFunctionField.PicAll → ∀ (p l n g : ℕ), p.Prime → l.Prime → p ≠ l →
  ∀ (k₁ L A : Type) [Field k₁] [IsAlgClosed k₁] [CharP k₁ p] [Field L] [Algebra k₁ L] [Field A]
    [Algebra L A], (∃ s : Finset k₁, Algebra.IsAlgebraic (Subfield.closure (s : Set k₁)) k₁) →
  ∀ S : Fin n → HPlace k₁ L, HR.IsHyperbolicCurveData k₁ L A g S → HasCurveCyclicQuotientCounts k₁ L A l g S →
  ∀ O : ValuationSubring k₁, GrdRankOne O → HR.InO k₁ L A l S O →
  ∀ W : ValuationSubring (twT k₁ L A l (Set.range S)), TowerValuationLiesOver O W →
  ∀ N : IntermediateField L (twT k₁ L A l (Set.range S)), FiniteDimensional L N →
    isNonconstantReductionOver (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) →
    ∃ gW : ℤ, grdOneGood (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) gW


theorem isUnit_comap_iff {F M : Type} [Field F] [Field M] (f : F →+* M) (W : ValuationSubring M)
    (a : W.comap f) : IsUnit a ↔ IsUnit (⟨f a, a.2⟩ : W) := by
  have key : ∀ {K : Type} [Field K] (A : ValuationSubring K) (x : A),
      IsUnit x ↔ (x : K) ≠ 0 ∧ (x : K)⁻¹ ∈ A := by
    intro K _ A x
    constructor
    · rintro ⟨u, rfl⟩
      refine ⟨fun h => u.ne_zero (Subtype.ext h), ?_⟩
      have : ((u⁻¹ : Aˣ) : A) * (u : A) = 1 := u.inv_mul
      have e : (((u⁻¹ : Aˣ) : A) : K) = ((u : A) : K)⁻¹ :=
        eq_inv_of_mul_eq_one_left (by exact_mod_cast congrArg Subtype.val this)
      rw [← e]; exact ((u⁻¹ : Aˣ) : A).2
    · rintro ⟨h0, hi⟩
      refine isUnit_iff_exists_inv.2 ⟨⟨_, hi⟩, Subtype.ext ?_⟩
      show (x : K) * (x : K)⁻¹ = 1
      exact mul_inv_cancel₀ h0
  rw [key, key]
  simp only [map_ne_zero]
  constructor
  · rintro ⟨h0, hi⟩; exact ⟨h0, by rw [← map_inv₀]; exact hi⟩
  · rintro ⟨h0, hi⟩; exact ⟨h0, by show f _ ∈ W; rw [map_inv₀]; exact hi⟩

theorem isNonconstantReductionOver_of_le {k₁ L M : Type} [Field k₁] [Field L] [Algebra k₁ L] [Field M] [Algebra L M]
    (O : ValuationSubring k₁) (W : ValuationSubring M) (N N' : IntermediateField L M) (hle : N ≤ N') :
    isNonconstantReductionOver (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) →
      isNonconstantReductionOver (grdOneIota (k₁ := k₁) N') O (W.comap N'.val.toRingHom) := by
  rintro ⟨h, hns⟩
  have h' : valuationLiesOverAlong (grdOneIota (k₁ := k₁) N') O (W.comap N'.val.toRingHom) := by
    intro c
    rw [← h c]
    rfl
  refine ⟨h', fun hs => hns ?_⟩
  intro x
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective x
  have ha' : N'.val.toRingHom (IntermediateField.inclusion hle (a : N)) ∈ W := a.2
  set a' : W.comap N'.val.toRingHom := ⟨_, ha'⟩
  obtain ⟨cb, hcb⟩ := hs (IsLocalRing.residue _ a')
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective cb
  refine ⟨IsLocalRing.residue O c, ?_⟩
  have e1 : grdOneResHom (grdOneIota (k₁ := k₁) N') O (W.comap N'.val.toRingHom) h'
      (IsLocalRing.residue O c) = IsLocalRing.residue _ (grdOneLoc _ O _ h' c) := by
    unfold grdOneResHom
    have := grdOneLoc_isLocalHom _ O _ h'
    exact IsLocalRing.ResidueField.map_residue _ _
  have e2 : grdOneResHom (grdOneIota (k₁ := k₁) N) O (W.comap N.val.toRingHom) h
      (IsLocalRing.residue O c) = IsLocalRing.residue _ (grdOneLoc _ O _ h c) := by
    unfold grdOneResHom
    have := grdOneLoc_isLocalHom _ O _ h
    exact IsLocalRing.ResidueField.map_residue _ _
  rw [e2]
  rw [e1] at hcb
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff] at hcb ⊢
  rw [isUnit_comap_iff] at hcb ⊢
  convert hcb using 3
  rfl

end G
end PadicSections
