import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.FieldMap.Statement
import Gln.AnabelianGeometry.Foundations.Assembly.FunctionFieldReconstruction.Part03

namespace PadicSections
namespace G

section GTop

variable {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
  [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] {l : ℕ}

def GInstAt (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (be : ValuationSubring (M ka₂ K₂ l) ≃ ValuationSubring (M ka₁ K₁ l))
    (H : Subgroup (Gal ka₂ K₂ l)) : Prop :=
  ∃ (k k' : Type) (_ : Field k) (_ : Field k') (_ : Algebra k (FixedFieldInfDelta H))
    (_ : Algebra k' (FixedFieldInfDelta (partner al H)))
    (bH : B.HPlace k (FixedFieldInfDelta H) ≃ B.HPlace k' (FixedFieldInfDelta (partner al H))),
    FieldMapData l bH ∧ ∀ V : ValuationSubring (M ka₂ K₂ l), V ≠ ⊤ → ∃ W : B.HPlace k (FixedFieldInfDelta H),
      (∀ x : FixedFieldInfDelta H, (x : M ka₂ K₂ l) ∈ V ↔ x ∈ W.1) ∧
      ∀ x' : FixedFieldInfDelta (partner al H), (x' : M ka₁ K₁ l) ∈ be V ↔ x' ∈ (bH W).1

def GPlaces (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (be : ValuationSubring (M ka₂ K₂ l) ≃ ValuationSubring (M ka₁ K₁ l))
    (th : ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → H.Normal → FixedFieldInfDelta H →+* M ka₁ K₁ l) :
    Prop :=
  (∀ H hH hN (x : FixedFieldInfDelta H), th H hH hN x ∈ FixedFieldInfDelta (partner al H)) ∧
    (∀ H hH hN, ∀ y ∈ FixedFieldInfDelta (partner al H), ∃ x : FixedFieldInfDelta H, th H hH hN x = y) ∧
    (∀ H hH hN V (x : FixedFieldInfDelta H), (x : M ka₂ K₂ l) ∈ V ↔ th H hH hN x ∈ be V)

end GTop

structure GTopLeaves : Prop where
  fm : ∀ (l : ℕ) (k L k' L' : Type) [Field k] [Field L] [Algebra k L] [Field k'] [Field L']
    [Algebra k' L'], FieldMapInputs l k L k' L'
  inst : ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → ConjKummerRelationProps al z z' → LevelwisePlaceMatchingProps al z z' be →
    KeepsPrincipalDivisors al be → ∀ H : Subgroup (Gal ka₂ K₂ l), IsOpenSub H → H.Normal → GInstAt al be H
  equiv : ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be th), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be → GPlaces al be th →
    ∀ (g : Gal ka₂ K₂ l) H hH hN (x y : FixedFieldInfDelta H), (y : M ka₂ K₂ l) = g x →
      al g (th H hH hN x) = th H hH hN y
  tower : ∀ (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (z z' be th), ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al → LevelwisePlaceMatchingProps al z z' be → GPlaces al be th →
    (∀ (g : Gal ka₂ K₂ l) H hH hN (x y : FixedFieldInfDelta H), (y : M ka₂ K₂ l) = g x →
      al g (th H hH hN x) = th H hH hN y) →
    ∀ H₁ H₂ h₁ h₂ n₁ n₂, H₁ ≤ H₂ → ∀ (x : FixedFieldInfDelta H₂) (y : FixedFieldInfDelta H₁),
      (x : M ka₂ K₂ l) = y → th H₁ h₁ n₁ y = th H₂ h₂ n₂ x

theorem gTop_one_const {ka K : Type} [Finite ka] [Field K] {l : ℕ} :
    IsConstM (ka := ka) (K := K) (l := l) 1 :=
  ⟨1, le_rfl, by simp⟩

theorem gTop_level {ka₁ ka₂ K₁ K₂ : Type} [Field ka₁] [Finite ka₁] [Field ka₂] [Finite ka₂]
    [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂] {l : ℕ}
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l)
    (be : ValuationSubring (M ka₂ K₂ l) ≃ ValuationSubring (M ka₁ K₁ l)) (htop : be ⊤ = ⊤)
    (hfm : ∀ (k L k' L' : Type) [Field k] [Field L] [Algebra k L] [Field k'] [Field L']
      [Algebra k' L'], FieldMapInputs l k L k' L')
    (H : Subgroup (Gal ka₂ K₂ l)) (hI : GInstAt al be H) :
    ∃ φ : FixedFieldInfDelta H →+* M ka₁ K₁ l, (∀ x, φ x ∈ FixedFieldInfDelta (partner al H)) ∧
      (∀ y ∈ FixedFieldInfDelta (partner al H), ∃ x, φ x = y) ∧
      ∀ V (x : FixedFieldInfDelta H), (x : M ka₂ K₂ l) ∈ V ↔ φ x ∈ be V := by
  obtain ⟨k, k', _, _, _, _, bH, hIn, hW⟩ := hI
  obtain ⟨e, he, -⟩ := ringIsoInducesPlaceMap_of_fieldMapInputs (hfm k _ k' _) bH hIn
  refine ⟨(FixedFieldInfDelta (partner al H)).val.toRingHom.comp e.toRingHom, fun x => (e x).2,
    fun y hy => ⟨e.symm ⟨y, hy⟩, by simp⟩, fun V x => ?_⟩
  by_cases hV : V = ⊤
  · subst hV
    rw [htop]
    simp
  · obtain ⟨W, h1, h2⟩ := hW V hV
    rw [h1 x, he W x]
    exact (h2 (e x)).symm

theorem gTop_main (Lv : GTopLeaves) (l : ℕ) (ka₁ ka₂ K₁ K₂ : Type) [Field ka₁] [Finite ka₁]
    [Field ka₂] [Finite ka₂] [Field K₁] [Algebra ka₁ K₁] [Field K₂] [Algebra ka₂ K₂]
    (al : Gal ka₂ K₂ l ≃ₜ* Gal ka₁ K₁ l) (z z' be) (hH : ProLReconstructionHypotheses l ka₁ ka₂ K₁ K₂ al)
    (hK : ConjKummerRelationProps al z z') (hA : LevelwisePlaceMatchingProps al z z' be) (hL : KeepsPrincipalDivisors al be) : LevelFieldMaps al be := by
  have hlev : ∀ (H : Subgroup (Gal ka₂ K₂ l)), IsOpenSub H → H.Normal →
      ∃ φ : FixedFieldInfDelta H →+* M ka₁ K₁ l, (∀ x, φ x ∈ FixedFieldInfDelta (partner al H)) ∧
        (∀ y ∈ FixedFieldInfDelta (partner al H), ∃ x, φ x = y) ∧
        ∀ V (x : FixedFieldInfDelta H), (x : M ka₂ K₂ l) ∈ V ↔ φ x ∈ be V := fun H hO hN =>
    gTop_level al be hA.1 (Lv.fm l) H (Lv.inst l ka₁ ka₂ K₁ K₂ al z z' be hH hK hA hL H hO hN)
  choose th h1 h2' h3 using hlev
  have hP : GPlaces al be th := ⟨h1, h2', h3⟩
  have hE := Lv.equiv l ka₁ ka₂ K₁ K₂ al z z' be th hH hA hP
  refine ⟨th, h1, h2', h3, ?_, ?_⟩
  · intro H₁ H₂ a₁ a₂ n₁ n₂ hle x y hxy
    refine ⟨1, gTop_one_const, ?_⟩
    rw [one_mul]
    exact Lv.tower l ka₁ ka₂ K₁ K₂ al z z' be th hH hA hP hE H₁ H₂ a₁ a₂ n₁ n₂ hle x y hxy
  · intro g H a n x y hxy
    refine ⟨1, gTop_one_const, ?_⟩
    rw [one_mul]
    exact hE g H a n x y hxy

theorem gTop_block (Lv : GTopLeaves) : RefinedOddPrimeFifthStep := by
  intro l ka₁ ka₂ K₁ K₂ _ _ _ _ _ _ _ _ al z z' be hH _ hK hA hL
  exact gTop_main Lv l ka₁ ka₂ K₁ K₂ al z z' be hH hK hA hL

end G
end PadicSections
