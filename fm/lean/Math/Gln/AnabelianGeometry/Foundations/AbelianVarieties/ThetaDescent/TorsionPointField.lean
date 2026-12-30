import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaFunctions.Statements
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ConstantField
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.ClosureOfCompositum

noncomputable section

open Classical

namespace PadicSections.G.PointFieldGenericSum

open PadicSections.G.ThetaVarieties

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] {T : ThetaVarietyData K Ω}
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h : ℕ}

theorem pointField_zero (hT : T.IsThetaVariety p k h) : T.fl 0 = ⊥ := hT.o5c 0 T.Λ.zero_mem

theorem pointField_neg_le₂ (hT : T.IsThetaVariety p k h) (X : T.M) : T.fl (-X) ≤ T.fl X := by
  have h1 := hT.o5d 0 X
  rw [zero_sub, pointField_zero hT, bot_sup_eq] at h1
  exact h1

theorem pointField_add_le (hT : T.IsThetaVariety p k h) (X Y : T.M) : T.fl (X + Y) ≤ T.fl X ⊔ T.fl Y := by
  have h1 := hT.o5d X (-Y)
  rw [sub_neg_eq_add] at h1
  exact h1.trans (sup_le_sup_left (pointField_neg_le₂ hT Y) _)

theorem pointField_nsmul_le₂ (hT : T.IsThetaVariety p k h) (X : T.M) : ∀ n : ℕ, T.fl (n • X) ≤ T.fl X
  | 0 => by rw [zero_smul, pointField_zero hT]; exact bot_le
  | n + 1 => by
      rw [succ_nsmul]
      exact (pointField_add_le hT _ _).trans (sup_le (pointField_nsmul_le₂ hT X n) le_rfl)

theorem le_restrictScalars₂ {L : IntermediateField K Ω} (E : IntermediateField L Ω) :
    L ≤ E.restrictScalars K := fun x hx => E.algebraMap_mem ⟨x, hx⟩

theorem tors_le (hT : T.IsThetaVariety p k h) {m : ℕ} (hm : ¬ p ∣ m) {A : T.M} (hA : A ∈ T.TorsionPreimageSubgroup m)
    (L : IntermediateField K Ω) (hL : IsAlgClosed L) : T.fl A ≤ L := by
  intro a ha
  have h1 := hT.o12 m hm A a ha
  have h0 : T.fl (m • A) = ⊥ := hT.o5c _ hA
  rw [h0] at h1
  have h2 : IsAlgebraic (⊥ : IntermediateField K Ω) a := h1.isIntegral.isAlgebraic
  exact PadicSections.G.BaseAlgebraicClosureImage.mem_of_int L hL (PadicSections.G.TranscendenceDegreeOfClosure.alg_mono bot_le h2).isIntegral

theorem adj_le {L : IntermediateField K Ω} {Y X B : T.M} (hY : T.fl Y ≤ T.fl X ⊔ T.fl B)
    (hB : T.fl B ≤ L) :
    IntermediateField.adjoin L (T.fl Y : Set Ω) ≤ IntermediateField.adjoin L (T.fl X : Set Ω) := by
  rw [IntermediateField.adjoin_le_iff]
  have h1 : T.fl X ⊔ T.fl B ≤ (IntermediateField.adjoin L (T.fl X : Set Ω)).restrictScalars K :=
    sup_le (fun a ha => IntermediateField.subset_adjoin L _ ha) (hB.trans (le_restrictScalars₂ _))
  exact fun a ha => h1 (hY ha)

theorem gen_add (hT : T.IsThetaVariety p k h) {L : IntermediateField K Ω} {X A : T.M} (hA : T.fl A ≤ L)
    (hX : T.Gen h L X) : T.Gen h L (X + A) := by
  have e : IntermediateField.adjoin L (T.fl (X + A) : Set Ω) =
      IntermediateField.adjoin L (T.fl X : Set Ω) := by
    apply le_antisymm
    · exact adj_le (pointField_add_le hT X A) hA
    · have h1 : T.fl X ≤ T.fl (X + A) ⊔ T.fl (-A) := by
        have := pointField_add_le hT (X + A) (-A)
        rwa [add_neg_cancel_right] at this
      exact adj_le h1 ((pointField_neg_le₂ hT A).trans hA)
  unfold ThetaVarietyData.Gen at *
  rw [e]; exact hX

end PadicSections.G.PointFieldGenericSum
