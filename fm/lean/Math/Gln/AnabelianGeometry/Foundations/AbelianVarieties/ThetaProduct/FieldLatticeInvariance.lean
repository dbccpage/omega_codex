import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.GenericPointCriterion
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.TranscendenceDegreeCompositum
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.FieldOfPoint

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace ThetaProductPointSplitting

open IntermediateField Cardinal

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]

theorem sum_bound (L E : IntermediateField K Ω) (n : ℕ) (hE : Algebra.trdeg K E ≤ n) :
    Algebra.trdeg K ↥(L ⊔ E) ≤ Algebra.trdeg K L + n :=
  (PadicSections.G.TranscendenceDegreeSupBound.trdeg_sup_le L E).trans (add_le_add le_rfl hE)

theorem split_core (L E F : IntermediateField K Ω) (n n' : ℕ) (hL : Algebra.trdeg K L < ℵ₀)
    (hE : Algebra.trdeg K E ≤ n) (hF : Algebra.trdeg K F ≤ n')
    (hG : Algebra.trdeg K ↥(L ⊔ (E ⊔ F)) = Algebra.trdeg K L + ((n + n' : ℕ) : Cardinal)) :
    Algebra.trdeg K ↥(L ⊔ E) = Algebra.trdeg K L + n := by
  have ha := sum_bound L E n hE
  have ht := sum_bound (L ⊔ E) F n' hF
  rw [sup_assoc, hG] at ht
  obtain ⟨l0, hl0⟩ := Cardinal.lt_aleph0.1 hL
  have hafin : Algebra.trdeg K ↥(L ⊔ E) < ℵ₀ := ha.trans_lt (by rw [hl0]; exact_mod_cast Cardinal.natCast_lt_aleph0)
  obtain ⟨a0, ha0⟩ := Cardinal.lt_aleph0.1 hafin
  rw [hl0] at ha ht ⊢
  rw [ha0] at ha ht ⊢
  have h1 : a0 ≤ l0 + n := by exact_mod_cast ha
  have h2 : l0 + (n + n') ≤ a0 + n' := by exact_mod_cast ht
  exact_mod_cast (by omega : a0 = l0 + n)

variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h h' : ℕ}

theorem gen_fst (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (X : (ThetaVarietyData.prod T T').M) (hX : (ThetaVarietyData.prod T T').Gen (h + h') L X) : T.Gen h L X.1 := by
  rw [ThetaProductGenericPoints.gen_iff _ _ L hL.2] at hX ⊢
  exact split_core L (T.fl X.1) (T'.fl X.2) h h' hL.2 (hT.o5b _) (hT'.o5b _) hX

theorem gen_snd (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (X : (ThetaVarietyData.prod T T').M) (hX : (ThetaVarietyData.prod T T').Gen (h + h') L X) : T'.Gen h' L X.2 := by
  rw [ThetaProductGenericPoints.gen_iff _ _ L hL.2] at hX ⊢
  change Algebra.trdeg K ↥(L ⊔ (T.fl X.1 ⊔ T'.fl X.2)) = _ at hX
  rw [sup_comm (T.fl X.1), add_comm h] at hX
  exact split_core L (T'.fl X.2) (T.fl X.1) h' h hL.2 (hT'.o5b _) (hT.o5b _) hX

theorem gen_over (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (X : (ThetaVarietyData.prod T T').M) (hX : (ThetaVarietyData.prod T T').Gen (h + h') L X)
    (L1 : IntermediateField K Ω) (hL1 : IsAlgClosedFiniteTrdeg L1) (hle : L ⊔ T.fl X.1 ≤ L1)
    (halg : ∀ a ∈ L1, IsAlgebraic ↥(L ⊔ T.fl X.1) a) : T'.Gen h' L1 X.2 := by
  have g1 := gen_fst T T' hT hT' L hL X hX
  rw [ThetaProductGenericPoints.gen_iff _ _ L hL.2] at hX g1
  rw [ThetaProductGenericPoints.gen_iff _ _ L1 hL1.2]
  change Algebra.trdeg K ↥(L ⊔ (T.fl X.1 ⊔ T'.fl X.2)) = _ at hX
  have t1 : Algebra.trdeg K L1 = Algebra.trdeg K ↥(L ⊔ T.fl X.1) := PadicSections.G.RelativeTranscendenceDegree.alg_eq hle halg
  have t2 : Algebra.trdeg K ↥(L1 ⊔ T'.fl X.2) = Algebra.trdeg K ↥(L ⊔ T.fl X.1 ⊔ T'.fl X.2) :=
    PadicSections.G.RelativeTranscendenceDegree.alg_eq (sup_le_sup_right hle _) (PadicSections.G.RelativeTranscendenceDegree.alg_sup halg)
  rw [t2, t1, g1, sup_assoc, hX, Nat.cast_add, add_assoc]

theorem theta_ne (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (X : (ThetaVarietyData.prod T T').M) (hX : (ThetaVarietyData.prod T T').Gen (h + h') L X) :
    (ThetaVarietyData.prod T T').ϑ X ≠ 0 :=
  mul_ne_zero (hT.o6d L hL X.1 (gen_fst T T' hT hT' L hL X hX)).1
    (hT'.o6d L hL X.2 (gen_snd T T' hT hT' L hL X hX)).1

theorem pointField_eq_of_sub_mem_lattice (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (X Y : T.M) (hXY : X - Y ∈ T.Λ) : T.fl X = T.fl Y := by
  have e1 : T.fl X ≤ T.fl Y := by
    have := ThetaProductPointFields.pointField_add_le_sup T hT Y (X - Y)
    rwa [add_sub_cancel, hT.o5c (X - Y) hXY, sup_bot_eq] at this
  have e2 : T.fl Y ≤ T.fl X := by
    have := ThetaProductPointFields.pointField_add_le_sup T hT X (Y - X)
    have hm : Y - X ∈ T.Λ := by rw [← neg_sub]; exact T.Λ.neg_mem hXY
    rwa [add_sub_cancel, hT.o5c (Y - X) hm, sup_bot_eq] at this
  exact le_antisymm e1 e2

end ThetaProductPointSplitting

end PadicSections.G.ThetaVarieties
