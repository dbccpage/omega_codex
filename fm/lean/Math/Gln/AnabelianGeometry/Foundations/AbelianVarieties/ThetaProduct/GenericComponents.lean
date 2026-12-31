import Mathlib
import Gln.AnabelianGeometry.Foundations.AbelianVarieties.ThetaProduct.FieldLatticeInvariance
import Gln.AnabelianGeometry.Foundations.FieldTheory.UniversalDomain.Main

noncomputable section

open Classical

namespace PadicSections.G.ThetaVarieties

namespace GenericPairOverField

open IntermediateField

variable {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω]
variable {p : ℕ} {k : Type} [Field k] [Algebra K k] [Algebra k Ω] [IsScalarTower K k Ω] {h h' : ℕ}

theorem specializationOver_anti {L L' : IntermediateField K Ω} (hLL : L ≤ L') {s : Sp Ω} (hs : s.IsSpecializationOver L') : s.IsSpecializationOver L :=
  fun c hc => hs c (hLL hc)

theorem lam_trans (T : ThetaVarietyData K Ω) {a b c : T.M} (h1 : a - b ∈ T.Λ) (h2 : b - c ∈ T.Λ) : a - c ∈ T.Λ := by
  have := T.Λ.add_mem h1 h2
  rwa [sub_add_sub_cancel] at this

theorem red_shift (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (s : Sp Ω) (hs : s.IsSpecializationOver (k0 K k Ω)) {X X' : T.M}
    (hX : X - X' ∈ T.Λ) : T.red s X - T.red s X' ∈ T.Λ := by
  rw [← map_sub]
  exact (hT.o8 s hs).1 _ hX

theorem red_fix (T : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hk : ∀ L : IntermediateField K Ω, IsAlgClosedFiniteTrdeg L → k0 K k Ω ≤ L)
    (L' : IntermediateField K Ω) (hL' : IsAlgClosedFiniteTrdeg L') (s : Sp Ω) (hs : s.IsSpecializationOver L') (X : T.M)
    (hfl : T.fl X ≤ L') : T.red s X - X ∈ T.Λ := by
  obtain ⟨y, hy, hfx⟩ := hT.o6b L' hL' X hfl
  have e := (hT.o6a L' hL' (X + y) hfx).2 s hs
  rw [map_add] at e
  have : T.red s X - X = y - T.red s y := by
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, e]; abel
  rw [this]
  exact T.Λ.sub_mem hy ((hT.o8 s (specializationOver_anti (hk L' hL') hs)).1 y hy)

theorem gen_pair (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (X1 : T.M) (g1 : T.Gen h L X1) (L1 : IntermediateField K Ω) (hL1 : IsAlgClosedFiniteTrdeg L1)
    (hle : L ⊔ T.fl X1 ≤ L1) (halg : ∀ a ∈ L1, IsAlgebraic ↥(L ⊔ T.fl X1) a) (X2 : T'.M)
    (g2 : T'.Gen h' L1 X2) : (ThetaVarietyData.prod T T').Gen (h + h') L ((X1, X2) : T.M × T'.M) := by
  rw [ThetaProductGenericPoints.gen_iff T h L hL.2] at g1
  rw [ThetaProductGenericPoints.gen_iff T' h' L1 hL1.2] at g2
  have t1 : Algebra.trdeg K L1 = Algebra.trdeg K ↥(L ⊔ T.fl X1) := PadicSections.G.RelativeTranscendenceDegree.alg_eq hle halg
  have t2 : Algebra.trdeg K ↥(L1 ⊔ T'.fl X2) = Algebra.trdeg K ↥(L ⊔ T.fl X1 ⊔ T'.fl X2) :=
    PadicSections.G.RelativeTranscendenceDegree.alg_eq (sup_le_sup_right hle _) (PadicSections.G.RelativeTranscendenceDegree.alg_sup halg)
  refine (ThetaProductGenericPoints.gen_iff (ThetaVarietyData.prod T T') (h + h') L hL.2 _).2 ?_
  show Algebra.trdeg K ↥(L ⊔ (T.fl X1 ⊔ T'.fl X2)) = _
  rw [← sup_assoc, ← t2, g2, t1, g1, Nat.cast_add, add_assoc]

theorem generic_fst_over_algebraic_extension (T T' : ThetaVarietyData K Ω) (hT : T.IsThetaVariety p k h) (hT' : T'.IsThetaVariety p k h') (L : IntermediateField K Ω)
    (hL : IsAlgClosedFiniteTrdeg L) (X : (ThetaVarietyData.prod T T').M) (hX : (ThetaVarietyData.prod T T').Gen (h + h') L X)
    (L5 : IntermediateField K Ω) (hL5 : IsAlgClosedFiniteTrdeg L5) (hle : L ⊔ T'.fl X.2 ≤ L5)
    (halg : ∀ a ∈ L5, IsAlgebraic ↥(L ⊔ T'.fl X.2) a) : T.Gen h L5 X.1 := by
  have g2 := ThetaProductPointSplitting.gen_snd T T' hT hT' L hL X hX
  rw [ThetaProductGenericPoints.gen_iff _ _ L hL.2] at hX g2
  rw [ThetaProductGenericPoints.gen_iff _ _ L5 hL5.2]
  change Algebra.trdeg K ↥(L ⊔ (T.fl X.1 ⊔ T'.fl X.2)) = _ at hX
  have t1 : Algebra.trdeg K L5 = Algebra.trdeg K ↥(L ⊔ T'.fl X.2) := PadicSections.G.RelativeTranscendenceDegree.alg_eq hle halg
  have t2 : Algebra.trdeg K ↥(L5 ⊔ T.fl X.1) = Algebra.trdeg K ↥(L ⊔ T'.fl X.2 ⊔ T.fl X.1) :=
    PadicSections.G.RelativeTranscendenceDegree.alg_eq (sup_le_sup_right hle _) (PadicSections.G.RelativeTranscendenceDegree.alg_sup halg)
  rw [t2, t1, g2, sup_assoc, sup_comm (T'.fl X.2), hX, Nat.cast_add, add_assoc, add_comm (h' : Cardinal)]

end GenericPairOverField

end PadicSections.G.ThetaVarieties
