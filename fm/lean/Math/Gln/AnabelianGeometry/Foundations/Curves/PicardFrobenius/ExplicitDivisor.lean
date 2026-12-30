import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.IteratesLieOver
import Gln.AnabelianGeometry.Foundations.Curves.PicardFrobenius.ReductionStatement

noncomputable section
open Classical

namespace PadicSections.G.LocalCurveModels
open PadicSections.B
open ArtinSchreierPicard (Val IsPrincipalDivisorOf)

section RVd2
variable {K L : Type} [Field K] [Field L] [Algebra K L]

def FrobeniusCorrespondenceDivisor (N : ℕ) (c : Polynomial ℤ) (s : ConstantPreservingAut₃ K L) {n : ℕ} (Q1 Q2 : HPlace K L) (E Ez : Fin n → HDiv K L) :
    HDiv K L :=
  N • ∑ k ∈ Finset.range (c.natDegree + 1), c.coeff k • (Finsupp.single ((HPlace.push s)^[k] Q1) 1 -
    Finsupp.single ((HPlace.push s)^[k] Q2) 1) - ∑ i, (E i - Ez i)

theorem mk_frobeniusCorrespondenceDivisor (hE2 : E2) (hE3 : E3) [IsAlgClosed K] (hL : IsFunField K L) (b : K) (hb : IsLegendreParameter b) (N : ℕ)
    (c : Polynomial ℤ) (s : ConstantPreservingAut₃ K L) {n : ℕ} (u w : Fin n → PtL b L) (hNc : ∀ i, IsNonconstantPoint b (u i)) (Q1 Q2 : HPlace K L)
    (E Ez : Fin n → HDiv K L) (hE : ∀ i, IsPointPullback b (u i) (vp b (w i) Q1) (E i)) (hEz : ∀ i, IsPointPullback b (u i) 0 (Ez i))
    (hv2 : ∀ i, vp b (w i) Q2 = 0) :
    (QuotientAddGroup.mk (FrobeniusCorrespondenceDivisor N c s Q1 Q2 E Ez) : Pic K L) = FrobeniusCorrespondenceMap b N c s u w (df Q1 Q2) := by
  unfold FrobeniusCorrespondenceDivisor FrobeniusCorrespondenceMap
  rw [QuotientAddGroup.mk_sub, QuotientAddGroup.mk_nsmul, aeval_push_eq_sum_iterate]
  congr 1
  · congr 1
    rw [show ∀ (S : Finset ℕ) (g : ℕ → HDiv K L), ((∑ k ∈ S, g k : HDiv K L) : Pic K L) = ∑ k ∈ S, (g k : Pic K L) from
      fun S g => map_sum (QuotientAddGroup.mk' (Prin K L)) g S]
    apply Finset.sum_congr rfl
    intro k _
    rw [iterate_push_df]
    simp only [QuotientAddGroup.mk_zsmul, df, QuotientAddGroup.mk_sub]
  · rw [show ∀ (g : Fin n → HDiv K L), ((∑ i, g i : HDiv K L) : Pic K L) = ∑ i, (g i : Pic K L) from
      fun g => map_sum (QuotientAddGroup.mk' (Prin K L)) g Finset.univ]
    apply Finset.sum_congr rfl
    intro i _
    have hPu := (hE2 K L b hL hb (w i)).1
    have hpu : pu b (w i) (df Q1 Q2) = vp b (w i) Q1 := by
      unfold df
      rw [QuotientAddGroup.mk_sub, map_sub, hPu, hPu, hv2, sub_zero]
    rw [hpu, (hE3 K L b hL hb (u i) (hNc i)).2.1 _ _ _ (hE i) (hEz i)]

theorem mapDomain_frobeniusCorrespondenceDivisor {κ F : Type} [Field κ] [Field F] [Algebra κ F] (r : HPlace K L → HPlace κ F) (N : ℕ)
    (c : Polynomial ℤ) (s : ConstantPreservingAut₃ K L) (s0 : ConstantPreservingAut₃ κ F) {n : ℕ} (Q1 Q2 : HPlace K L) (W1 W2 : HPlace κ F)
    (E Ez : Fin n → HDiv K L) (E0 Ez0 : Fin n → HDiv κ F)
    (h1 : ∀ k, r ((HPlace.push s)^[k] Q1) = (HPlace.push s0)^[k] W1)
    (h2 : ∀ k, r ((HPlace.push s)^[k] Q2) = (HPlace.push s0)^[k] W2)
    (hE : ∀ i, (E i).mapDomain r = E0 i) (hEz : ∀ i, (Ez i).mapDomain r = Ez0 i) :
    (FrobeniusCorrespondenceDivisor N c s Q1 Q2 E Ez).mapDomain r = FrobeniusCorrespondenceDivisor N c s0 W1 W2 E0 Ez0 := by
  have hm : ∀ D : HDiv K L, D.mapDomain r = Finsupp.mapDomain.addMonoidHom r D := fun _ => rfl
  unfold FrobeniusCorrespondenceDivisor
  rw [hm, map_sub, map_nsmul, map_sum, map_sum]
  congr 2
  · apply Finset.sum_congr rfl
    intro k _
    rw [map_zsmul, map_sub, Finsupp.mapDomain.addMonoidHom_apply, Finsupp.mapDomain.addMonoidHom_apply,
      Finsupp.mapDomain_single, Finsupp.mapDomain_single, h1, h2]
  · funext i
    rw [map_sub, ← hm, ← hm, hE, hEz]

end RVd2
end PadicSections.G.LocalCurveModels
