import Gln.AnabelianGeometry.SectionConjecture.Hurwitz.CanonicalDivisors
import Gln.AnabelianGeometry.SectionConjecture.Hurwitz.Local

set_option autoImplicit false

noncomputable section
namespace SectionsAndComplements.FunctionField₂
open scoped IntermediateField Classical
open Module

namespace Hurwitz₂
variable {k F L : Type} [Field k] [IsAlgClosed k] [Field F] [Field L] [Algebra k F] [Algebra F L] [Algebra k L]
  [IsScalarTower k F L] [FiniteDimensional F L]

theorem sum_add {α : Type} (A B : α →₀ ℤ) :
    (A + B).sum (fun _ n => n) = A.sum (fun _ n => n) + B.sum (fun _ n => n) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

theorem sum_smul {α : Type} (a : ℤ) (A : α →₀ ℤ) : (a • A).sum (fun _ n => n) = a * A.sum (fun _ n => n) := by
  rw [Finsupp.sum_smul_index' (fun _ => rfl), Finsupp.mul_sum]
  rfl

theorem pullback (hR : RiemannRochStatement) (hB : Basics) (hF : IsCurve k F) (res : Place k L → Place k F)
    (hres : ∀ w, (res w).1 = w.1.comap (algebraMap F L)) (W : Place k F →₀ ℤ) :
    ∃ P : Place k L →₀ ℤ, (∀ w, P w = ram F w.1 * W (res w)) ∧
      P.sum (fun _ n => n) = finrank F L * W.sum (fun _ n => n) := by
  obtain ⟨hL, hi⟩ := hB.index k F L hF
  have RF := hR k F hF
  have RL := hR k L hL
  induction W using Finsupp.induction_linear with
  | zero => exact ⟨0, by simp, by simp⟩
  | add A B hA hB =>
    obtain ⟨P, hP, hP'⟩ := hA
    obtain ⟨Q, hQ, hQ'⟩ := hB
    exact ⟨P + Q, fun w => by simp [hP, hQ, mul_add], by rw [sum_add, sum_add, hP', hQ', mul_add]⟩
  | single v a =>
    obtain ⟨m, ⟨f, hf, hf'⟩, hm⟩ := (((hB.onePole k F hF).2 v).and (Filter.eventually_gt_atTop 0)).exists
    have ht : Transcendental k f := by
      intro ha
      obtain ⟨c, rfl⟩ := hF.const f ha
      have := (mem_iff (RF.isDiscreteValuationRingPlace v) _).1 (v.2.mem c)
      omega
    have ht' : Transcendental k (algebraMap F L f) := (transcendental_algebraMap_iff (algebraMap F L).injective).2 ht
    obtain ⟨-, D, hD, hD'⟩ := RF.poles f ht
    obtain ⟨-, E, hE, hE'⟩ := RL.poles _ ht'
    have hDv : D = Finsupp.single v (m : ℤ) := by
      ext u
      rw [hD]
      rcases eq_or_ne u v with rfl | hu
      · simp [hf]
      · have := (mem_iff (RF.isDiscreteValuationRingPlace u) _).1 (hf' u hu)
        rw [Finsupp.single_eq_of_ne hu]
        omega
    have hEw : ∀ w, E w = ram F w.1 * Finsupp.single v (m : ℤ) (res w) := by
      intro w
      rw [hE, (hi w).2.2, ← hDv, hD, hres, mul_max_of_nonneg _ _ (Int.natCast_nonneg _), mul_zero, mul_neg]
    have hm' : (m : ℤ) ≠ 0 := by omega
    let P : Place k L →₀ ℤ := Finsupp.onFinset E.support (fun w => ram F w.1 * Finsupp.single v a (res w)) (by
      intro w hw
      rw [Finsupp.mem_support_iff, hEw]
      rcases eq_or_ne (res w) v with h | h
      · rw [h, Finsupp.single_eq_same] at hw ⊢
        exact mul_ne_zero (left_ne_zero_of_mul hw) hm'
      · simp [Finsupp.single_eq_of_ne h] at hw)
    have hP : (m : ℤ) • P = a • E := by
      ext w
      simp only [Finsupp.smul_apply, smul_eq_mul, hEw, P, Finsupp.onFinset_apply]
      rcases eq_or_ne (res w) v with h | h
      · rw [h, Finsupp.single_eq_same, Finsupp.single_eq_same]; ring
      · simp [Finsupp.single_eq_of_ne h]
    refine ⟨P, fun _ => rfl, mul_left_cancel₀ hm' ?_⟩
    rw [hDv, Finsupp.sum_single_index rfl] at hD'
    rw [← sum_smul, hP, sum_smul, hE', finrank_adjoin, Finsupp.sum_single_index rfl, hD']
    push_cast
    ring

end Hurwitz₂

theorem hurwitz_of_canon (hR : RiemannRochStatement) (hB : Basics) (hC : Canon) : Hurwitz := by
  intro k F L _ _ _ _ _ _ _ _ _ _ g h hF hg hh
  obtain ⟨hL, hi⟩ := hB.index k F L hF
  have RL := hR k L hL
  obtain ⟨π, hπ, hW⟩ := hC k F g hF hg
  obtain ⟨τ, hτ, hX⟩ := hC k L h hL hh
  have := (hB.onePole k F hF).1
  obtain ⟨ω, hω⟩ : ∃ ω : Ω[F⁄k], ω ≠ 0 := ⟨_, (hπ (Classical.arbitrary _)).2.1⟩
  obtain ⟨W, hW, hW'⟩ := hW ω hω
  obtain ⟨X, hX, hX'⟩ := hX _ (Hurwitz₂.map_ne_zero (L := L) hω)
  let res : Place k L → Place k F := fun w => ⟨_, (hi w).2.1⟩
  obtain ⟨P, hP, hP'⟩ := Hurwitz₂.pullback hR hB hF res (fun _ => rfl) W
  have key : ∀ w, (ram F w.1 : ℤ) - 1 ≤ (X - P) w ∧ (CharZero k → (X - P) w = ram F w.1 - 1) := by
    intro w
    obtain ⟨c, hc⟩ := (hπ (res w)).2.2.1 ω
    obtain ⟨d, hd⟩ := (hτ w).2.2.1 (KaehlerDifferential.D k L (algebraMap F L (π (res w))))
    have hc0 : c ≠ 0 := by rintro rfl; exact hω (by simpa using hc)
    have hd0 : d ≠ 0 := by
      rintro rfl
      apply Hurwitz₂.map_ne_zero (L := L) (hπ (res w)).2.1
      rw [KaehlerDifferential.map_D, hd, zero_smul]
    have h1 : X w = ord w.1 (algebraMap F L c * d) := by
      apply hX
      rw [hc, map_smul, KaehlerDifferential.map_D, hd, mul_smul, algebraMap_smul]
    have h2 : (X - P) w = ord w.1 d := by
      rw [Finsupp.sub_apply, h1, hP, hW _ _ hc, Hurwitz₂.ord_mul (RL.isDiscreteValuationRingPlace w) (by simpa using hc0) hd0, (hi w).2.2]
      ring
    rw [h2]
    refine Hurwitz₂.ord_deriv (RL.isDiscreteValuationRingPlace w) w.2 (hi w).1 (hτ w).1 (hτ w).2.1 (hτ w).2.2.2 ?_ hd hd0
    rw [(hi w).2.2, (hπ (res w)).1, mul_one]
  let R : Place k L →₀ ℤ := Finsupp.onFinset (X - P).support (fun w => (ram F w.1 : ℤ) - 1) (by
    intro w hw
    have h1 := (key w).1
    have h2 := (hi w).1
    rw [Finsupp.mem_support_iff]
    omega)
  have hs := Hurwitz₂.sum_add (P + R) (X - P - R)
  rw [show P + R + (X - P - R) = X by abel, Hurwitz₂.sum_add, hX', hP', hW'] at hs
  refine ⟨R, fun _ => rfl, ?_, fun h0 => ?_⟩
  · have : 0 ≤ (X - P - R).sum (fun _ n => n) :=
      Finset.sum_nonneg fun w _ => by rw [Finsupp.sub_apply]; exact sub_nonneg.2 (key w).1
    omega
  · have : X - P - R = 0 := by
      ext w
      rw [Finsupp.sub_apply, (key w).2 h0]
      exact sub_self _
    rw [this, Finsupp.sum_zero_index] at hs
    omega

end SectionsAndComplements.FunctionField₂
