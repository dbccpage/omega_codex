import Gln.AnabelianGeometry.GrothendieckTeichmuller.FundamentalGroups.RationalGauge.Statement

noncomputable section
namespace PadicSections.GrothendieckTeichmullerTheory.RationalGauge
open R

private def AffineImageTuple {I : Type} (D : ℚ) (hD : D ≠ 0) (y : ℚ) (a : I ↪ ℚ) : I ↪ ℚ :=
  ⟨fun i => D * a i + y, fun _ _ h => a.injective (mul_left_cancel₀ hD (add_right_cancel h))⟩

private theorem pt_affineImageTuple {I : Type} (D : ℚ) (hD : D ≠ 0) (y : ℚ) (a : I ↪ ℚ) :
    pt q0 (AffineImageTuple D hD y a) = pt q0 a := by
  refine (Quotient.sound (s := affineSetoid I) ⟨q0 D, q0 y, (map_ne_zero q0).2 hD, fun i => ?_⟩).symm
  show q0 (D * a i + y) = q0 D * q0 (a i) + q0 y
  rw [map_add, map_mul]

private def PositiveShift {I : Type} (a : I ↪ ℚ) : ℚ := Classical.epsilon fun y => ∀ i, 0 < 1 * a i + y

private theorem affineImageTuple_positiveShift_pos {I : Type} [Finite I] (a : I ↪ ℚ) (i : I) :
    0 < AffineImageTuple 1 one_ne_zero (PositiveShift a) a i := by
  refine Classical.epsilon_spec (p := fun y => ∀ i, 0 < 1 * a i + y) ?_ i
  obtain ⟨c, hc⟩ := (Set.finite_range a).bddBelow
  refine ⟨1 - c, fun k => ?_⟩
  have := hc ⟨k, rfl⟩
  linarith

theorem rationalGaugeClauseFive_holds : rationalGaugeClauseFive := by
  intro ra ln af m B s hS hs
  refine ⟨fun I a => s I (AffineImageTuple 1 one_ne_zero (PositiveShift a) a), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro I _ a
    have := hs.mem I _ fun i => (affineImageTuple_positiveShift_pos a i).ne'
    rw [pt_affineImageTuple] at this
    exact mem_Pi.1 this
  · intro I _ a b h
    exact af m B s hS hs I _ _ (affineImageTuple_positiveShift_pos a) (affineImageTuple_positiveShift_pos b) (by rw [pt_affineImageTuple, pt_affineImageTuple, h])
  · intro I J _ j a
    haveI : Finite J := Finite.of_injective j j.injective
    have h := hs.gaugeLiesOverOfNeZero I J j _ fun i => (affineImageTuple_positiveShift_pos a i).ne'
    rw [pt_affineImageTuple] at h
    have e : s J (j.trans (AffineImageTuple 1 one_ne_zero (PositiveShift a) a)) =
        s J (AffineImageTuple 1 one_ne_zero (PositiveShift (j.trans a)) (j.trans a)) :=
      af m B s hS hs J _ _ (fun k => affineImageTuple_positiveShift_pos a (j k)) (affineImageTuple_positiveShift_pos _)
        ((pt_affineImageTuple 1 one_ne_zero (PositiveShift a) (j.trans a)).trans (pt_affineImageTuple _ _ _ _).symm)
    rw [e] at h
    exact h
  · intro I J _ _ _ a α β b hb
    obtain ⟨N, hN, h⟩ := ln B s hs I J (AffineImageTuple 1 one_ne_zero (PositiveShift a) a) α
      (fun j => β j - α j * PositiveShift a + PositiveShift b) (AffineImageTuple 1 one_ne_zero (PositiveShift b) b)
      (fun i => (affineImageTuple_positiveShift_pos a i).ne') (affineImageTuple_positiveShift_pos b) (fun j => by
        show 1 * b j + PositiveShift b = α j * (1 * a none + PositiveShift a) + _
        rw [hb j]; ring)
    have hN' : (0 : ℚ) < N := Nat.cast_pos.2 hN
    have h1 := h N (AffineImageTuple N hN'.ne' 0 (AffineImageTuple 1 one_ne_zero (PositiveShift a) a)) hN dvd_rfl
      (fun i => add_zero _)
    rw [af m B s hS hs _ _ _ (fun i => by
      have := mul_pos hN' (affineImageTuple_positiveShift_pos a i)
      exact lt_of_lt_of_eq this (add_zero _).symm) (affineImageTuple_positiveShift_pos a) (pt_affineImageTuple _ _ _ _)] at h1
    refine ra B I J _ _ _ a α _ α β 1 (-PositiveShift a) 1 0 (PositiveShift b) one_ne_zero one_ne_zero
      (fun i => ?_) (fun j => ⟨by ring, by ring⟩) h1
    show a i = 1 * (1 * a i + PositiveShift a) + -PositiveShift a
    ring

end PadicSections.GrothendieckTeichmullerTheory.RationalGauge
